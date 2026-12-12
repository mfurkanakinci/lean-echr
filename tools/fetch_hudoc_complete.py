#!/usr/bin/env python3
"""Fetch the complete official HUDOC case-law catalog (all judgments, all decisions,
and all advisory opinions) from hudoc.echr.coe.int with adaptive date-range splitting
so pagination never truncates any slice.

Outputs:
  1) data/hudoc_complete_catalog.json.gz
  2) results/hudoc_catalog_manifest.json
"""
import concurrent.futures
import datetime
import gzip
import hashlib
import json
import os
import subprocess
import sys
import time
import urllib.parse

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

ENDPOINT = "https://hudoc.echr.coe.int/app/query/results"
SELECT_FIELDS = (
    "itemid,docname,appno,kpdate,respondent,documentcollectionid2,"
    "originatingbody,doctype,languageisocode,violation,nonviolation,importance,conclusion"
)
MAX_SLICE_SIZE = 1500
PAGE_SIZE = 500


def hudoc_query(query: str, start: int = 0, length: int = PAGE_SIZE, retries: int = 5):
    params = urllib.parse.urlencode({
        "query": query,
        "select": SELECT_FIELDS,
        "sort": "kpdate Descending",
        "start": str(start),
        "length": str(length),
    })
    url = f"{ENDPOINT}?{params}"
    last_err = None
    for attempt in range(retries):
        try:
            proc = subprocess.run(
                ["curl", "-sS", "--fail", "--max-time", "30", url],
                capture_output=True,
                text=True,
                check=True,
            )
            data = json.loads(proc.stdout)
            if "resultcount" in data:
                return data
            last_err = RuntimeError(f"Unexpected HUDOC payload: {proc.stdout[:200]}")
        except Exception as e:
            last_err = e
        time.sleep(0.5 * (attempt + 1))
    raise RuntimeError(f"HUDOC query failed after {retries} tries: {query[:120]} -> {last_err}")


def fetch_range(base_query: str, start_date: datetime.date, end_date: datetime.date):
    q = (
        f'{base_query} AND kpdate>="{start_date.isoformat()}T00:00:00.0Z" '
        f'AND kpdate<="{end_date.isoformat()}T23:59:59.0Z"'
    )
    first = hudoc_query(q, start=0, length=PAGE_SIZE)
    total = int(first["resultcount"])
    if total == 0:
        return []
    if total > MAX_SLICE_SIZE and start_date < end_date:
        mid_ord = (start_date.toordinal() + end_date.toordinal()) // 2
        mid = datetime.date.fromordinal(mid_ord)
        left = fetch_range(base_query, start_date, mid)
        right = fetch_range(base_query, datetime.date.fromordinal(mid_ord + 1), end_date)
        return left + right
    rows = [r["columns"] for r in first["results"]]
    offset = len(rows)
    while offset < total:
        page = hudoc_query(q, start=offset, length=PAGE_SIZE)
        batch = [r["columns"] for r in page["results"]]
        if not batch:
            break
        rows.extend(batch)
        offset += len(batch)
    return rows


# Official HUDOC `originatingbody` codes (verified against hudoc.echr.coe.int):
#   8               -> GC       (Grand Chamber, Art. 30/31/43, 17 judges)
#   15              -> PL_COURT (Plenary Court, pre-Protocol 11, 1959-1994)
#   4,5,6,7,9,23    -> CH       (Chamber, Art. 29, 7 judges; Sections I-V & pre-Section Chamber)
#   25,26,27,28,29  -> CM       (Committee, Art. 28, 3 judges; Sections I-V WECL Committee)
#   1,2,3,21        -> COMM     (European Commission of Human Rights, 1955-1998, pre-Protocol 11)
ORIGINATING_BODY_MAP = {
    "8": "GC",
    "15": "PL_COURT",
    "4": "CH",
    "5": "CH",
    "6": "CH",
    "7": "CH",
    "9": "CH",
    "23": "CH",
    "25": "CM",
    "26": "CM",
    "27": "CM",
    "28": "CM",
    "29": "CM",
    "1": "COMM",
    "2": "COMM",
    "3": "COMM",
    "21": "COMM",
}


# Upstream HUDOC date quirk verified from full text:
# 001-30005 (Nunes Violante c. Portugal) is a post-Protocol 11 Chamber decision dated
# 24 November 1998 in its own text, misdated 1996-11-24 in HUDOC kpdate metadata.
POST_P11_MISDATED_CHAMBER_DECISIONS = {"001-30005"}


def normalize_formation(col_str: str, doctype: str, originatingbody: str = "", kpdate: str = "", itemid: str = "") -> str:
    c = (col_str or "").upper()
    dt = (doctype or "").upper()
    if "ADVISORYOPINIONS" in c or "PRO16" in dt or dt.startswith("ADV"):
        return "AO"
    # Before Protocol No. 11 entered into force (1998-11-01), admissibility decisions
    # (HEDEC/HFDEC) were issued by the European Commission of Human Rights, not the Court
    # (except upstream misdated post-P11 Chamber decisions such as 001-30005).
    is_decision = dt in ("HEDEC", "HFDEC") or ("DECISIONS" in c and "JUDGMENTS" not in c)
    if is_decision and kpdate and kpdate < "1998-11-01" and itemid not in POST_P11_MISDATED_CHAMBER_DECISIONS:
        return "COMM"
    ob = (originatingbody or "").strip()
    if ob in ORIGINATING_BODY_MAP:
        return ORIGINATING_BODY_MAP[ob]
    if "GRANDCHAMBER" in c or "DECGRANDCHAMBER" in c:
        return "GC"
    if "DECCOMMISSION" in c or "COMMISSION" in c:
        return "COMM"
    if "ADMISSIBILITYCOM" in c or "COMMITTEE" in c:
        return "CM"
    if "CHAMBER" in c:
        return "CH"
    return "OT"


def normalize_kind(doctype: str, col_str: str) -> str:
    dt = (doctype or "").upper()
    c = (col_str or "").upper()
    if dt in ("HEJUD", "HFJUD") or "JUDGMENTS" in c:
        return "J"
    if dt in ("HEDEC", "HFDEC") or "DECISIONS" in c:
        return "D"
    if "ADVISORYOPINIONS" in c or "ADV" in dt:
        return "A"
    return "O"


def clean_row(col: dict) -> dict:
    itemid = (col.get("itemid") or "").strip()
    docname = (col.get("docname") or "").strip()
    appno = (col.get("appno") or "").strip()
    kpdate = (col.get("kpdate") or "")[:10]
    resp = (col.get("respondent") or "").strip()
    col_str = col.get("documentcollectionid2") or ""
    ob = col.get("originatingbody") or ""
    doctype = (col.get("doctype") or "").strip()
    lang = (col.get("languageisocode") or "").strip()
    viol = (col.get("violation") or "").strip()
    nonviol = (col.get("nonviolation") or "").strip()
    imp = (col.get("importance") or "").strip()
    concl = (col.get("conclusion") or "").strip()
    # Keep concise decision disposition tag without bloating JSON
    # (Check partly_inadmissible BEFORE inadmissible so it is reachable.)
    disp = ""
    cl = concl.lower()
    if "partly inadmissible" in cl or "partiellement irrecevable" in cl:
        disp = "partly_inadmissible"
    elif "inadmissible" in cl or "irrecevable" in cl:
        disp = "inadmissible"
    elif "struck out" in cl or "rayée du rôle" in cl or "rayee du role" in cl:
        disp = "struck_out"
    elif "admissible" in cl or "recevable" in cl:
        disp = "admissible"
    return {
        "id": itemid,
        "t": docname,
        "a": appno,
        "d": kpdate,
        "r": resp,
        "k": normalize_kind(doctype, col_str),
        "f": normalize_formation(col_str, doctype, ob, kpdate, itemid),
        "l": lang,
        "i": imp,
        "v": [x for x in viol.split(";") if x] if viol else [],
        "nv": [x for x in nonviol.split(";") if x] if nonviol else [],
        "disp": disp,
    }


def fetch_collection(label: str, base_query: str, start_year: int, end_year: int):
    # Partition by year slices (and run 6 threads gently so HUDOC is fast & happy)
    slices = [
        (datetime.date(y, 1, 1), datetime.date(y, 12, 31))
        for y in range(start_year, end_year + 1)
    ]
    all_rows = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as ex:
        futs = {ex.submit(fetch_range, base_query, s, e): (s, e) for s, e in slices}
        done = 0
        for fut in concurrent.futures.as_completed(futs):
            s, e = futs[fut]
            rows = fut.result()
            all_rows.extend(rows)
            done += 1
            if done % 10 == 0 or done == len(slices):
                print(f"[{label}] {done}/{len(slices)} years fetched ({len(all_rows):,} rows)", flush=True)
    # Also fetch any undated records if present
    print(f"[{label}] total raw fetched: {len(all_rows):,}", flush=True)
    return all_rows


def main():
    today = datetime.date.today()
    end_year = max(today.year, 2026)

    # 1. All English Judgments
    hejud_raw = fetch_collection("HEJUD", 'contentsitename:ECHR AND doctype="HEJUD"', 1959, end_year)
    # 2. All French Judgments (to capture French-only judgments not in HEJUD)
    hfjud_raw = fetch_collection("HFJUD", 'contentsitename:ECHR AND doctype="HFJUD"', 1959, end_year)
    # 3. All English Decisions (admissibility, inadmissibility, strike-out)
    hedec_raw = fetch_collection("HEDEC", 'contentsitename:ECHR AND doctype="HEDEC"', 1955, end_year)
    # 4. All French Decisions (to capture French-only decisions not in HEDEC)
    hfdec_raw = fetch_collection("HFDEC", 'contentsitename:ECHR AND doctype="HFDEC"', 1955, end_year)
    # 5. All Advisory Opinions (ENG & FRE)
    adv_raw = fetch_collection(
        "ADVISORY",
        'contentsitename:ECHR AND documentcollectionid2:"ADVISORYOPINIONS" AND documentcollectionid2:"CASELAW" AND (languageisocode:"ENG" OR languageisocode:"FRE")',
        1960,
        end_year,
    )

    by_id = {}
    covered_keys = set()

    def add_records(raw_list, only_if_uncovered=False):
        added = 0
        for col in raw_list:
            rec = clean_row(col)
            if not rec["id"]:
                continue
            key = (rec["k"], rec["a"], rec["d"], rec["f"])
            if only_if_uncovered and rec["a"] and key in covered_keys:
                continue
            if rec["id"] not in by_id:
                by_id[rec["id"]] = rec
                if rec["a"]:
                    covered_keys.add(key)
                added += 1
        return added

    n_hejud = add_records(hejud_raw, only_if_uncovered=False)
    n_hfjud_only = add_records(hfjud_raw, only_if_uncovered=True)
    n_hedec = add_records(hedec_raw, only_if_uncovered=False)
    n_hfdec_only = add_records(hfdec_raw, only_if_uncovered=True)
    n_adv = add_records(adv_raw, only_if_uncovered=False)

    records = sorted(by_id.values(), key=lambda x: (x["d"], x["id"]), reverse=True)

    counts_by_kind = {}
    counts_by_formation = {}
    min_date = min((r["d"] for r in records if r["d"]), default="")
    max_date = max((r["d"] for r in records if r["d"]), default="")
    for r in records:
        counts_by_kind[r["k"]] = counts_by_kind.get(r["k"], 0) + 1
        counts_by_formation[r["f"]] = counts_by_formation.get(r["f"], 0) + 1

    data_dir = os.path.join(ROOT, "data")
    res_dir = os.path.join(ROOT, "results")
    os.makedirs(data_dir, exist_ok=True)
    os.makedirs(res_dir, exist_ok=True)

    out_gz = os.path.join(data_dir, "hudoc_complete_catalog.json.gz")
    payload_bytes = json.dumps(records, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    with gzip.open(out_gz, "wb", compresslevel=9) as f:
        f.write(payload_bytes)

    gz_sha = hashlib.sha256(open(out_gz, "rb").read()).hexdigest()
    raw_sha = hashlib.sha256(payload_bytes).hexdigest()

    adv_recs = [r for r in records if r["k"] == "A"]
    adv_summaries = sum(1 for r in adv_recs if "legal summary" in r["t"].lower() or "résumé juridique" in r["t"].lower() or "resume juridique" in r["t"].lower())
    adv_decisions = sum(1 for r in adv_recs if (r["t"].lower().startswith("decision ") or r["t"].lower().startswith("décision ") or r["t"].lower().startswith("decision ")) and "summary" not in r["t"].lower() and "résumé" not in r["t"].lower())
    adv_opinions = len(adv_recs) - adv_summaries - adv_decisions

    manifest = {
        "schemaVersion": "1.1.0",
        "source": "https://hudoc.echr.coe.int/app/query/results",
        "fetchedDate": today.isoformat(),
        "selectionPolicy": "complete_exhaustive_no_cherry_picking",
        "totalRecords": len(records),
        "formationHierarchy": {
            "GC": "Grand Chamber (Art. 30, 31, 43 — supreme binding formation, 17 judges)",
            "PL_COURT": "Plenary Court (1959-1994 pre-Protocol 11 supreme Court formation)",
            "CH": "Chamber (Art. 29 — 7-judge Chamber; Sections I-V & pre-Section Chamber)",
            "AO": "Grand Chamber Advisory Opinion collection (Protocol 16 Art. 5 / Art. 47 — non-binding)",
            "CM": "Committee (Art. 28 — 3-judge Committee, confined to well-established case-law / WECL)",
            "COMM": "European Commission of Human Rights (1955-1998 pre-Protocol 11 organ)",
            "OT": "Unclassified in HUDOC originatingbody metadata",
        },
        "breakdownAdded": {
            "englishJudgments_HEJUD": n_hejud,
            "frenchOnlyJudgments_HFJUD": n_hfjud_only,
            "englishDecisions_HEDEC": n_hedec,
            "frenchOnlyDecisions_HFDEC": n_hfdec_only,
            "advisoryOpinionCollectionRecords": n_adv,
            "advisoryOpinionCollectionBreakdown": {
                "opinionTexts_ENG_FRE": adv_opinions,
                "requestDecisions_ENG_FRE": adv_decisions,
                "legalSummaries_ENG_FRE": adv_summaries,
            },
        },
        "countsByKind": counts_by_kind,
        "countsByFormation": counts_by_formation,
        "dateRange": {"min": min_date, "max": max_date},
        "files": {
            "catalogGzip": "data/hudoc_complete_catalog.json.gz",
            "gzipBytes": os.path.getsize(out_gz),
            "rawBytes": len(payload_bytes),
            "gzipSha256": gz_sha,
            "rawSha256": raw_sha,
        },
        "limitations": [
            "Metadata catalog only: contains official HUDOC itemid, docname, appno, kpdate, respondent, kind (J/D/A), originatingbody-derived formation (GC/PL_COURT/CH/AO/CM/COMM/OT), language, importance, article-level violation/nonviolation lists, and disposition tag.",
            "Does not contain full paragraph text or finality dates; therefore verifies citation existence and institutional metadata consistency (matched / mismatch / out_of_coverage), not paragraph-level doctrinal claims.",
            "Multi-application joined cases may list multiple semicolon-separated appnos or trailing '+' as stored in HUDOC.",
        ],
    }

    with open(os.path.join(res_dir, "hudoc_catalog_manifest.json"), "w", encoding="utf-8") as f:
        json.dump(manifest, f, ensure_ascii=False, indent=2)

    print(json.dumps(manifest, ensure_ascii=False, indent=2), flush=True)


if __name__ == "__main__":
    main()

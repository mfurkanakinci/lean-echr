#!/usr/bin/env python3
"""Unified Layer 1 + Layer 2 Neuro-Symbolic Verifier CLI (`verify_dossier.py`).

Combines:
  1) Layer 1 Treaty Registry lookup (`data/treaty_registry.json`, 46 active CoE
     States + former Contracting Party Russia) -> authoritatively overrides
     caller-supplied dates/statuses and flags any conflict as an internal contradiction.
  2) Layer 2 Compiled Lean 4 Verifier (`lean/.lake/build/bin/echr verify --stdin`)
     covering Vertical A (M3 x M6 x M2 x M4) and Vertical B (M5 x M4 x M9 x M2 + M8).
  3) Layer 1 Exhaustive HUDOC Citation Checker (`data/hudoc_complete_catalog.json.gz`,
     83,078 official judgments, decisions, and advisory-opinion collection records,
     1955-2026) with strict single-record joint matching and 3-state semantics:
     `matched` | `mismatch` | `out_of_coverage`.

Exit codes:
  0 = no contradicted/premature claims and no citation mismatches
  2 = at least one contradicted/premature claim or citation mismatch detected
  1 = invalid JSON / schema / runtime error
"""
import argparse
import gzip
import hashlib
import json
import os
import re
import subprocess
import sys
import unicodedata

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_BIN = os.path.join(ROOT, "lean", ".lake", "build", "bin", "echr")
TREATY_PATH = os.path.join(ROOT, "data", "treaty_registry.json")
HUDOC_PATH = os.path.join(ROOT, "data", "hudoc_complete_catalog.json.gz")


def load_treaty_registry():
    with open(TREATY_PATH, "r", encoding="utf-8") as f:
        return json.load(f)


def normalize_title(t: str) -> str:
    s = unicodedata.normalize("NFKD", t or "").encode("ascii", "ignore").decode("ascii").upper()
    s = re.sub(r"^CASE OF\s+", "", s)
    s = re.sub(r"^AFFAIRE\s+", "", s)
    s = re.sub(r"\s*\(DEC\.?\)", "", s)
    s = re.sub(r"\s*\[GC\]", "", s)
    s = re.sub(r"[^A-Z0-9]+", " ", s).strip()
    return s


RESPONDENT_ALIASES = {
    "TURKIYE": "TURKEY",
    "TURQUIE": "TURKEY",
    "ROYAUME UNI": "UNITED KINGDOM",
    "UK": "UNITED KINGDOM",
    "RUSSIAN FEDERATION": "RUSSIA",
    "RUSSIE": "RUSSIA",
    "FEDERATION DE RUSSIE": "RUSSIA",
    "ALLEMAGNE": "GERMANY",
    "ITALIE": "ITALY",
    "ESPAGNE": "SPAIN",
    "POLOGNE": "POLAND",
    "GRECE": "GREECE",
    "BELGIQUE": "BELGIUM",
    "PAYS BAS": "NETHERLANDS",
    "THE NETHERLANDS": "NETHERLANDS",
    "SUISSE": "SWITZERLAND",
    "SUEDE": "SWEDEN",
    "NORVEGE": "NORWAY",
    "AUTRICHE": "AUSTRIA",
    "HONGRIE": "HUNGARY",
    "ROUMANIE": "ROMANIA",
    "BULGARIE": "BULGARIA",
    "CROATIE": "CROATIA",
    "SERBIE": "SERBIA",
    "SLOVAQUIE": "SLOVAKIA",
    "SLOVENIE": "SLOVENIA",
    "REPUBLIQUE TCHEQUE": "CZECH REPUBLIC",
    "CZECHIA": "CZECH REPUBLIC",
    "LITUANIE": "LITHUANIA",
    "LETTONIE": "LATVIA",
    "ESTONIE": "ESTONIA",
    "FINLANDE": "FINLAND",
    "IRLANDE": "IRELAND",
    "ISLANDE": "ICELAND",
    "CHYPRE": "CYPRUS",
    "ARMENIE": "ARMENIA",
    "AZERBAIDJAN": "AZERBAIJAN",
    "GEORGIE": "GEORGIA",
    "MOLDAVIE": "MOLDOVA",
    "REPUBLIC OF MOLDOVA": "MOLDOVA",
    "REPUBLIQUE DE MOLDOVA": "MOLDOVA",
    "BOSNIE HERZEGOVINE": "BOSNIA AND HERZEGOVINA",
    "MACEDOINE DU NORD": "NORTH MACEDONIA",
    "ALBANIE": "ALBANIA",
    "DANEMARK": "DENMARK",
}

TITLE_STOPWORDS = {
    "V", "C", "THE", "AND", "OTHERS", "AUTRES", "OF", "NO", "IN", "RE",
    "CASE", "AFFAIRE", "ET", "DE", "LA", "LE", "LES", "DU", "DES",
}


def split_parties(norm_title: str) -> tuple[str, str | None]:
    """Split a normalized title into (applicant_side, respondent_side_or_None)."""
    if norm_title.startswith("V ") or norm_title.startswith("C "):
        return "", norm_title[2:].strip()
    for sep in (" V ", " C "):
        if sep in norm_title:
            left, right = norm_title.split(sep, 1)
            return left.strip(), right.strip()
    return norm_title, None


def normalize_respondent_side(resp: str) -> str:
    s = resp.strip()
    # Strip trailing parenthetical-turned-tokens like "AND OTHERS" / "ET AUTRES"
    s = re.sub(r"\b(AND OTHERS|ET AUTRES)\b", "", s).strip()
    s = re.sub(r"\s+", " ", s).strip()
    for k, v in RESPONDENT_ALIASES.items():
        if s == k:
            return v
        s = re.sub(rf"\b{re.escape(k)}\b", v, s)
    return s.strip()


def sides_compatible(a: str, b: str) -> bool:
    if not a or not b:
        return False
    if a == b:
        return True
    ta = [w for w in a.split() if w not in TITLE_STOPWORDS]
    tb = [w for w in b.split() if w not in TITLE_STOPWORDS]
    if not ta or not tb:
        return a == b
    sa, sb = set(ta), set(tb)
    common = sa & sb
    if not common:
        return False
    return (len(common) / min(len(sa), len(sb))) >= 0.5


def titles_compatible(claimed_title: str, record_title: str) -> bool:
    nc = normalize_title(claimed_title)
    nr = normalize_title(record_title)
    if not nc or not nr:
        return True
    if nc == nr:
        return True
    ac, rc = split_parties(nc)
    ar, rr = split_parties(nr)
    # Applicant side MUST be non-empty and match the record's applicant side
    # (prevents bare respondent names like "Turkey" or "v. Turkey" from matching "Salduz v. Turkey").
    if not ac or not sides_compatible(ac, ar):
        return False
    # If the caller named a respondent state, every claimed respondent token must appear
    # in the record's normalized respondent side (prevents "Salduz v. France" and
    # "Salduz v. France and Turkey" from matching "Salduz v. Turkey").
    if rc is not None:
        if rr is None:
            return False
        nrc = normalize_respondent_side(rc)
        nrr = normalize_respondent_side(rr)
        if not nrc or not nrr:
            return False
        tc = {w for w in nrc.split() if w not in TITLE_STOPWORDS}
        tr = {w for w in nrr.split() if w not in TITLE_STOPWORDS}
        if not tc or not tr or not tc.issubset(tr):
            return False
    return True


def load_hudoc_index():
    with gzip.open(HUDOC_PATH, "rt", encoding="utf-8") as f:
        records = json.load(f)
    by_id = {}
    by_appno = {}
    by_norm_title = {}
    for rec in records:
        by_id[rec["id"]] = rec
        app_raw = rec.get("a") or ""
        for part in app_raw.split(";"):
            p = part.strip().rstrip("+").strip()
            if p:
                by_appno.setdefault(p, []).append(rec)
        nt = normalize_title(rec.get("t") or "")
        if nt:
            by_norm_title.setdefault(nt, []).append(rec)
    return records, by_id, by_appno, by_norm_title


def enrich_protocol_claims(claims: list, treaty_reg: dict) -> list:
    """Authoritatively bind `protocol_binding` claims to `data/treaty_registry.json`.
    Caller-supplied fields can NEVER override official registry values; any conflicting
    user-supplied status or date is recorded in `internalContradictions`.
    """
    enriched = []
    treaties = treaty_reg["treaties"]
    states = treaty_reg["states"]
    for c in claims:
        c2 = dict(c)
        if c2.get("kind") == "protocol_binding":
            sc = str(c2.get("stateCode") or "").strip().upper()
            pr = str(c2.get("protocol") or "").strip().upper()
            if sc:
                c2["stateCode"] = sc
            if pr:
                c2["protocol"] = pr
            st_obj = states.get(sc) if sc else None
            tr_obj = treaties.get(pr) if pr else None
            conflicts = list(c2.get("internalContradictions") or [])
            if st_obj and pr and pr in st_obj["instruments"]:
                inst = st_obj["instruments"][pr]
                auth_status = inst["status"] if inst["datePrecision"] != "status_only" else "status_only"
                auth_eif = inst.get("entryIntoForce")
                auth_den = inst.get("cessationDate")

                # General treaty entry-into-force floor check: if eventDate < general EIF,
                # protocol could NEVER be in force for any State regardless of status_only!
                ev = c2.get("eventDate")
                gen_eif = tr_obj.get("generalEntryIntoForce") if tr_obj else None
                if ev and gen_eif and re.match(r"^\d{4}-\d{2}-\d{2}$", str(ev)) and ev < gen_eif and auth_status == "status_only":
                    auth_status = "ratified"
                    auth_eif = gen_eif

                # Detect any caller attempt to contradict authoritative treaty registry
                user_status = c2.get("registryStatus")
                if user_status and user_status != auth_status:
                    conflicts.append(
                        f"TreatyRegistry:caller_status '{user_status}' conflicts with authoritative registry '{auth_status}' for {sc}/{pr}"
                    )
                user_eif = c2.get("entryIntoForceDate")
                if user_eif and (auth_eif is None or user_eif != auth_eif):
                    conflicts.append(
                        f"TreatyRegistry:caller_entryIntoForceDate '{user_eif}' conflicts with authoritative registry '{auth_eif}' for {sc}/{pr}"
                    )
                user_den = c2.get("denunciationEffectiveDate")
                if user_den and user_den != auth_den:
                    conflicts.append(
                        f"TreatyRegistry:caller_denunciationEffectiveDate '{user_den}' conflicts with authoritative registry '{auth_den}' for {sc}/{pr}"
                    )

                # Authoritatively overwrite with official registry values
                c2["registryStatus"] = auth_status
                if auth_eif is not None:
                    c2["entryIntoForceDate"] = auth_eif
                else:
                    c2.pop("entryIntoForceDate", None)
                if auth_den is not None:
                    c2["denunciationEffectiveDate"] = auth_den
                else:
                    c2.pop("denunciationEffectiveDate", None)
                if conflicts:
                    c2["internalContradictions"] = conflicts
            else:
                # Missing or unknown state/protocol: NEVER trust caller-supplied treaty dates!
                if c2.get("entryIntoForceDate") or c2.get("denunciationEffectiveDate") or c2.get("registryStatus"):
                    conflicts.append(
                        f"TreatyRegistry:unverified_caller_dates_rejected_for_missing_or_unknown_entry '{sc or 'MISSING'}/{pr or 'MISSING'}'"
                    )
                c2["registryStatus"] = "unknown_state_or_protocol"
                c2.pop("entryIntoForceDate", None)
                c2.pop("denunciationEffectiveDate", None)
                if conflicts:
                    c2["internalContradictions"] = conflicts
        enriched.append(c2)
    return enriched


def evaluate_record_against_citation(rec: dict, cit: dict, all_candidates: list) -> tuple[list[str], list[str]]:
    """Check ALL supplied citation fields jointly against ONE single HUDOC record."""
    mismatches = []
    notes = []

    appno = (cit.get("appno") or "").strip()
    case_name = (cit.get("caseName") or "").strip()
    claimed_formation = (cit.get("claimedFormation") or "").upper().strip()
    claimed_resp = (cit.get("claimedRespondent") or "").upper().strip()
    claimed_year = str(cit.get("claimedYear") or "").strip()
    claimed_kind = (cit.get("claimedKind") or "").upper().strip()
    claimed_viol = str(cit.get("claimedViolationArticle") or "").strip()
    claimed_nonviol = str(cit.get("claimedNonViolationArticle") or "").strip()

    if appno:
        rec_apps = [p.strip().rstrip("+").strip() for p in (rec.get("a") or "").split(";") if p.strip()]
        if rec_apps and appno not in rec_apps:
            mismatches.append(
                f"appno_mismatch: claimed '{appno}', HUDOC record {rec['id']} has appno '{rec.get('a')}'."
            )

    if case_name and not titles_compatible(case_name, rec.get("t") or ""):
        mismatches.append(
            f"case_name_mismatch: claimed '{case_name}', HUDOC record {rec['id']} is titled '{rec.get('t')}'."
        )

    gc_judgments = [r for r in all_candidates if r.get("f") == "GC" and r.get("k") == "J"]
    if claimed_formation == "CH" and gc_judgments:
        gc = gc_judgments[0]
        if claimed_year and gc.get("d", "").startswith(claimed_year):
            mismatches.append(
                f"formation_mismatch: {gc['t']} ({gc['d']}, {gc['id']}) is a Grand Chamber (GC) judgment, not Chamber (CH)."
            )
        elif not claimed_year or claimed_year < gc.get("d", "")[:4]:
            mismatches.append(
                f"chamber_superseded_by_grand_chamber: Grand Chamber judgment exists for appno {gc['a']} ({gc['d']}, {gc['id']})."
            )
    elif claimed_formation and rec.get("f") != claimed_formation:
        mismatches.append(
            f"formation_mismatch: claimed '{claimed_formation}', HUDOC record {rec['id']} has '{rec.get('f')}'."
        )

    if claimed_kind and rec.get("k") != claimed_kind:
        mismatches.append(
            f"kind_mismatch: claimed '{claimed_kind}', HUDOC record {rec['id']} has '{rec.get('k')}'."
        )

    if claimed_resp:
        resps = [x.strip().upper() for x in (rec.get("r") or "").split(";") if x.strip()]
        if resps and claimed_resp not in resps:
            mismatches.append(
                f"respondent_mismatch: claimed '{claimed_resp}', HUDOC record {rec['id']} has respondent '{rec.get('r')}'."
            )

    if claimed_year and rec.get("d") and not rec["d"].startswith(claimed_year):
        mismatches.append(
            f"year_mismatch: claimed '{claimed_year}', HUDOC record {rec['id']} is dated '{rec.get('d')}'."
        )

    v_list = rec.get("v") or []
    nv_list = rec.get("nv") or []
    if claimed_viol:
        if not v_list and not nv_list:
            notes.append(f"article_outcome_out_of_coverage: HUDOC metadata for {rec['id']} has empty violation/nonviolation lists.")
        else:
            in_v = any(x == claimed_viol or x.startswith(claimed_viol + "-") for x in v_list)
            in_nv = any(x == claimed_viol or x.startswith(claimed_viol + "-") for x in nv_list)
            if not in_v and in_nv:
                mismatches.append(
                    f"article_outcome_mismatch: claimed violation of Art. {claimed_viol}, but HUDOC {rec['id']} lists Art. {claimed_viol} only under non-violation ({nv_list})."
                )
            elif not in_v:
                mismatches.append(
                    f"article_outcome_mismatch: claimed violation of Art. {claimed_viol}, not present in HUDOC violation list ({v_list})."
                )
            elif in_v and in_nv:
                notes.append(
                    f"dual_article_outcome_in_hudoc: Art. {claimed_viol} appears in BOTH violation and non-violation lists for {rec['id']} (distinct sub-complaints)."
                )

    if claimed_nonviol:
        if not v_list and not nv_list:
            notes.append(f"article_outcome_out_of_coverage: HUDOC metadata for {rec['id']} has empty violation/nonviolation lists.")
        else:
            in_v = any(x == claimed_nonviol or x.startswith(claimed_nonviol + "-") for x in v_list)
            in_nv = any(x == claimed_nonviol or x.startswith(claimed_nonviol + "-") for x in nv_list)
            if not in_nv and in_v:
                mismatches.append(
                    f"article_outcome_mismatch: claimed non-violation of Art. {claimed_nonviol}, but HUDOC {rec['id']} lists Art. {claimed_nonviol} only under violation ({v_list})."
                )
            elif not in_nv:
                mismatches.append(
                    f"article_outcome_mismatch: claimed non-violation of Art. {claimed_nonviol}, not present in HUDOC non-violation list ({nv_list})."
                )

    return mismatches, notes


def verify_citation(cit: dict, by_id: dict, by_appno: dict, by_norm_title: dict) -> dict:
    cit_id = cit.get("citationId", "cit")
    itemid = (cit.get("itemid") or "").strip()
    appno = (cit.get("appno") or "").strip()
    case_name = (cit.get("caseName") or "").strip()

    candidates = []
    match_method = "none"
    if itemid:
        if itemid in by_id:
            candidates = [by_id[itemid]]
            match_method = "itemid"
        elif appno and appno in by_appno:
            known_ids = [r["id"] for r in by_appno[appno][:5]]
            return {
                "citationId": cit_id,
                "status": "mismatch",
                "matchMethod": "appno_with_invalid_itemid",
                "mismatches": [
                    f"itemid_mismatch: claimed HUDOC itemid '{itemid}' does not exist in catalog; appno '{appno}' corresponds to {known_ids}."
                ],
                "notes": [],
                "primaryRecord": {
                    "itemid": by_appno[appno][0]["id"],
                    "title": by_appno[appno][0]["t"],
                    "appno": by_appno[appno][0]["a"],
                    "date": by_appno[appno][0]["d"],
                    "respondent": by_appno[appno][0]["r"],
                    "kind": by_appno[appno][0]["k"],
                    "formation": by_appno[appno][0]["f"],
                    "hudocUrl": f"https://hudoc.echr.coe.int/eng?i={by_appno[appno][0]['id']}",
                },
                "totalMatchingRecords": len(by_appno[appno]),
            }
        else:
            return {
                "citationId": cit_id,
                "status": "out_of_coverage",
                "reason": f"Claimed HUDOC itemid '{itemid}' not found in {len(by_id):,}-record HUDOC catalog.",
                "matchedRecords": [],
            }
    elif appno and appno in by_appno:
        candidates = by_appno[appno]
        match_method = "appno"
    elif case_name:
        nt = normalize_title(case_name)
        if nt in by_norm_title:
            candidates = by_norm_title[nt]
            match_method = "exact_normalized_title"

    if not candidates:
        return {
            "citationId": cit_id,
            "status": "out_of_coverage",
            "reason": f"No exact match by itemid, appno, or normalized title in {len(by_id):,}-record HUDOC catalog (pending/communicated cases and single-judge decisions are not published in HUDOC).",
            "matchedRecords": [],
        }

    # Evaluate every candidate jointly on ALL supplied fields; pick the record with fewest mismatches
    # (preferring Grand Chamber > Chamber > Decision on ties).
    rank = {"GC": 0, "CH": 1, "CM": 2, "PL": 3, "AO": 4, "OT": 5}
    scored = []
    for rec in candidates:
        mm, nt = evaluate_record_against_citation(rec, cit, candidates)
        scored.append((len(mm), rank.get(rec.get("f", "OT"), 9), rec, mm, nt))
    scored.sort(key=lambda x: (x[0], x[1], x[2].get("d", "")))
    _, _, primary, mismatches, notes = scored[0]

    v_list = primary.get("v") or []
    nv_list = primary.get("nv") or []
    claimed_viol = str(cit.get("claimedViolationArticle") or "").strip()
    claimed_nonviol = str(cit.get("claimedNonViolationArticle") or "").strip()

    if mismatches:
        status = "mismatch"
    elif (claimed_viol or claimed_nonviol) and not v_list and not nv_list:
        status = "out_of_coverage"
    else:
        status = "matched"

    return {
        "citationId": cit_id,
        "status": status,
        "matchMethod": match_method,
        "mismatches": mismatches,
        "notes": notes,
        "primaryRecord": {
            "itemid": primary["id"],
            "title": primary["t"],
            "appno": primary["a"],
            "date": primary["d"],
            "respondent": primary["r"],
            "kind": primary["k"],
            "formation": primary["f"],
            "violation": primary["v"],
            "nonviolation": primary["nv"],
            "disposition": primary.get("disp", ""),
            "hudocUrl": f"https://hudoc.echr.coe.int/eng?i={primary['id']}",
        },
        "totalMatchingRecords": len(candidates),
    }


def main():
    ap = argparse.ArgumentParser(description="lean-echr v0.2.0 Layer 1 + Layer 2 Neuro-Symbolic Verifier")
    ap.add_argument("--input", help="Path to JSON dossier file")
    ap.add_argument("--stdin", action="store_true", help="Read JSON dossier from stdin")
    args = ap.parse_args()

    if args.stdin:
        raw = sys.stdin.read()
    elif args.input:
        with open(args.input, "r", encoding="utf-8") as f:
            raw = f.read()
    else:
        ap.error("Provide --input <file.json> or --stdin")

    try:
        dossier = json.loads(raw)
    except Exception as e:
        print(f"JSON parse error: {e}", file=sys.stderr)
        sys.exit(1)

    treaty_reg = load_treaty_registry()
    claims = enrich_protocol_claims(dossier.get("claims", []), treaty_reg)
    citations = dossier.get("citations", [])

    lean_payload = json.dumps({"claims": claims}, ensure_ascii=False)
    proc = subprocess.run(
        [LEAN_BIN, "verify", "--stdin"],
        input=lean_payload,
        capture_output=True,
        text=True,
    )
    if proc.returncode == 1:
        print(proc.stderr or proc.stdout, file=sys.stderr)
        sys.exit(1)

    lean_report = json.loads(proc.stdout)

    citation_results = []
    if citations:
        _, by_id, by_appno, by_norm_title = load_hudoc_index()
        for cit in citations:
            citation_results.append(verify_citation(cit, by_id, by_appno, by_norm_title))

    cit_mismatches = sum(1 for c in citation_results if c["status"] == "mismatch")
    cit_matched = sum(1 for c in citation_results if c["status"] == "matched")
    cit_ooc = sum(1 for c in citation_results if c["status"] == "out_of_coverage")

    final_exit = 2 if (lean_report["exitCode"] == 2 or cit_mismatches > 0) else 0
    input_sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()

    out = {
        "schemaVersion": "0.2.0",
        "reproducibility": {
            "inputSha256": input_sha,
            "treatyRegistryVersion": treaty_reg["schemaVersion"],
            "treatyRegistryDate": treaty_reg["generatedDate"],
            "hudocCatalog": "data/hudoc_complete_catalog.json.gz (83,078 records, 1955-2026)",
            "leanBinary": "lean/.lake/build/bin/echr",
        },
        "exitCode": final_exit,
        "summary": {
            "leanClaims": lean_report["summary"],
            "citations": {
                "total": len(citation_results),
                "matched": cit_matched,
                "mismatch": cit_mismatches,
                "outOfCoverage": cit_ooc,
            },
        },
        "claimResults": lean_report["results"],
        "citationResults": citation_results,
    }
    print(json.dumps(out, ensure_ascii=False, indent=2))
    sys.exit(final_exit)


if __name__ == "__main__":
    main()

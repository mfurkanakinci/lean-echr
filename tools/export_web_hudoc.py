#!/usr/bin/env python3
"""Export the complete 83,089-record official HUDOC catalog (6-tier originatingbody, 1955-2026) into
web-ready JSON bundles for echr.mfurkan.dev (zero cherry-picking):
  - hudoc_featured.json       (all GC + Plenary Court + AO + Importance 1-2 judgments & Importance 1 decisions)
  - hudoc_all_judgments.json  (all 29,507 official judgments, 1959-2026)
  - hudoc_all_decisions.json  (all 53,512 decisions + 70 advisory-opinion collection records = 53,582, 1955-2026)
"""
import gzip
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CATALOG_GZ = os.path.join(ROOT, "data", "hudoc_complete_catalog.json.gz")

CIRCUMFLEX_MAP = str.maketrans({
    "â": "a", "Â": "A",
    "î": "i", "Î": "I",
    "û": "u", "Û": "U",
})


def norm_art(a: str) -> str:
    s = a.strip()
    if not s:
        return ""
    if s.startswith("P"):
        # e.g. P1-1 -> P1-Art.1, P4-2 -> P4-Art.2
        m = re.match(r"^(P\d+)-(\d+)", s)
        if m:
            return f"{m.group(1)}-Art.{m.group(2)}"
        return s
    m = re.match(r"^(\d+)", s)
    if m:
        return f"Art.{m.group(1)}"
    return s


def map_modules(arts: list[str]) -> list[str]:
    mods = set()
    for a in arts:
        if a in ("Art.1", "Art.32", "Art.56", "Art.57", "Art.58"):
            mods.add("M1")
        elif a in ("Art.34", "Art.35"):
            mods.add("M2")
        elif a in ("Art.15", "Art.16", "Art.17", "Art.18"):
            mods.add("M3")
        elif a in ("Art.37", "Art.39", "Art.41", "Art.43", "Art.44", "Art.46"):
            mods.add("M4")
        elif a in ("Art.2", "Art.3", "Art.4"):
            mods.add("M5")
        elif a == "Art.5":
            mods.add("M6")
        elif a in ("Art.6", "Art.7"):
            mods.add("M7")
        elif a in ("Art.8", "Art.9", "Art.10", "Art.11"):
            mods.add("M8")
        elif a in ("Art.12", "Art.13", "Art.14") or a.startswith("P"):
            mods.add("M9")
    return sorted(mods)


def to_web_row(r: dict) -> dict:
    v_set = sorted(set(x for x in (norm_art(a) for a in r.get("v") or []) if x))
    n_set = sorted(set(x for x in (norm_art(a) for a in r.get("nv") or []) if x))
    mods = map_modules(v_set + n_set)
    imp = int(r["i"]) if str(r.get("i", "")).isdigit() else 4
    d = r.get("d") or ""
    yr = int(d[:4]) if len(d) >= 4 and d[:4].isdigit() else 0
    period = "2022-2026" if yr >= 2022 else ("2010-2021" if yr >= 2010 else "1955-2009")
    row = {
        "id": r["id"],
        "t": (r.get("t") or "").translate(CIRCUMFLEX_MAP),
        "a": r.get("a") or "",
        "d": d,
        "r": r.get("r") or "",
        "k": r.get("k") or "J",
        "f": r.get("f") or "OT",
        "i": imp,
        "v": v_set,
        "n": n_set,
        "m": mods,
        "p": period,
    }
    if r.get("disp"):
        row["disp"] = r["disp"]
    return row


def main():
    out_dir = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, "results", "web_hudoc")
    os.makedirs(out_dir, exist_ok=True)

    with gzip.open(CATALOG_GZ, "rt", encoding="utf-8") as f:
        raw = json.load(f)

    all_rows = [to_web_row(r) for r in raw]
    judgments = [r for r in all_rows if r["k"] == "J"]
    decisions = [r for r in all_rows if r["k"] in ("D", "A")]
    featured = [
        r for r in all_rows
        if r["f"] in ("GC", "PL_COURT", "AO") or (r["k"] == "J" and r["i"] in (1, 2)) or (r["k"] == "D" and r["i"] == 1)
    ]

    resp_counts = {}
    for r in all_rows:
        for p in (r["r"] or "").split(";"):
            p = p.strip()
            if p:
                resp_counts[p] = resp_counts.get(p, 0) + 1
    top_resps = [k for k, _ in sorted(resp_counts.items(), key=lambda kv: -kv[1])[:30]]

    meta_common = {
        "version": "2026-12-12.v021",
        "selectionPolicy": "complete_exhaustive_no_cherry_picking",
        "dateRange": {"min": "1955-09-23", "max": "2026-12-10"},
        "totalAllRecords": len(all_rows),
        "totalAllJudgments": len(judgments),
        "totalAllDecisionsAndAdvisory": len(decisions),
        "totalAdvisoryOpinions": sum(1 for r in all_rows if r["k"] == "A"),
        "totalFeaturedRecords": len(featured),
        "grandChamberTotal": sum(1 for r in all_rows if r["f"] == "GC"),
        "plenaryTotal": sum(1 for r in all_rows if r["f"] == "PL_COURT"),
        "commissionTotal": sum(1 for r in all_rows if r["f"] == "COMM"),
        "importance1And2Total": sum(1 for r in all_rows if r["i"] in (1, 2)),
        "distinctRespondents": len(resp_counts),
        "topRespondents": top_resps,
    }

    for fname, subset in [
        ("hudoc_featured.json", featured),
        ("hudoc_all_judgments.json", judgments),
        ("hudoc_all_decisions.json", decisions),
    ]:
        p = os.path.join(out_dir, fname)
        payload = {"meta": meta_common, "cases": subset}
        raw_bytes = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        with open(p, "wb") as f:
            f.write(raw_bytes)
        print(f"Wrote {fname}: {len(subset):,} records ({len(raw_bytes)/1024/1024:.2f} MB)")


if __name__ == "__main__":
    main()

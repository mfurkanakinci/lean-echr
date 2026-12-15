#!/usr/bin/env python3
"""Strict zero-drift verifier for root `formalisation.json` (STANDARDS.md Section 1).

Checks:
  1. All 8 required STANDARDS.md Section 1 fields (`jurisdiction`, `scope`, `as_of`,
     `sources`, `levels`, `prover`, `results`, `licence`).
  2. Dual license exact match (`{"code": "Apache-2.0", "data": "CC-BY-4.0"}`).
  3. Every `sha256` (and optional `pdfSha256`) is strictly 64 lowercase hex digits.
  4. Every `localFile` exists on disk and its SHA-256 matches `sha256` exactly.
  5. Every `metrics` entry matches committed `results/*.json` & `data/art15_derogation_register.json`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
HEX64 = re.compile(r"^[0-9a-f]{64}$")
REQUIRED_KEYS = ("jurisdiction", "scope", "as_of", "sources", "levels", "prover", "results", "licence")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Strict CI mode.")
    _ = parser.parse_args()

    errors: list[str] = []
    fpath = REPO_ROOT / "formalisation.json"
    if not fpath.exists():
        print("ERROR: formalisation.json missing.", file=sys.stderr)
        return 1

    f = json.loads(fpath.read_text(encoding="utf-8"))
    for k in REQUIRED_KEYS:
        if k not in f:
            errors.append(f"Missing required STANDARDS.md field: {k}")

    if f.get("licence") != {"code": "Apache-2.0", "data": "CC-BY-4.0"}:
        errors.append(f"Unexpected licence: {f.get('licence')}")

    sources = f.get("sources", [])
    if not sources:
        errors.append("sources list is empty")

    source_ids = {s.get("id") for s in sources}
    for req_sid in ("convention_eng", "convention_fra", "rules_court_eng", "treaty_registry", "coe_art15_ukraine_2022_jj9325c"):
        if req_sid not in source_ids:
            errors.append(f"Missing required pinned source entry in formalisation.json: {req_sid}")

    for s in sources:
        sid = s.get("id", "<unnamed>")
        sha = s.get("sha256", "")
        if not HEX64.match(sha):
            errors.append(f"Source {sid}: invalid 64-hex sha256 ({sha!r})")
        if "pdfSha256" in s and not HEX64.match(s["pdfSha256"]):
            errors.append(f"Source {sid}: invalid 64-hex pdfSha256 ({s['pdfSha256']!r})")
        if "localFile" in s:
            lf = REPO_ROOT / s["localFile"]
            if not lf.exists():
                errors.append(f"Source {sid}: missing localFile {s['localFile']}")
            else:
                got = hashlib.sha256(lf.read_bytes()).hexdigest()
                if got != sha:
                    errors.append(f"Source {sid}: SHA-256 mismatch on {s['localFile']}: expected {sha}, got {got}")

    # Cross-check metrics against committed results/*.json and register
    ax = json.loads((REPO_ROOT / "results" / "axiom_audit.json").read_text(encoding="utf-8"))
    nc = json.loads((REPO_ROOT / "results" / "negative_controls.json").read_text(encoding="utf-8"))
    ta = json.loads((REPO_ROOT / "results" / "treaty_anchors.json").read_text(encoding="utf-8"))
    bp = json.loads((REPO_ROOT / "results" / "blueprint.json").read_text(encoding="utf-8"))
    reg = json.loads((REPO_ROOT / "data" / "art15_derogation_register.json").read_text(encoding="utf-8"))
    hud = json.loads((REPO_ROOT / "results" / "hudoc_catalog_manifest.json").read_text(encoding="utf-8"))
    sc = json.loads((REPO_ROOT / "results" / "scale_v3_4_eval.json").read_text(encoding="utf-8"))
    ri = json.loads((REPO_ROOT / "results" / "reading_invariance_eval.json").read_text(encoding="utf-8"))
    cb = json.loads((REPO_ROOT / "results" / "claim_bundles_eval.json").read_text(encoding="utf-8"))
    cv = json.loads((REPO_ROOT / "results" / "coverage_and_votes_eval.json").read_text(encoding="utf-8"))

    expected_metrics = {
        "modules": len(ax["modules"]),
        "publicTheorems": ax["totalPublicTheorems"],
        "universalTheorems": ax["universalTheorems"],
        "zeroAxiomTheorems": ax["zeroAxiomTheorems"],
        "negativeControls": nc["totalControls"],
        "treatyTextChecksEnFr": ta["totalChecks"],
        "blueprintNodes": bp["summary"]["totalNodes"],
        "derogationRegisterEntries": reg["totalEntries"],
        "derogatingStatesCovered": reg["distinctStates"],
        "hudocMetadataRecords": hud["totalRecords"],
        "blindScaleEvalJudgments": sc["evaluatedCases"],
        "readingInvarianceCasesEvaluated": ri["evaluatedCases"],
        "readingInvarianceModeASensitive": ri["modeA_seedBase22_readingInvariant"]["statusCounts"]["reading_sensitive"],
        "readingInvarianceModeBSensitive": ri["modeB_chronologicalLFO_readingInvariant"]["statusCounts"]["reading_sensitive"],
        "claimBundlesVerified": cb["summary"]["realBundlesVerified"],
        "claimBundlesCorruptedRejected": cb["summary"]["corruptedBundlesRejected"],
        "svEchrArt10MatchedCases": cv["svEchrSplitVoteCrossAnalysis"]["art10CrossAnalysis"]["groundTruthOutcomeAgreement"]["matched"],
        "svEchrArt10SplitVoteCases": cv["svEchrSplitVoteCrossAnalysis"]["art10CrossAnalysis"]["voteDistribution"]["splitVote"],
    }
    if f.get("metrics") != expected_metrics:
        errors.append(f"metrics mismatch:\n  formalisation.json={f.get('metrics')}\n  expected={expected_metrics}")

    if errors:
        print("ERROR: formalisation.json verification failed:", file=sys.stderr)
        for e in errors:
            print("  -", e, file=sys.stderr)
        return 1

    print(f"OK: formalisation.json verified ({len(sources)} pinned sources, all 64-hex SHA-256 & metrics exact, 0 drift).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

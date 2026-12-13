#!/usr/bin/env python3
"""Evaluate Reading-Invariant Precedent Reasoning (`Echr.Core.ReadingInvariance`)
over all 918 blind pan-European HUDOC cases from `results/scale_v3_4_eval.json`.

Calls the compiled Lean 4 executable `lake exe echr reading-invariance --stdin`
(NO Python shadow evaluator!) in two modes:
  - Mode A: 22 verified Strasbourg seeds with canonical reading expansion
  - Mode B: 22 seeds + 199 chronological (< t) LFO blind-pool precedents with canonical reading expansion

Also verifies soundness consistency against the fixed-reading baseline in
`results/scale_v3_4_eval.json` and summarizes smallest single-dimension
counterfactual flips.

Usage:
  python3 tools/eval_reading_invariance.py          # write results/reading_invariance_eval.json
  python3 tools/eval_reading_invariance.py --check  # strict zero-drift CI verification
"""

from __future__ import annotations

import argparse
import json
import math
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
ECHR_BIN = REPO_ROOT / "lean" / ".lake" / "build" / "bin" / "echr"
SCALE_EVAL = REPO_ROOT / "results" / "scale_v3_4_eval.json"
OUT_PATH = REPO_ROOT / "results" / "reading_invariance_eval.json"

DIM_POLARITY: dict[str, dict[str, str]] = {
    "Art.10": {
        "art10_speech_public_interest": "higher_favors_applicant",
        "art10_sanction_severity": "higher_favors_applicant",
        "art10_factual_basis_good_faith": "higher_favors_applicant",
        "art10_hate_violence_incitement": "higher_favors_state",
        "art10_domestic_balancing_quality": "higher_favors_state",
    },
    "Art.5§3-remand": {
        "art5_3_remand_duration_band": "higher_favors_applicant",
        "art5_3_individualised_reasons": "higher_favors_state",
        "art5_3_alternatives_considered": "higher_favors_state",
        "art5_3_special_diligence": "higher_favors_state",
    },
}


def build_extra_case(c: dict[str, Any]) -> dict[str, Any] | None:
    art = c["article"]
    pols = DIM_POLARITY[art]
    cons = c["consensusDimensions"]
    holding = "applicant" if c["groundTruth"] == "violation" else "state"
    ratio: dict[str, int] = {}
    counter: dict[str, int] = {}
    for dim_id, pol in pols.items():
        val = cons.get(dim_id, "unknown")
        if not isinstance(val, int):
            return None
        favors_holding = (holding == "applicant" and pol == "higher_favors_applicant") or (
            holding == "state" and pol == "higher_favors_state"
        )
        if favors_holding:
            ratio[dim_id] = val
        else:
            counter[dim_id] = val
    if not ratio:
        return None
    return {
        "caseId": c["blindId"],
        "hudocItemId": c["hudocItemId"],
        "caseName": c["blindId"],
        "article": art,
        "decisionDate": c["decisionDate"],
        "formation": c["formation"],
        "holding": holding,
        "ratioFactors": ratio,
        "counterFactors": counter,
        "canonicalExpansion": True,
    }


def run_reading_invariance_batch(payload: dict[str, Any]) -> tuple[list[dict[str, Any]], dict[str, list[int]]]:
    proc = subprocess.run(
        [str(ECHR_BIN), "reading-invariance", "--stdin"],
        input=json.dumps(payload, ensure_ascii=False),
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0 or not proc.stdout.strip():
        raise RuntimeError(f"Lean reading-invariance failed (rc={proc.returncode}): {proc.stderr[:400]}")
    out = json.loads(proc.stdout)
    return out["results"], out.get("poolReadingCountsByArticle", {})


def summarize_mode(
    cases: list[dict[str, Any]],
    results: list[dict[str, Any]],
    baseline_status_key: str,
) -> dict[str, Any]:
    status_counts: Counter[str] = Counter()
    by_article: dict[str, dict[str, Any]] = {}
    flip_dim_counts: Counter[str] = Counter()
    cases_with_flips = 0
    cases_with_step1_flips = 0
    soundness_violations: list[str] = []

    inv_aligned = 0
    inv_total = 0
    inv_app_aligned = 0
    inv_app_total = 0
    inv_st_aligned = 0
    inv_st_total = 0

    for c, r in zip(cases, results):
        art = c["article"]
        gt = c["groundTruth"]  # "violation" or "no_violation"
        st = r["invariantStatus"]
        base_st = c[baseline_status_key]
        status_counts[st] += 1

        # Soundness consistency check against fixed-reading baseline in scale_v3_4_eval.json
        # (canonicalReadingSpaceForCase includes originalReading p whenever admissible,
        # so any invariant status MUST agree with the baseline fixed-reading status!)
        expected_base_map = {
            "invariant_applicant": "constrained_applicant",
            "invariant_state": "constrained_state",
            "invariant_chapman_tension": "chapman_tension",
            "invariant_unconstrained": "unconstrained",
        }
        if st in expected_base_map and base_st != expected_base_map[st]:
            soundness_violations.append(f"{c['blindId']}: inv={st} vs baseline={base_st}")

        ab = by_article.setdefault(
            art,
            {
                "total": 0,
                "invariant_applicant": 0,
                "invariant_state": 0,
                "invariant_chapman_tension": 0,
                "invariant_unconstrained": 0,
                "reading_sensitive": 0,
                "invariantConstrainedAligned": 0,
                "invariantConstrainedTotal": 0,
            },
        )
        ab["total"] += 1
        ab[st] += 1

        if st == "invariant_applicant":
            inv_total += 1
            inv_app_total += 1
            ab["invariantConstrainedTotal"] += 1
            if gt == "violation":
                inv_aligned += 1
                inv_app_aligned += 1
                ab["invariantConstrainedAligned"] += 1
        elif st == "invariant_state":
            inv_total += 1
            inv_st_total += 1
            ab["invariantConstrainedTotal"] += 1
            if gt == "no_violation":
                inv_aligned += 1
                inv_st_aligned += 1
                ab["invariantConstrainedAligned"] += 1

        flips = r.get("counterfactualFlips", [])
        if flips:
            cases_with_flips += 1
            if any(f["stepDistance"] == 1 for f in flips):
                cases_with_step1_flips += 1
            for f in flips:
                flip_dim_counts[f["dimId"]] += 1

    if soundness_violations:
        raise RuntimeError(f"Soundness violation vs baseline: {soundness_violations[:5]}")

    for art, ab in by_article.items():
        t = ab["invariantConstrainedTotal"]
        ab["invariantConstrainedAlignmentRate"] = round(ab["invariantConstrainedAligned"] / t, 4) if t else None

    return {
        "totalCases": len(cases),
        "statusCounts": {
            "invariant_applicant": status_counts["invariant_applicant"],
            "invariant_state": status_counts["invariant_state"],
            "invariant_chapman_tension": status_counts["invariant_chapman_tension"],
            "invariant_unconstrained": status_counts["invariant_unconstrained"],
            "reading_sensitive": status_counts["reading_sensitive"],
        },
        "invariantConstrainedTotal": inv_total,
        "invariantConstrainedAligned": inv_aligned,
        "invariantConstrainedAlignmentRate": round(inv_aligned / inv_total, 4) if inv_total else None,
        "invariantApplicantAligned": inv_app_aligned,
        "invariantApplicantTotal": inv_app_total,
        "invariantStateAligned": inv_st_aligned,
        "invariantStateTotal": inv_st_total,
        "baselineSoundnessConsistent": True,
        "counterfactualFlips": {
            "casesWithAnyFlip": cases_with_flips,
            "casesWithStep1Flip": cases_with_step1_flips,
            "flipsByDimension": dict(sorted(flip_dim_counts.items())),
        },
        "byArticle": by_article,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Strict zero-drift CI verification mode.")
    args = parser.parse_args()

    if not ECHR_BIN.exists():
        print(f"ERROR: Missing compiled Lean binary at {ECHR_BIN}", file=sys.stderr)
        return 1

    scale = json.loads(SCALE_EVAL.read_text(encoding="utf-8"))
    cases = scale["cases"]
    assert len(cases) == 918, f"Expected 918 blind HUDOC cases, got {len(cases)}"

    # Mode A: 22 Strasbourg seeds with canonical reading expansion
    # Reading space size: each Art. 10 seed with 4-5 known facts gets ~6-7 readings;
    # each Art. 5§3-remand seed with 4 known facts gets ~5-6 readings.
    mode_a_queries = [
        {
            "queryId": c["blindId"],
            "article": c["article"],
            "queryDate": c["decisionDate"],
            "dimensions": c["consensusDimensions"],
            "includeSeeds": True,
            "expandSeeds": True,
            "computeCounterfactuals": True,
        }
        for c in cases
    ]
    res_a, pool_counts_a = run_reading_invariance_batch({"batch": mode_a_queries})
    sum_a = summarize_mode(cases, res_a, "modeA_status")

    # Mode B: 22 seeds + 199 chronological (< t) LFO pool with canonical reading expansion
    extra_pool = [ec for c in cases if (ec := build_extra_case(c)) is not None]
    assert len(extra_pool) == 199, f"Expected 199 complete-dimension LFO pool cases, got {len(extra_pool)}"

    # Chunk Mode B queries cleanly for fast execution with sharedExtraCases
    res_b: list[dict[str, Any]] = []
    pool_counts_b: dict[str, list[int]] = {}
    chunk_size = 150
    for i in range(0, len(cases), chunk_size):
        chunk = cases[i : i + chunk_size]
        batch_b = [
            {
                "queryId": c["blindId"],
                "article": c["article"],
                "queryDate": c["decisionDate"],
                "dimensions": c["consensusDimensions"],
                "excludeCaseId": c["blindId"],
                "computeCounterfactuals": True,
            }
            for c in chunk
        ]
        chunk_res, pool_counts_b = run_reading_invariance_batch(
            {
                "includeSeeds": True,
                "expandSeeds": True,
                "sharedExtraCases": extra_pool,
                "batch": batch_b,
            }
        )
        res_b.extend(chunk_res)
    sum_b = summarize_mode(cases, res_b, "modeB_status")

    # Exact log10(∏ |R(p)|) computed directly from Lean's poolReadingCountsByArticle!
    def exact_log10(counts: list[int]) -> float:
        return round(sum(math.log10(n) for n in counts if n > 0), 1)

    a10_lfo = sum(1 for ec in extra_pool if ec["article"] == "Art.10")
    a53_lfo = sum(1 for ec in extra_pool if ec["article"] == "Art.5§3-remand")
    mode_a_log10_art10 = exact_log10(pool_counts_a.get("Art.10", []))
    mode_a_log10_art53 = exact_log10(pool_counts_a.get("Art.5§3-remand", []))
    mode_b_log10_art10 = exact_log10(pool_counts_b.get("Art.10", []))
    mode_b_log10_art53 = exact_log10(pool_counts_b.get("Art.5§3-remand", []))

    # Compact per-case showcase highlights (first 10 reading-sensitive + first 10 invariant cases)
    sensitive_examples = []
    for c, ra, rb in zip(cases, res_a, res_b):
        if ra["invariantStatus"] == "reading_sensitive" and len(sensitive_examples) < 10:
            sensitive_examples.append(
                {
                    "blindId": c["blindId"],
                    "hudocItemId": c["hudocItemId"],
                    "article": c["article"],
                    "decisionDate": c["decisionDate"],
                    "groundTruth": c["groundTruth"],
                    "baselineModeA": c["modeA_status"],
                    "readingInvariantModeA": ra["invariantStatus"],
                    "readingSensitiveSeeds": ra["readingSensitiveIds"],
                    "readingInvariantModeB": rb["invariantStatus"],
                    "step1FlipCountModeA": sum(1 for f in ra["counterfactualFlips"] if f["stepDistance"] == 1),
                }
            )

    report = {
        "schemaVersion": "1.0.0",
        "sourceEvaluation": "results/scale_v3_4_eval.json",
        "leanModule": "Echr.Core.ReadingInvariance",
        "evaluatedCases": len(cases),
        "lfoExtraPoolSize": len(extra_pool),
        "productSpaceScaleNote": {
            "modeAArt10SeedCount": len(pool_counts_a.get("Art.10", [])),
            "modeAArt10ProductSpaceLog10Exact": mode_a_log10_art10,
            "modeAArt53RemandSeedCount": len(pool_counts_a.get("Art.5§3-remand", [])),
            "modeAArt53RemandProductSpaceLog10Exact": mode_a_log10_art53,
            "modeBArt10ExtraCases": a10_lfo,
            "modeBArt53RemandExtraCases": a53_lfo,
            "modeBArt10FullPoolEntries": len(pool_counts_b.get("Art.10", [])),
            "modeBArt53RemandFullPoolEntries": len(pool_counts_b.get("Art.5§3-remand", [])),
            "modeBArt10ProductSpaceLog10Exact": mode_b_log10_art10,
            "modeBArt53RemandProductSpaceLog10Exact": mode_b_log10_art53,
        },
        "modeA_seedBase22_readingInvariant": sum_a,
        "modeB_chronologicalLFO_readingInvariant": sum_b,
        "readingSensitiveExamples": sensitive_examples,
    }

    rendered = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
    if args.check:
        if not OUT_PATH.exists():
            print(f"ERROR: Missing {OUT_PATH}", file=sys.stderr)
            return 1
        if OUT_PATH.read_text(encoding="utf-8") != rendered:
            print(f"DRIFT: {OUT_PATH} out of sync (re-run python3 tools/eval_reading_invariance.py)", file=sys.stderr)
            return 1
    else:
        OUT_PATH.write_text(rendered, encoding="utf-8")

    print(
        f"OK: Reading-invariant precedent evaluation verified across {len(cases)} blind HUDOC cases "
        f"(Mode A: {sum_a['invariantConstrainedAligned']}/{sum_a['invariantConstrainedTotal']} "
        f"[{sum_a['invariantConstrainedAlignmentRate']*100:.2f}%] invariant-constrained, "
        f"{sum_a['statusCounts']['reading_sensitive']} reading-sensitive, "
        f"{sum_a['counterfactualFlips']['casesWithStep1Flip']} with 1-step flip; "
        f"Mode B: {sum_b['invariantConstrainedAligned']}/{sum_b['invariantConstrainedTotal']} "
        f"[{sum_b['invariantConstrainedAlignmentRate']*100:.2f}%] invariant-constrained, "
        f"{sum_b['statusCounts']['reading_sensitive']} reading-sensitive, "
        f"0 soundness violations)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

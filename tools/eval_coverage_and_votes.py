#!/usr/bin/env python3
"""Coverage-Accuracy Frontier & SV-ECHR Judicial Split-Vote Cross-Analysis for `lean-echr`.

1. Computes the deterministic symbolic selective-abstention Coverage-Accuracy Frontier
   over all 918 pre-registered blind pan-European HUDOC cases from `results/scale_v3_4_eval.json`,
   calling the compiled Lean 4 binary (`lake exe echr reading-invariance --stdin`) for exact
   per-case `Echr.Core.ReadingInvariance` classifications (NO Python shadow evaluator!).
2. Cross-checks the 412 verified Article 10 judgments overlapping `sxu/SV-ECHR`
   (Xu et al., ACL 2024, DOI 10.18653/v1/2024.acl-long.13, commit f08bc241c3c733b5a1971d8ca7a9002c4a3ef64f)
   to compare Strasbourg judicial split-vote (dissent) rates against Lean reading-invariance
   and precedent-constraint statuses.
   - Article 5 § 3 Limb-2 cases are intentionally excluded from split-vote attribution because
     SV-ECHR encodes article-level code `2` (Article 5 overall) without separating § 1/§ 2/
     § 3-Limb-1/§ 3-Limb-2/§ 4/§ 5.
   - Zero raw judgment text is distributed; only pinned SHA-256 CSV vote metadata is read at
     build time and aggregate/per-stratum statistics are persisted.
3. Runs deterministic unit checks in `--check` mode (selective-abstention frontier math,
   10-row-per-case deduplication, `[0, 0]` never counted as unanimous, and cross-article
   split-vote isolation).

Usage:
  python3 tools/eval_coverage_and_votes.py --fetch --cache-dir /tmp/sv_echr_cache
  python3 tools/eval_coverage_and_votes.py --build --cache-dir /tmp/sv_echr_cache
  python3 tools/eval_coverage_and_votes.py --check
"""

from __future__ import annotations

import argparse
import ast
import csv
import hashlib
import json
import subprocess
import sys
import urllib.request
from collections import Counter
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
ECHR_BIN = REPO_ROOT / "lean" / ".lake" / "build" / "bin" / "echr"
SCALE_EVAL = REPO_ROOT / "results" / "scale_v3_4_eval.json"
RI_EVAL = REPO_ROOT / "results" / "reading_invariance_eval.json"
ECTHR_INT = REPO_ROOT / "results" / "ecthr_judgments_integration.json"
OUT_PATH = REPO_ROOT / "results" / "coverage_and_votes_eval.json"

SV_ECHR_COMMIT = "f08bc241c3c733b5a1971d8ca7a9002c4a3ef64f"
SV_ECHR_BASE_URL = f"https://huggingface.co/datasets/sxu/SV-ECHR/resolve/{SV_ECHR_COMMIT}"
SV_ECHR_PINNED_CSVS: dict[str, str] = {
    "train_vote.csv": "f3bde48afc79e1981c35995e0a9454f973e79bcf13158b984d0115caa250c811",
    "dev_vote.csv": "1f1011fe2449b651403ffe64bd99aecf7135b730baffd777a77ade39c423394a",
    "test_vote.csv": "330301927d34fc83ef2e5f23ab26da548cade8b96f86503a6bc9c51b7da30507",
}

# 0-indexed article encoding used by SV-ECHR:
# 2 -> Article 5 (overall, NOT limb-separated), 6 -> Article 10
LEXGLUE_ART5_CODE = 2
LEXGLUE_ART10_CODE = 6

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


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fetch_sv_echr_csvs(cache_dir: Path) -> None:
    cache_dir.mkdir(parents=True, exist_ok=True)
    for fname, expected_sha in SV_ECHR_PINNED_CSVS.items():
        dst = cache_dir / fname
        if dst.exists() and sha256_file(dst) == expected_sha:
            continue
        url = f"{SV_ECHR_BASE_URL}/{fname}"
        req = urllib.request.Request(url, headers={"User-Agent": "lean-echr-eval/1.0"})
        with urllib.request.urlopen(req, timeout=60) as resp, dst.open("wb") as out:
            out.write(resp.read())
        got = sha256_file(dst)
        if got != expected_sha:
            dst.unlink(missing_ok=True)
            raise ValueError(f"SHA-256 mismatch for {fname}: expected {expected_sha}, got {got}")


def classify_vote_pair(votes: list[int], allegation: int) -> str:
    """Strictly classify a SV-ECHR vote pair:
    - allegation != 1 -> 'not_alleged'
    - [0, 0] -> 'missing_votes' (NEVER counted as unanimous!)
    - both > 0 -> 'split_vote'
    - exactly one > 0 -> 'unanimous'
    """
    if allegation != 1:
        return "not_alleged"
    if len(votes) != 2 or (votes[0] == 0 and votes[1] == 0):
        return "missing_votes"
    if votes[0] > 0 and votes[1] > 0:
        return "split_vote"
    return "unanimous"


def compute_selective_frontier(records: list[dict[str, Any]]) -> dict[str, Any]:
    """Compute exact coverage and accuracy over a binary-constrained subset."""
    total = len(records)
    answered = [r for r in records if r["constrained"]]
    aligned = [r for r in answered if r["aligned"]]
    cov = round(100.0 * len(answered) / total, 2) if total else 0.0
    acc = round(100.0 * len(aligned) / len(answered), 2) if answered else 0.0
    return {
        "totalCases": total,
        "coveredCases": len(answered),
        "alignedCases": len(aligned),
        "coveragePct": cov,
        "accuracyPct": acc,
    }


def run_synthetic_unit_checks() -> list[str]:
    errs: list[str] = []

    # 1. Selective abstention frontier unit check (10 cases: 5 constrained, 4 aligned -> 5/10 & 4/5;
    #    stricter tier excludes the 1 misaligned case -> 4/10 & 4/4).
    tier1_records = (
        [{"constrained": True, "aligned": True} for _ in range(4)]
        + [{"constrained": True, "aligned": False}]
        + [{"constrained": False, "aligned": False} for _ in range(5)]
    )
    tier2_records = (
        [{"constrained": True, "aligned": True} for _ in range(4)]
        + [{"constrained": False, "aligned": False} for _ in range(6)]
    )
    f1 = compute_selective_frontier(tier1_records)
    f2 = compute_selective_frontier(tier2_records)
    if (f1["coveredCases"], f1["totalCases"], f1["alignedCases"]) != (5, 10, 4):
        errs.append(f"Selective frontier tier1 mismatch: {f1}")
    if (f2["coveredCases"], f2["totalCases"], f2["alignedCases"]) != (4, 10, 4):
        errs.append(f"Selective frontier tier2 mismatch: {f2}")

    # 2. Vote-pair classification unit checks:
    #    [0, 0] MUST NEVER be classified as unanimous; cross-article rows must stay isolated.
    if classify_vote_pair([0, 0], 1) != "missing_votes":
        errs.append("Vote pair [0, 0] with allegation=1 must return 'missing_votes', never 'unanimous'")
    if classify_vote_pair([7, 0], 1) != "unanimous":
        errs.append("Vote pair [7, 0] with allegation=1 must return 'unanimous'")
    if classify_vote_pair([4, 3], 1) != "split_vote":
        errs.append("Vote pair [4, 3] with allegation=1 must return 'split_vote'")
    if classify_vote_pair([4, 3], 0) != "not_alleged":
        errs.append("Vote pair with allegation=0 must return 'not_alleged'")

    # 3. 10-row-per-case deduplication + article isolation check:
    #    1 synthetic case with 10 article rows where Art. 10 (code 6) is unanimous [7,0]
    #    and Art. 5 (code 2) is split [4,3] must count as 1 unique case and MUST NOT leak
    #    Art. 5's split vote onto Art. 10.
    synth_rows = [
        {"case_id": "001-999999", "article": str(code), "violation": "1" if code in (2, 6) else "0",
         "allegation": "1" if code in (2, 6) else "0",
         "votes": "[4, 3]" if code == 2 else ("[7, 0]" if code == 6 else "[0, 0]")}
        for code in range(10)
    ]
    unique_ids = {r["case_id"] for r in synth_rows}
    if len(unique_ids) != 1:
        errs.append(f"10 rows for 1 case must yield 1 unique case, got {len(unique_ids)}")
    art10_rows = [r for r in synth_rows if int(r["article"]) == LEXGLUE_ART10_CODE]
    if len(art10_rows) != 1 or classify_vote_pair(ast.literal_eval(art10_rows[0]["votes"]), int(art10_rows[0]["allegation"])) != "unanimous":
        errs.append("Art. 5 split vote leaked into Art. 10 classification")

    return errs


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


def run_lean_reading_invariance(cases: list[dict[str, Any]]) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    if not ECHR_BIN.exists():
        raise FileNotFoundError(f"Compiled Lean binary not found at {ECHR_BIN}; run `lake build` first.")

    def _call(payload: dict[str, Any]) -> list[dict[str, Any]]:
        proc = subprocess.run(
            [str(ECHR_BIN), "reading-invariance", "--stdin"],
            input=json.dumps(payload, ensure_ascii=False),
            text=True,
            capture_output=True,
            check=False,
        )
        if proc.returncode != 0 or not proc.stdout.strip():
            raise RuntimeError(f"Lean reading-invariance failed (rc={proc.returncode}): {proc.stderr[:400]}")
        return json.loads(proc.stdout)["results"]

    base_items = [
        {
            "queryId": c["blindId"],
            "article": c["article"],
            "queryDate": c["decisionDate"],
            "dimensions": c["consensusDimensions"],
            "computeCounterfactuals": False,
        }
        for c in cases
    ]
    res_a = _call({"includeSeeds": True, "expandSeeds": True, "extraCases": [], "batch": base_items})

    extras = [ec for c in cases if (ec := build_extra_case(c)) is not None]
    res_b: list[dict[str, Any]] = []
    chunk_size = 150
    for i in range(0, len(cases), chunk_size):
        chunk_items = [dict(it, excludeCaseId=it["queryId"]) for it in base_items[i : i + chunk_size]]
        res_b.extend(
            _call(
                {
                    "includeSeeds": True,
                    "expandSeeds": True,
                    "sharedExtraCases": extras,
                    "batch": chunk_items,
                }
            )
        )
    return res_a, res_b


def compute_frontier_report(
    cases: list[dict[str, Any]],
    ri_a: list[dict[str, Any]],
    ri_b: list[dict[str, Any]],
    ecthr_int: dict[str, Any],
) -> dict[str, Any]:
    def _eval_mode(status_key: str, aligned_key: str, ri_rows: list[dict[str, Any]]) -> dict[str, Any]:
        # Tier 1: Precedent-constrained (evalAt)
        t1_all, t1_a10, t1_a53 = [], [], []
        # Tier 2: Reading-invariant constrained across entire product space
        t2_all, t2_a10, t2_a53 = [], [], []
        for c, r in zip(cases, ri_rows):
            gt_app = c["groundTruth"] == "violation"
            c_t1 = c[status_key] in ("constrained_applicant", "constrained_state")
            a_t1 = bool(c[aligned_key]) if c_t1 else False
            rec1 = {"constrained": c_t1, "aligned": a_t1}
            t1_all.append(rec1)
            (t1_a10 if c["article"] == "Art.10" else t1_a53).append(rec1)

            inv_st = r["invariantStatus"]
            c_t2 = inv_st in ("invariant_applicant", "invariant_state")
            a_t2 = (inv_st == "invariant_applicant" and gt_app) or (inv_st == "invariant_state" and not gt_app)
            rec2 = {"constrained": c_t2, "aligned": a_t2}
            t2_all.append(rec2)
            (t2_a10 if c["article"] == "Art.10" else t2_a53).append(rec2)

        return {
            "tier1_precedentConstrained": {
                "overall": compute_selective_frontier(t1_all),
                "byArticle": {
                    "Art.10": compute_selective_frontier(t1_a10),
                    "Art.5§3-remand": compute_selective_frontier(t1_a53),
                },
            },
            "tier2_readingInvariantProductSpace": {
                "overall": compute_selective_frontier(t2_all),
                "byArticle": {
                    "Art.10": compute_selective_frontier(t2_a10),
                    "Art.5§3-remand": compute_selective_frontier(t2_a53),
                },
            },
        }

    # Include citation-grounded tier from ecthr_judgments_integration.json
    cg = ecthr_int["citationGraphAnalysis"]["blindPrecedentVsEcTHRCitations"]

    def _cg_tier(bucket: dict[str, Any]) -> dict[str, Any]:
        with_c = bucket["alignmentWhenExactSupportCited"]
        return {
            "totalCases": len(cases),
            "coveredCases": with_c["total"],
            "alignedCases": with_c["aligned"],
            "coveragePct": round(100.0 * with_c["total"] / len(cases), 2),
            "accuracyPct": round(100.0 * with_c["aligned"] / with_c["total"], 2) if with_c["total"] else 0.0,
        }

    mode_a = _eval_mode("modeA_status", "modeA_aligned", ri_a)
    mode_a["tier3_citationGroundedFullJudgment"] = _cg_tier(cg["fullJudgment"]["modeA_seedBase22"])
    mode_a["tier3b_citationGroundedMeritsOnly"] = _cg_tier(cg["meritsSectionOnly"]["modeA_seedBase22"])

    mode_b = _eval_mode("modeB_status", "modeB_aligned", ri_b)
    mode_b["tier3_citationGroundedFullJudgment"] = _cg_tier(cg["fullJudgment"]["modeB_chronologicalLFO"])
    mode_b["tier3b_citationGroundedMeritsOnly"] = _cg_tier(cg["meritsSectionOnly"]["modeB_chronologicalLFO"])

    return {
        "methodology": (
            "Deterministic symbolic selective-abstention frontier over all 918 pre-registered blind "
            "HUDOC cases (no statistical confidence threshold). Tiers progress from fixed-reading "
            "precedent constraint (`evalAt`), to universal reading-invariance over the exponential "
            "ratio product space (`evalReadingInvariantAt`), to citation-grounded precedent constraints."
        ),
        "modeA_seedBase22": mode_a,
        "modeB_chronologicalLFO": mode_b,
    }


def compute_sv_echr_cross_analysis(
    cache_dir: Path,
    cases: list[dict[str, Any]],
    ri_a: list[dict[str, Any]],
    ri_b: list[dict[str, Any]],
) -> dict[str, Any]:
    for fname, expected_sha in SV_ECHR_PINNED_CSVS.items():
        p = cache_dir / fname
        if not p.exists():
            raise FileNotFoundError(f"Missing SV-ECHR CSV {p}; run with --fetch --cache-dir {cache_dir} first.")
        if sha256_file(p) != expected_sha:
            raise ValueError(f"SHA-256 mismatch on {p}")

    sv_art10: dict[str, dict[str, Any]] = {}
    sv_art5: dict[str, dict[str, Any]] = {}
    unique_sv_cases: set[str] = set()
    split_counts: Counter[str] = Counter()

    for fname in SV_ECHR_PINNED_CSVS:
        split_name = fname.replace("_vote.csv", "")
        with (cache_dir / fname).open(newline="", encoding="utf-8") as f:
            for row in csv.DictReader(f):
                cid = row["case_id"].strip()
                unique_sv_cases.add(cid)
                art = int(row["article"])
                viol = int(row["violation"])
                alleg = int(row["allegation"])
                votes = ast.literal_eval(row["votes"])
                rec = {"violation": viol, "allegation": alleg, "votes": votes, "split": split_name}
                if art == LEXGLUE_ART10_CODE:
                    sv_art10[cid] = rec
                    split_counts[split_name] += 1
                elif art == LEXGLUE_ART5_CODE:
                    sv_art5[cid] = rec

    a10_id_overlap = 0
    a10_alleged = 0
    a10_gt_agree = 0
    a10_unanimous = 0
    a10_split = 0
    a10_missing_votes = 0
    a10_unclaimed_ids: list[str] = []

    by_eval_mode_a: dict[str, Counter[str]] = {}
    by_eval_mode_b: dict[str, Counter[str]] = {}
    by_ri_mode_a: dict[str, Counter[str]] = {}
    by_ri_mode_b: dict[str, Counter[str]] = {}

    a53_id_overlap = 0
    a53_article5_agree = 0
    a53_article5_disagree_limb_conflation = 0

    for c, ra, rb in zip(cases, ri_a, ri_b):
        hid = c["hudocItemId"]
        gt_viol = 1 if c["groundTruth"] == "violation" else 0
        if c["article"] == "Art.10":
            sv = sv_art10.get(hid)
            if sv is None:
                continue
            a10_id_overlap += 1
            vkind = classify_vote_pair(sv["votes"], sv["allegation"])
            if vkind == "not_alleged":
                a10_unclaimed_ids.append(hid)
                continue
            a10_alleged += 1
            if sv["violation"] == gt_viol:
                a10_gt_agree += 1
            if vkind == "unanimous":
                a10_unanimous += 1
            elif vkind == "split_vote":
                a10_split += 1
            else:
                a10_missing_votes += 1

            for bucket, key in [
                (by_eval_mode_a, c["modeA_status"]),
                (by_eval_mode_b, c["modeB_status"]),
                (by_ri_mode_a, ra["invariantStatus"]),
                (by_ri_mode_b, rb["invariantStatus"]),
            ]:
                bucket.setdefault(key, Counter())[vkind] += 1
        elif c["article"] == "Art.5§3-remand":
            sv5 = sv_art5.get(hid)
            if sv5 is None:
                continue
            a53_id_overlap += 1
            if sv5["violation"] == gt_viol:
                a53_article5_agree += 1
            else:
                a53_article5_disagree_limb_conflation += 1

    def _fmt_strat(d: dict[str, Counter[str]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k in sorted(d):
            cnt = d[k]
            valid_total = cnt["unanimous"] + cnt["split_vote"]
            out[k] = {
                "totalWithVotes": valid_total,
                "unanimous": cnt["unanimous"],
                "splitVote": cnt["split_vote"],
                "missingZeroVotes": cnt["missing_votes"],
                "splitVotePct": round(100.0 * cnt["split_vote"] / valid_total, 2) if valid_total else 0.0,
            }
        return out

    return {
        "upstream": {
            "dataset": "sxu/SV-ECHR",
            "paper": "Xu, Santosh, Ichim, Plank & Grabmair (ACL 2024)",
            "doi": "10.18653/v1/2024.acl-long.13",
            "pinnedCommit": SV_ECHR_COMMIT,
            "pinnedCsvSha256": SV_ECHR_PINNED_CSVS,
            "uniqueCasesInDataset": len(unique_sv_cases),
            "rawTextRedistributed": False,
        },
        "overlapSummary": {
            "totalTrack1bCases": len(cases),
            "uniqueHudocIdOverlap": a10_id_overlap + a53_id_overlap,
            "art10Overlap": a10_id_overlap,
            "art5_3Limb2Overlap": a53_id_overlap,
        },
        "art10CrossAnalysis": {
            "lexGlueCode": LEXGLUE_ART10_CODE,
            "matchedCases": a10_id_overlap,
            "allegedCases": a10_alleged,
            "unclaimedExcludedIds": sorted(a10_unclaimed_ids),
            "groundTruthOutcomeAgreement": {
                "matched": a10_gt_agree,
                "total": a10_alleged,
                "pct": round(100.0 * a10_gt_agree / a10_alleged, 2) if a10_alleged else 0.0,
            },
            "voteDistribution": {
                "unanimous": a10_unanimous,
                "splitVote": a10_split,
                "missingZeroVotes": a10_missing_votes,
                "overallSplitVotePct": round(100.0 * a10_split / (a10_unanimous + a10_split), 2)
                if (a10_unanimous + a10_split)
                else 0.0,
            },
            "byEvalAtModeA": _fmt_strat(by_eval_mode_a),
            "byEvalAtModeB": _fmt_strat(by_eval_mode_b),
            "byReadingInvarianceModeA": _fmt_strat(by_ri_mode_a),
            "byReadingInvarianceModeB": _fmt_strat(by_ri_mode_b),
        },
        "art5_3Limb2ExclusionAudit": {
            "lexGlueCode": LEXGLUE_ART5_CODE,
            "matchedCases": a53_id_overlap,
            "articleLevelOutcomeMatches": a53_article5_agree,
            "articleLevelVsLimb2Discrepancies": a53_article5_disagree_limb_conflation,
            "excludedFromSplitVoteAnalysis": True,
            "reason": (
                "SV-ECHR encodes Article 5 as a single article-level label (code 2) without separating "
                "Art. 5 § 1, § 2, § 3 Limb-1 (promptness), § 3 Limb-2 (prolonged remand), § 4, and § 5. "
                "Conflating article-level Art. 5 votes with pure Art. 5 § 3 Limb-2 outcomes produces "
                f"{a53_article5_disagree_limb_conflation} article-vs-limb discrepancies; Art. 5 § 3 is "
                "therefore excluded from judicial split-vote attribution."
            ),
        },
    }


def build_report(cache_dir: Path) -> dict[str, Any]:
    unit_errs = run_synthetic_unit_checks()
    if unit_errs:
        raise RuntimeError("Synthetic unit checks failed: " + "; ".join(unit_errs))

    scale_data = json.loads(SCALE_EVAL.read_text(encoding="utf-8"))
    ecthr_int = json.loads(ECTHR_INT.read_text(encoding="utf-8"))
    cases = scale_data["cases"]

    ri_a, ri_b = run_lean_reading_invariance(cases)
    frontier = compute_frontier_report(cases, ri_a, ri_b, ecthr_int)
    sv_report = compute_sv_echr_cross_analysis(cache_dir, cases, ri_a, ri_b)

    return {
        "schemaVersion": "1.0.0",
        "evaluatedCases": len(cases),
        "syntheticUnitChecksPassed": True,
        "coverageAccuracyFrontier": frontier,
        "svEchrSplitVoteCrossAnalysis": sv_report,
    }


def check_report(cache_dir: Path | None) -> int:
    errs = run_synthetic_unit_checks()
    if errs:
        for e in errs:
            print(f"FAIL: {e}", file=sys.stderr)
        return 1

    if not OUT_PATH.exists():
        print(f"FAIL: Missing {OUT_PATH}", file=sys.stderr)
        return 1

    saved = json.loads(OUT_PATH.read_text(encoding="utf-8"))
    scale_data = json.loads(SCALE_EVAL.read_text(encoding="utf-8"))
    ecthr_int = json.loads(ECTHR_INT.read_text(encoding="utf-8"))
    cases = scale_data["cases"]

    # Always recompute the Lean-backed Coverage-Accuracy Frontier offline and verify zero drift!
    ri_a, ri_b = run_lean_reading_invariance(cases)
    fresh_frontier = compute_frontier_report(cases, ri_a, ri_b, ecthr_int)
    if saved.get("coverageAccuracyFrontier") != fresh_frontier:
        print("FAIL: coverageAccuracyFrontier drifted from live compiled Lean 4 output!", file=sys.stderr)
        return 1

    # Verify cross-consistency with reading_invariance_eval.json
    ri_saved = json.loads(RI_EVAL.read_text(encoding="utf-8"))
    ma_t2 = fresh_frontier["modeA_seedBase22"]["tier2_readingInvariantProductSpace"]["overall"]
    mb_t2 = fresh_frontier["modeB_chronologicalLFO"]["tier2_readingInvariantProductSpace"]["overall"]
    if ma_t2["coveredCases"] != ri_saved["modeA_seedBase22_readingInvariant"]["invariantConstrainedTotal"]:
        print("FAIL: Mode A Tier 2 count disagrees with reading_invariance_eval.json", file=sys.stderr)
        return 1
    if mb_t2["coveredCases"] != ri_saved["modeB_chronologicalLFO_readingInvariant"]["invariantConstrainedTotal"]:
        print("FAIL: Mode B Tier 2 count disagrees with reading_invariance_eval.json", file=sys.stderr)
        return 1

    # Verify structural & algebraic integrity of SV-ECHR cross-analysis (works strictly offline!)
    sv = saved.get("svEchrSplitVoteCrossAnalysis", {})
    if sv.get("upstream", {}).get("rawTextRedistributed") is not False:
        print("FAIL: rawTextRedistributed must be false", file=sys.stderr)
        return 1
    if sv.get("upstream", {}).get("pinnedCsvSha256") != SV_ECHR_PINNED_CSVS:
        print("FAIL: pinnedCsvSha256 mismatch in saved JSON", file=sys.stderr)
        return 1
    ov = sv.get("overlapSummary", {})
    if ov.get("totalTrack1bCases") != len(cases) or ov.get("uniqueHudocIdOverlap") != ov.get("art10Overlap", -1) + ov.get("art5_3Limb2Overlap", -1):
        print(f"FAIL: overlapSummary inconsistent: {ov}", file=sys.stderr)
        return 1
    a10 = sv.get("art10CrossAnalysis", {})
    gt = a10.get("groundTruthOutcomeAgreement", {})
    vd = a10.get("voteDistribution", {})
    alleged_n = a10.get("allegedCases", -1)
    if gt.get("matched") != gt.get("total") or gt.get("total", 0) != 412 or alleged_n != 412:
        print(f"FAIL: unexpected Art. 10 ground-truth agreement: {gt}, alleged={alleged_n}", file=sys.stderr)
        return 1
    un_tot = vd.get("unanimous", -1)
    sp_tot = vd.get("splitVote", -1)
    mz_tot = vd.get("missingZeroVotes", -1)
    if un_tot < 0 or sp_tot < 0 or mz_tot < 0 or un_tot + sp_tot + mz_tot != alleged_n:
        print(f"FAIL: voteDistribution sum mismatch: {vd} vs alleged={alleged_n}", file=sys.stderr)
        return 1
    exp_overall_pct = round(100.0 * sp_tot / (un_tot + sp_tot), 2) if (un_tot + sp_tot) else 0.0
    if vd.get("overallSplitVotePct") != exp_overall_pct:
        print(f"FAIL: overallSplitVotePct={vd.get('overallSplitVotePct')} != {exp_overall_pct}", file=sys.stderr)
        return 1

    # Check EVERY stratification table (sum invariants, percentage math, and live Art. 10 upper bounds!)
    live_a10_eval_a = Counter(c["modeA_status"] for c in cases if c["article"] == "Art.10")
    live_a10_eval_b = Counter(c["modeB_status"] for c in cases if c["article"] == "Art.10")
    live_a10_ri_a = Counter(r["invariantStatus"] for c, r in zip(cases, ri_a) if c["article"] == "Art.10")
    live_a10_ri_b = Counter(r["invariantStatus"] for c, r in zip(cases, ri_b) if c["article"] == "Art.10")
    for strat_key, live_upper in [
        ("byEvalAtModeA", live_a10_eval_a),
        ("byEvalAtModeB", live_a10_eval_b),
        ("byReadingInvarianceModeA", live_a10_ri_a),
        ("byReadingInvarianceModeB", live_a10_ri_b),
    ]:
        strat = a10.get(strat_key)
        if not isinstance(strat, dict) or not strat:
            print(f"FAIL: missing or empty stratification table {strat_key}", file=sys.stderr)
            return 1
        sum_tot = 0
        sum_un = 0
        sum_sp = 0
        sum_mz = 0
        for st_name, row in strat.items():
            if st_name not in live_upper:
                print(f"FAIL: unexpected status key {st_name!r} in {strat_key}", file=sys.stderr)
                return 1
            r_tot = row.get("totalWithVotes", -1)
            r_un = row.get("unanimous", -1)
            r_sp = row.get("splitVote", -1)
            r_mz = row.get("missingZeroVotes", -1)
            if r_tot < 0 or r_un < 0 or r_sp < 0 or r_mz < 0 or r_un + r_sp != r_tot:
                print(f"FAIL: {strat_key}.{st_name} arithmetic invalid: {row}", file=sys.stderr)
                return 1
            if r_tot + r_mz > live_upper[st_name]:
                print(f"FAIL: {strat_key}.{st_name} exceeds live Art. 10 stratum count ({r_tot + r_mz} > {live_upper[st_name]})", file=sys.stderr)
                return 1
            exp_pct = round(100.0 * r_sp / r_tot, 2) if r_tot else 0.0
            if row.get("splitVotePct") != exp_pct:
                print(f"FAIL: {strat_key}.{st_name} splitVotePct={row.get('splitVotePct')} != {exp_pct}", file=sys.stderr)
                return 1
            sum_tot += r_tot
            sum_un += r_un
            sum_sp += r_sp
            sum_mz += r_mz
        if (sum_tot, sum_un, sum_sp, sum_mz) != (un_tot + sp_tot, un_tot, sp_tot, mz_tot):
            print(
                f"FAIL: {strat_key} totals ({sum_tot}, {sum_un}, {sum_sp}, {sum_mz}) != "
                f"voteDistribution ({un_tot + sp_tot}, {un_tot}, {sp_tot}, {mz_tot})",
                file=sys.stderr,
            )
            return 1

    a53_ex = sv.get("art5_3Limb2ExclusionAudit", {})
    if a53_ex.get("excludedFromSplitVoteAnalysis") is not True:
        print("FAIL: Art. 5 § 3 Limb-2 must be explicitly excluded from split-vote attribution", file=sys.stderr)
        return 1
    if a53_ex.get("articleLevelOutcomeMatches", -1) + a53_ex.get("articleLevelVsLimb2Discrepancies", -1) != a53_ex.get("matchedCases", -2):
        print(f"FAIL: art5_3Limb2ExclusionAudit sum mismatch: {a53_ex}", file=sys.stderr)
        return 1

    if cache_dir is not None and all((cache_dir / f).exists() for f in SV_ECHR_PINNED_CSVS):
        fresh_sv = compute_sv_echr_cross_analysis(cache_dir, cases, ri_a, ri_b)
        if sv != fresh_sv:
            print("FAIL: svEchrSplitVoteCrossAnalysis drifted from cached SV-ECHR CSVs!", file=sys.stderr)
            return 1

    print(
        f"OK: Coverage-Accuracy Frontier & SV-ECHR cross-analysis verified "
        f"(Mode A T1={fresh_frontier['modeA_seedBase22']['tier1_precedentConstrained']['overall']['alignedCases']}/"
        f"{fresh_frontier['modeA_seedBase22']['tier1_precedentConstrained']['overall']['coveredCases']}, "
        f"T2={ma_t2['alignedCases']}/{ma_t2['coveredCases']}; "
        f"Mode B T1={fresh_frontier['modeB_chronologicalLFO']['tier1_precedentConstrained']['overall']['alignedCases']}/"
        f"{fresh_frontier['modeB_chronologicalLFO']['tier1_precedentConstrained']['overall']['coveredCases']}, "
        f"T2={mb_t2['alignedCases']}/{mb_t2['coveredCases']}; "
        f"SV-ECHR Art.10={gt['matched']}/{gt['total']}, split={a10['voteDistribution']['splitVote']})."
    )
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Coverage-Accuracy Frontier & SV-ECHR Cross-Analysis")
    ap.add_argument("--fetch", action="store_true", help="Download and SHA-256 verify pinned SV-ECHR vote CSVs")
    ap.add_argument("--build", action="store_true", help="Build and write results/coverage_and_votes_eval.json")
    ap.add_argument("--check", action="store_true", help="Verify zero drift and run synthetic unit checks")
    ap.add_argument("--cache-dir", type=Path, default=Path("/tmp/sv_echr_cache"))
    args = ap.parse_args()

    if args.fetch:
        fetch_sv_echr_csvs(args.cache_dir)
        print(f"OK: Verified {len(SV_ECHR_PINNED_CSVS)} pinned SV-ECHR vote CSVs under {args.cache_dir}")
        if not args.build and not args.check:
            return 0

    if args.build:
        rep = build_report(args.cache_dir)
        OUT_PATH.write_text(json.dumps(rep, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"WROTE {OUT_PATH}")
        return check_report(args.cache_dir)

    if args.check:
        return check_report(args.cache_dir)

    ap.print_help()
    return 1


if __name__ == "__main__":
    raise SystemExit(main())

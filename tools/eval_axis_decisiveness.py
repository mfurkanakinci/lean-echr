#!/usr/bin/env python3
"""Exact per-axis single-flip decisiveness audit over the 20x16 Strasbourg Atlas.

Reads compiled Lean 4 reading outcomes from `results/atlas_16.json` (or `out/atlas_16.json`
when invoked from a web mirror) and computes, for every landmark case and each of its
four binary doctrinal axes:
  - `decisiveCount`: number of coordinates in `{0,1}^4` (0..16) where flipping ONLY
    that axis strictly changes the compiled `VerdictStatus`.
  - `decisivePairCount`: number of unordered involution pairs `{r, flip(r)}` (0..8)
    where flipping that axis changes status (enforcing Lean 4's
    `Echr.Core.AxisDecisiveness.axisDecisiveCount_eq_two_mul_pairCount`:
    `decisiveCount == 2 * decisivePairCount`).
  - `flipsFromBitZero` and `flipsFromPresets`: single-axis sensitivity from `0000`
    and from each documented case preset.
  - `statusTransitions`: sorted list of distinct unordered status transitions
    (e.g. `sat <-> viol`) triggered by flipping that axis alone.

Usage:
  python3 tools/eval_axis_decisiveness.py          # write results/axis_decisiveness.json
  python3 tools/eval_axis_decisiveness.py --check  # zero-drift CI verification
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
if (SCRIPT_DIR / "out" / "atlas_16.json").exists():
    REPO_ROOT = SCRIPT_DIR
    OUT_DIR = SCRIPT_DIR / "out"
else:
    REPO_ROOT = SCRIPT_DIR.parent
    OUT_DIR = REPO_ROOT / "results"

ATLAS_PATH = OUT_DIR / "atlas_16.json"
OUTPUT_PATH = OUT_DIR / "axis_decisiveness.json"

EXPECTED_BITS = [
    (b0, b1, b2, b3)
    for b0 in (0, 1)
    for b1 in (0, 1)
    for b2 in (0, 1)
    for b3 in (0, 1)
]


def flip_bits(bits: tuple[int, int, int, int], axis_idx: int) -> tuple[int, int, int, int]:
    lst = list(bits)
    lst[axis_idx] = 1 - lst[axis_idx]
    return (lst[0], lst[1], lst[2], lst[3])


def compute_report(atlas: dict[str, Any], atlas_sha256: str) -> dict[str, Any]:
    cases = atlas.get("cases")
    if not isinstance(cases, list) or not cases:
        raise ValueError("atlas_16.json missing non-empty 'cases' list")

    case_reports: list[dict[str, Any]] = []
    active_axis_entries: list[dict[str, Any]] = []
    total_axis_slots = 0
    active_axis_slots = 0
    inert_axis_slots = 0
    invariant_cases = 0
    sensitive_cases = 0
    single_axis_sensitive_cases = 0
    multi_axis_sensitive_cases = 0

    for case in cases:
        case_id = case["id"]
        axes = case["axes"]
        points = case["points"]
        if len(axes) != 4:
            raise ValueError(f"{case_id}: expected 4 axes, got {len(axes)}")
        if len(points) != 16:
            raise ValueError(f"{case_id}: expected 16 reading points, got {len(points)}")

        status_by_bits: dict[tuple[int, int, int, int], str] = {}
        index_to_bits: dict[int, tuple[int, int, int, int]] = {}
        for pt in points:
            b = tuple(int(x) for x in pt["bits"])
            if len(b) != 4 or any(x not in (0, 1) for x in b):
                raise ValueError(f"{case_id}: invalid bits {pt['bits']}")
            if b in status_by_bits:
                raise ValueError(f"{case_id}: duplicate bit coordinate {b}")
            status_by_bits[b] = str(pt["status"])
            index_to_bits[int(pt["index"])] = b

        if set(status_by_bits.keys()) != set(EXPECTED_BITS):
            raise ValueError(f"{case_id}: reading points do not cover all 16 coordinates of {{0,1}}^4")

        distinct_statuses = sorted(set(status_by_bits.values()))
        is_invariant = len(distinct_statuses) == 1
        if bool(case.get("invariant")) != is_invariant:
            raise ValueError(
                f"{case_id}: invariant flag {case.get('invariant')} disagrees with statuses {distinct_statuses}"
            )

        if is_invariant:
            invariant_cases += 1
        else:
            sensitive_cases += 1

        presets = case.get("presets", [])
        axis_reports: list[dict[str, Any]] = []
        case_active_axes = 0

        for ax_idx, ax in enumerate(axes):
            total_axis_slots += 1
            decisive_coords = 0
            decisive_pairs = 0
            transitions: set[tuple[str, str]] = set()

            for bits in EXPECTED_BITS:
                flipped = flip_bits(bits, ax_idx)
                s_cur = status_by_bits[bits]
                s_flip = status_by_bits[flipped]
                if s_cur != s_flip:
                    decisive_coords += 1
                    pair_key = tuple(sorted((s_cur, s_flip)))
                    transitions.add(pair_key)
                    if bits[ax_idx] == 0:
                        decisive_pairs += 1

            # Mirror Lean 4 theorem `axisDecisiveCount_eq_two_mul_pairCount`
            if decisive_coords != 2 * decisive_pairs or decisive_coords % 2 != 0:
                raise AssertionError(
                    f"{case_id}/{ax['id']}: parity violation ({decisive_coords} vs 2*{decisive_pairs})"
                )

            origin_flips = status_by_bits[(0, 0, 0, 0)] != status_by_bits[flip_bits((0, 0, 0, 0), ax_idx)]
            preset_flips = []
            for pr in presets:
                pr_bits = index_to_bits[int(pr["index"])]
                preset_flips.append({
                    "presetIndex": int(pr["index"]),
                    "labelEn": pr["labelEn"],
                    "flips": status_by_bits[pr_bits] != status_by_bits[flip_bits(pr_bits, ax_idx)],
                })

            is_active = decisive_coords > 0
            if is_active:
                active_axis_slots += 1
                case_active_axes += 1
            else:
                inert_axis_slots += 1

            ax_entry = {
                "axisIndex": ax_idx,
                "axisId": ax["id"],
                "labelTr": ax["labelTr"],
                "labelEn": ax["labelEn"],
                "decisiveCount": decisive_coords,
                "decisivePairCount": decisive_pairs,
                "totalReadings": 16,
                "decisiveShare": round(decisive_coords / 16.0, 4),
                "flipsFromBitZero": origin_flips,
                "presetFlips": preset_flips,
                "statusTransitions": [f"{a} <-> {b}" for a, b in sorted(transitions)],
            }
            axis_reports.append(ax_entry)

            if is_active:
                active_axis_entries.append({
                    "caseId": case_id,
                    "moduleCode": case["moduleCode"],
                    "provision": case["provision"],
                    "axisIndex": ax_idx,
                    "axisId": ax["id"],
                    "labelEn": ax["labelEn"],
                    "decisiveCount": decisive_coords,
                    "decisivePairCount": decisive_pairs,
                    "statusTransitions": ax_entry["statusTransitions"],
                })

        if not is_invariant:
            if case_active_axes == 0:
                raise AssertionError(f"{case_id}: reading-sensitive case must have >= 1 active axis")
            if case_active_axes == 1:
                single_axis_sensitive_cases += 1
            else:
                multi_axis_sensitive_cases += 1
        elif case_active_axes != 0:
            raise AssertionError(f"{case_id}: invariant case cannot have active axes")

        case_reports.append({
            "caseId": case_id,
            "moduleCode": case["moduleCode"],
            "leanModule": case["leanModule"],
            "provision": case["provision"],
            "titleEn": case["titleEn"],
            "invariant": is_invariant,
            "distinctStatuses": distinct_statuses,
            "activeAxisCount": case_active_axes,
            "axes": axis_reports,
        })

    active_axis_entries.sort(
        key=lambda e: (-e["decisiveCount"], e["caseId"], e["axisIndex"])
    )

    return {
        "schemaVersion": "1.0.0",
        "sourceAtlas": "results/atlas_16.json",
        "sourceAtlasSha256": atlas_sha256,
        "formalKernelTheorem": "Echr.Core.AxisDecisiveness.axisDecisiveCount_eq_two_mul_pairCount",
        "summary": {
            "totalCases": len(case_reports),
            "readingsPerCase": 16,
            "totalEvaluatedPoints": len(case_reports) * 16,
            "invariantCases": invariant_cases,
            "readingSensitiveCases": sensitive_cases,
            "singleAxisSensitiveCases": single_axis_sensitive_cases,
            "multiAxisSensitiveCases": multi_axis_sensitive_cases,
            "totalAxisSlots": total_axis_slots,
            "activeAxisSlots": active_axis_slots,
            "inertAxisSlots": inert_axis_slots,
            "allParityInvariantsHold": True,
        },
        "rankedDecisiveAxes": active_axis_entries,
        "cases": case_reports,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Compute/verify per-axis decisiveness over atlas_16.json")
    parser.add_argument("--check", action="store_true", help="Verify committed axis_decisiveness.json has zero drift")
    args = parser.parse_args()

    if not ATLAS_PATH.exists():
        print(f"ERROR: missing atlas file: {ATLAS_PATH}", file=sys.stderr)
        return 1

    atlas_bytes = ATLAS_PATH.read_bytes()
    atlas_sha256 = hashlib.sha256(atlas_bytes).hexdigest()
    atlas = json.loads(atlas_bytes.decode("utf-8"))
    report = compute_report(atlas, atlas_sha256)
    rendered = json.dumps(report, indent=2, ensure_ascii=False) + "\n"

    if args.check:
        if not OUTPUT_PATH.exists():
            print(f"ERROR: missing committed output {OUTPUT_PATH}", file=sys.stderr)
            return 1
        existing = OUTPUT_PATH.read_text(encoding="utf-8")
        if existing != rendered:
            print(
                f"ERROR: drift detected between regenerated report and {OUTPUT_PATH}. "
                "Re-run python3 tools/eval_axis_decisiveness.py",
                file=sys.stderr,
            )
            return 1
        s = report["summary"]
        print(
            f"✓ axis_decisiveness.json verified (zero drift): {s['totalCases']} cases, "
            f"{s['activeAxisSlots']}/{s['totalAxisSlots']} active axes "
            f"({s['readingSensitiveCases']} sensitive, {s['invariantCases']} invariant, "
            f"{s['singleAxisSensitiveCases']} single-axis, {s['multiAxisSensitiveCases']} multi-axis)."
        )
        return 0

    OUTPUT_PATH.write_text(rendered, encoding="utf-8")
    s = report["summary"]
    print(
        f"Wrote {OUTPUT_PATH}: {s['totalCases']} cases, "
        f"{s['activeAxisSlots']}/{s['totalAxisSlots']} active axes "
        f"({s['readingSensitiveCases']} sensitive, {s['invariantCases']} invariant, "
        f"{s['singleAxisSensitiveCases']} single-axis, {s['multiAxisSensitiveCases']} multi-axis)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

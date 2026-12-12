#!/usr/bin/env python3
"""Run Lean 4 negative-control proofs and verify the kernel rejects every false ECHR claim.

Each file under `lean/NegativeControls/NC*.lean` asserts a deliberately FALSE legal claim
against the compiled `Echr` library. Every negative control MUST:
  1. Exit with a non-zero status code when checked by `lake env lean`.
  2. Fail strictly due to Lean 4 kernel/proof rejection (`tactic 'decide' proved that`,
     `evaluated to false`, `unsolved goals`, `omega could not prove`, `type mismatch`),
     NEVER due to missing imports, syntax errors, unknown identifiers, or `failed to synthesize`.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from datetime import date
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
if (SCRIPT_DIR / "lean").exists():
    REPO_ROOT = SCRIPT_DIR
    OUT_DIR = REPO_ROOT / "out"
else:
    REPO_ROOT = SCRIPT_DIR.parent
    OUT_DIR = REPO_ROOT / "results"
LEAN_DIR = REPO_ROOT / "lean"
NC_DIR = LEAN_DIR / "NegativeControls"

FORBIDDEN_ERROR_PATTERNS = [
    re.compile(r"unknown identifier", re.I),
    re.compile(r"unknown module", re.I),
    re.compile(r"unknown constant", re.I),
    re.compile(r"unknown namespace", re.I),
    re.compile(r"invalid field", re.I),
    re.compile(r"expected token", re.I),
    re.compile(r"unexpected token", re.I),
    re.compile(r"bad import", re.I),
    re.compile(r"file not found", re.I),
    re.compile(r"no such file", re.I),
    re.compile(r"failed to synthesize", re.I),
    re.compile(r"marked as private", re.I),
]

KERNEL_REJECTION_PATTERNS = [
    re.compile(r"tactic ['`]decide['`] proved that", re.I),
    re.compile(r"evaluated to [`']?false[`']?", re.I),
    re.compile(r"unsolved goals", re.I),
    re.compile(r"omega could not prove", re.I),
    re.compile(r"type mismatch", re.I),
]


def discover_elan_env() -> dict[str, str]:
    env = os.environ.copy()
    for c in (env.get("ELAN_HOME"), os.path.expanduser("~/.elan")):
        if c and Path(c, "bin", "lake").exists():
            env["ELAN_HOME"] = c
            env["PATH"] = f"{c}/bin:{env.get('PATH', '')}"
            break
    return env


def extract_metadata(src: str) -> tuple[str, str]:
    m_head = re.search(
        r"NEGATIVE CONTROL\s+\d+\s*\(([^)]+)\):\s*(.*?)\n\s*The Lean 4 kernel",
        src,
        flags=re.S,
    )
    provision = m_head.group(1).strip() if m_head else "Unknown"
    claim = re.sub(r"\s+", " ", m_head.group(2)).strip() if m_head else ""
    return provision, claim


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Verify against committed out/negative_controls.json.")
    args = parser.parse_args()

    files = sorted(NC_DIR.glob("NC*.lean"))
    if not files:
        print(f"ERROR: No negative-control files found in {NC_DIR}", file=sys.stderr)
        return 1

    env = discover_elan_env()
    results: list[dict[str, Any]] = []
    failures: list[str] = []

    for fpath in files:
        src = fpath.read_text(encoding="utf-8")
        provision, claim = extract_metadata(src)
        nc_id = fpath.stem.split("_")[0]
        rel_path = f"lean/NegativeControls/{fpath.name}"
        proc = subprocess.run(
            ["lake", "env", "lean", f"NegativeControls/{fpath.name}"],
            cwd=str(LEAN_DIR),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        combined = (proc.stdout + "\n" + proc.stderr).strip()
        first_err = next((ln.strip() for ln in combined.splitlines() if "error:" in ln), combined[:200])

        hit_forbidden = [p.pattern for p in FORBIDDEN_ERROR_PATTERNS if p.search(combined)]
        hit_kernel = any(p.search(combined) for p in KERNEL_REJECTION_PATTERNS)

        passed = (proc.returncode != 0) and (not hit_forbidden) and hit_kernel
        if not passed:
            failures.append(
                f"{nc_id} ({fpath.name}): rc={proc.returncode}, forbidden={hit_forbidden}, "
                f"kernel={hit_kernel}, err={first_err}"
            )

        results.append(
            {
                "id": nc_id,
                "file": rel_path,
                "provision": provision,
                "falseClaim": claim,
                "kernelRejected": passed,
                "exitCode": proc.returncode,
                "kernelDiagnostic": first_err,
            }
        )

    payload: dict[str, Any] = {
        "verifiedDate": date.today().isoformat(),
        "totalControls": len(results),
        "rejectedByKernel": sum(1 for r in results if r["kernelRejected"]),
        "allRejectedCleanly": not failures,
        "controls": results,
    }

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    out_file = OUT_DIR / "negative_controls.json"

    if args.check:
        if not out_file.exists():
            print(f"ERROR: {out_file} missing in --check mode.", file=sys.stderr)
            return 1
        committed = json.loads(out_file.read_text(encoding="utf-8"))
        c1 = [r["id"] for r in committed.get("controls", [])]
        c2 = [r["id"] for r in results]
        if c1 != c2 or failures:
            print("ERROR: Negative control drift or failure detected.", file=sys.stderr)
            for f in failures:
                print("  -", f, file=sys.stderr)
            return 1
        print(f"OK: {len(results)}/{len(results)} ECHR negative controls cleanly rejected by Lean 4 kernel.")
        return 0

    out_file.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Negative controls: {payload['rejectedByKernel']}/{payload['totalControls']} cleanly rejected.")
    if failures:
        for f in failures:
            print("FAIL:", f, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

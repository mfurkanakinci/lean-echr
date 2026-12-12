#!/usr/bin/env python3
"""Full `#print axioms`, zero `sorry`/`admit`/`native_decide`/custom-axiom audit
for all public `Echr.*` Lean 4 theorems.

Supports `--check` mode for CI drift verification against committed `out/axiom_audit.json`
(comparing all fields except `auditedDate`).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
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

ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN_TOKENS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("custom_axiom", re.compile(r"^\s*(?:private\s+)?axiom\b", re.M)),
    ("unsafe", re.compile(r"\bunsafe\b")),
]


def discover_elan_env() -> dict[str, str]:
    env = os.environ.copy()
    candidates = [
        env.get("ELAN_HOME"),
        os.path.expanduser("~/.elan"),
    ]
    for c in candidates:
        if c and Path(c, "bin", "lake").exists():
            env["ELAN_HOME"] = c
            env["PATH"] = f"{c}/bin:{env.get('PATH', '')}"
            break
    return env


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    block = 0
    in_str = False
    while i < n:
        if block > 0:
            if src[i : i + 2] == "/-":
                block += 1
                i += 2
            elif src[i : i + 2] == "-/":
                block -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            out.append(src[i])
            if src[i] == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue
        if src[i : i + 2] == "/-":
            block = 1
            i += 2
            continue
        if src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i] == '"':
            in_str = True
        out.append(src[i])
        i += 1
    return "".join(out)


def classify_layer(module_name: str) -> str:
    if module_name.startswith("Echr.Reasoning."):
        return "reasoning"
    if module_name == "Echr.Core.Corpus":
        return "corpus_and_structure"
    return "core_kernel"


def extract_module_theorems(lean_file: Path) -> tuple[str, list[dict[str, Any]], list[dict[str, Any]]]:
    rel = lean_file.relative_to(LEAN_DIR)
    mod_name = ".".join(rel.with_suffix("").parts)
    raw = lean_file.read_text(encoding="utf-8")
    code = strip_lean_comments(raw)

    forbidden_hits: list[dict[str, Any]] = []
    for kind, pat in FORBIDDEN_TOKENS:
        for m in pat.finditer(code):
            line_no = code[: m.start()].count("\n") + 1
            forbidden_hits.append({"module": mod_name, "kind": kind, "line": line_no})

    ns_stack: list[str] = []
    theorems: list[dict[str, Any]] = []
    lines = code.splitlines()
    for idx, line in enumerate(lines, start=1):
        m_ns = re.match(r"^\s*namespace\s+([\w.]+)", line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^\s*end\s+([\w.]+)", line)
        if m_end:
            target = m_end.group(1)
            if ns_stack and ns_stack[-1] == target:
                ns_stack.pop()
            continue
        m_thm = re.match(
            r"^\s*(?:@\[[^\]]*\]\s*)*(?:(private|protected)\s+)?theorem\s+([\w.']+)(.*)",
            line,
        )
        if m_thm:
            vis = m_thm.group(1) or "public"
            if vis == "private":
                continue
            name = m_thm.group(2)
            full_name = ".".join(ns_stack + [name]) if ns_stack else name
            sig_snippet = " ".join(lines[idx - 1 : min(len(lines), idx + 6)])
            is_universal = bool(re.search(r"\([^)]+:\s*[A-Z]", sig_snippet) or "∀" in sig_snippet)
            theorems.append(
                {
                    "module": mod_name,
                    "name": name,
                    "fullName": full_name,
                    "line": idx,
                    "layer": classify_layer(mod_name),
                    "universal": is_universal,
                }
            )
    return mod_name, theorems, forbidden_hits


def run_print_axioms(modules: list[str], theorems: list[dict[str, Any]]) -> dict[str, list[str]]:
    env = discover_elan_env()
    lines = [f"import {m}" for m in sorted(set(modules))]
    lines.append("")
    for t in theorems:
        lines.append(f"#print axioms {t['fullName']}")
    script = "\n".join(lines) + "\n"

    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", prefix="echr_axioms_", dir="/tmp", delete=False, encoding="utf-8"
    ) as tf:
        tf.write(script)
        tmp_path = Path(tf.name)

    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(tmp_path)],
            cwd=str(LEAN_DIR),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"`lake env lean` failed while auditing axioms (exit {proc.returncode}):\n"
                f"{proc.stdout}\n{proc.stderr}"
            )
        output = proc.stdout + "\n" + proc.stderr
    finally:
        tmp_path.unlink(missing_ok=True)

    axiom_map: dict[str, list[str]] = {}
    for m_none in re.finditer(r"'([^']+)' does not depend on any axioms", output):
        axiom_map[m_none.group(1)] = []
    for m_some in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output, flags=re.S):
        ax_list = [a.strip() for a in m_some.group(2).split(",") if a.strip()]
        axiom_map[m_some.group(1)] = ax_list
    return axiom_map


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Verify against committed out/axiom_audit.json.")
    args = parser.parse_args()

    lean_files = sorted((LEAN_DIR / "Echr").rglob("*.lean"))
    if not lean_files:
        print("ERROR: No Lean files found under lean/Echr/", file=sys.stderr)
        return 1

    modules: list[str] = []
    all_theorems: list[dict[str, Any]] = []
    forbidden_hits: list[dict[str, Any]] = []
    module_counts: dict[str, int] = {}

    for lf in lean_files:
        mod_name, thms, hits = extract_module_theorems(lf)
        modules.append(mod_name)
        all_theorems.extend(thms)
        forbidden_hits.extend(hits)
        module_counts[mod_name] = len(thms)

    axiom_map = run_print_axioms(modules, all_theorems)

    disallowed: list[dict[str, Any]] = []
    missing_output: list[str] = []
    axiom_histogram: dict[str, int] = {}
    layer_counts: dict[str, int] = {"core_kernel": 0, "corpus_and_structure": 0, "reasoning": 0}
    universal_count = 0
    zero_axiom_count = 0

    for t in all_theorems:
        fn = t["fullName"]
        if fn not in axiom_map:
            missing_output.append(fn)
            continue
        axs = axiom_map[fn]
        t["axioms"] = axs
        layer_counts[t["layer"]] = layer_counts.get(t["layer"], 0) + 1
        if t["universal"]:
            universal_count += 1
        if not axs:
            zero_axiom_count += 1
        for ax in axs:
            axiom_histogram[ax] = axiom_histogram.get(ax, 0) + 1
            if ax not in ALLOWED_AXIOMS:
                disallowed.append({"theorem": fn, "axiom": ax})

    report: dict[str, Any] = {
        "auditedDate": date.today().isoformat(),
        "leanToolchain": (LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "totalModules": len(modules),
        "totalPublicTheorems": len(all_theorems),
        "universalTheorems": universal_count,
        "concreteCaseTheorems": len(all_theorems) - universal_count,
        "zeroAxiomTheorems": zero_axiom_count,
        "layerCounts": layer_counts,
        "axiomHistogram": dict(sorted(axiom_histogram.items())),
        "allowedAxioms": sorted(ALLOWED_AXIOMS),
        "forbiddenTokenHits": forbidden_hits,
        "disallowedAxioms": disallowed,
        "missingAxiomOutputs": missing_output,
        "allClean": (not forbidden_hits) and (not disallowed) and (not missing_output),
        "modules": [
            {
                "module": m,
                "layer": classify_layer(m),
                "theoremCount": module_counts[m],
                "zeroSorry": not any(h["module"] == m for h in forbidden_hits),
                "cleanAxioms": not any(
                    d["theorem"].startswith(m + ".") for d in disallowed
                ),
            }
            for m in sorted(modules)
        ],
    }

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    out_file = OUT_DIR / "axiom_audit.json"

    if args.check:
        if not out_file.exists():
            print(f"ERROR: {out_file} missing in --check mode.", file=sys.stderr)
            return 1
        committed = json.loads(out_file.read_text(encoding="utf-8"))
        c1 = {k: v for k, v in committed.items() if k != "auditedDate"}
        c2 = {k: v for k, v in report.items() if k != "auditedDate"}
        if c1 != c2:
            print("ERROR: axiom_audit.json drifted from current Lean build.", file=sys.stderr)
            return 1
        if not report["allClean"]:
            print("ERROR: Axiom audit reported non-clean theorems.", file=sys.stderr)
            return 1
        print(f"OK: {report['totalPublicTheorems']} public ECHR theorems axiom-clean (0 drift).")
        return 0

    out_file.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(
        f"Audited {report['totalPublicTheorems']} public theorems across {report['totalModules']} modules "
        f"(universal={universal_count}, zeroAxiom={zero_axiom_count}, clean={report['allClean']})."
    )
    if not report["allClean"]:
        print("FAILURES:", json.dumps({
            "forbidden": forbidden_hits,
            "disallowed": disallowed,
            "missing": missing_output,
        }, indent=2), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

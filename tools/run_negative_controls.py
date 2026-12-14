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

DIAG_HEADER_RE = re.compile(r"^([^:\n]+):(\d+):(\d+):\s*(error|warning|info):\s*(.*)$")


def strip_lean_comments_and_strings_preserve_lines(src: str) -> str:
    """Replace comments, string literals (including escaped newlines), and Lean raw strings `r#*"..."#*`
    with spaces while preserving every newline character 1:1."""
    out: list[str] = []
    i = 0
    n = len(src)
    block = 0
    while i < n:
        if block > 0:
            if src[i : i + 2] == "/-":
                block += 1
                out.append("  ")
                i += 2
            elif src[i : i + 2] == "-/":
                block -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if src[i] == "\n" else " ")
                i += 1
            continue
        if src[i : i + 2] == "/-":
            block = 1
            out.append("  ")
            i += 2
            continue
        if src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if src[i] == "r" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            if j > i + 1 and j < n and src[j] == '"':
                hashes = j - (i + 1)
                closing = '"' + ("#" * hashes)
                out.append(" " * (j - i + 1))
                i = j + 1
                while i < n:
                    if src.startswith(closing, i):
                        out.append(" " * len(closing))
                        i += len(closing)
                        break
                    out.append("\n" if src[i] == "\n" else " ")
                    i += 1
                continue
        if src[i] == '"':
            out.append('"')
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    out.append(" ")
                    out.append("\n" if src[i + 1] == "\n" else " ")
                    i += 2
                elif src[i] == '"':
                    out.append('"')
                    i += 1
                    break
                else:
                    out.append("\n" if src[i] == "\n" else " ")
                    i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


TOP_LEVEL_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*"
    r"(theorem|example|def|abbrev|lemma|instance|structure|inductive|class|axiom|opaque|macro|syntax|notation|elab|set_option|attribute|namespace|section|end|variable|universe|#\w+)\b"
)


def find_target_claim_spans(src: str) -> list[tuple[int, int]]:
    """Fallback pure-Python scanner returning 1-based inclusive `(start_line, end_line)` spans for `theorem`/`example`."""
    cleaned = strip_lean_comments_and_strings_preserve_lines(src)
    lines = cleaned.splitlines()
    decls: list[tuple[int, str]] = []
    for idx, ln in enumerate(lines, start=1):
        m = TOP_LEVEL_DECL_RE.match(ln)
        if m:
            decls.append((idx, m.group(1)))
    spans: list[tuple[int, int]] = []
    for i, (start_ln, kind) in enumerate(decls):
        if kind in ("theorem", "example"):
            end_ln = (decls[i + 1][0] - 1) if (i + 1 < len(decls)) else len(lines)
            spans.append((start_ln, end_ln))
    return spans


def extract_target_spans_via_lean(
    files: list[Path], env: dict[str, str], lean_dir: Path | None = None
) -> dict[str, list[tuple[int, int, int, int]]]:
    """Query Lean 4's official `Lean.Parser.parseCommand` in one batch for exact
    `(startLine, startCol, endLine, endCol)` source spans of every `theorem`/`example` command."""
    cwd = lean_dir or LEAN_DIR
    lines = [
        "import Lean",
        "open Lean",
        "partial def ncIsTargetDecl (s : Syntax) : Bool :=",
        "  let k := s.getKind",
        "  if k == ``Parser.Command.theorem || k == ``Parser.Command.example then true",
        "  else if k == ``Parser.Command.declaration || k == ``Parser.Command.in then",
        "    s.getArgs.any ncIsTargetDecl",
        "  else false",
        "def ncExtractSpans (env : Environment) (path : System.FilePath) : IO (List (Nat × Nat × Nat × Nat)) := do",
        "  let src ← IO.FS.readFile path",
        "  let inputCtx := Parser.mkInputContext src path.toString",
        "  let (_hdr, parserState, _msgs) ← Parser.parseHeader inputCtx",
        "  let fmap := inputCtx.fileMap",
        "  let mut st := parserState",
        "  let mut spans : List (Nat × Nat × Nat × Nat) := []",
        "  let pmctx : Parser.ParserModuleContext := { env := env, options := Options.empty }",
        "  while true do",
        "    let (cmd, st', _cmsgs) := Parser.parseCommand inputCtx pmctx st MessageLog.empty",
        "    if Parser.isTerminalCommand cmd then break",
        "    if st'.pos == st.pos then break",
        "    st := st'",
        "    if ncIsTargetDecl cmd then",
        "      match cmd.getPos?, cmd.getTailPos? with",
        "      | some p1, some p2 =>",
        "        let pos1 := fmap.toPosition p1",
        "        let pos2 := fmap.toPosition p2",
        "        spans := spans ++ [(pos1.line, pos1.column, pos2.line, pos2.column)]",
        "      | _, _ => pure ()",
        "  return spans",
        "#eval show MetaM Unit from do",
        "  let env ← getEnv",
        "  let files : List (String × String) := [",
    ]
    for fp in files:
        escaped = fp.resolve().as_posix().replace("\\", "\\\\").replace('"', '\\"')
        lines.append(f'    ("{fp.name}", "{escaped}"),')
    lines.extend([
        "  ]",
        "  for (name, p) in files do",
        "    let sp ← ncExtractSpans env (System.FilePath.mk p)",
        '    let encoded := String.intercalate "," (sp.map fun (l1, c1, l2, c2) => s!"{l1}:{c1}:{l2}:{c2}")',
        '    IO.println s!"NC_SPANS|{name}|{encoded}"',
    ])
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=str(cwd),
        env=env,
        input="\n".join(lines) + "\n",
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Lean Parser span extraction failed (rc={proc.returncode}): {proc.stdout}\n{proc.stderr}")
    out: dict[str, list[tuple[int, int, int, int]]] = {}
    for ln in proc.stdout.splitlines():
        if ln.startswith("NC_SPANS|"):
            _, fname, enc = ln.split("|", 2)
            sp_list: list[tuple[int, int, int, int]] = []
            if enc.strip():
                for tok in enc.strip().split(","):
                    l1_s, c1_s, l2_s, c2_s = tok.split(":", 3)
                    sp_list.append((int(l1_s), int(c1_s), int(l2_s), int(c2_s)))
            out[fname] = sp_list
    return out


def find_target_claim_start_line(src: str) -> int | None:
    spans = find_target_claim_spans(src)
    return spans[0][0] if spans else None


def normalize_diag_path(diag_file: str, lean_dir: Path | None = None) -> str:
    norm = diag_file.replace("\\", "/").strip()
    if norm.startswith("./"):
        norm = norm[2:]
    if lean_dir is not None:
        prefix = lean_dir.resolve().as_posix().rstrip("/") + "/"
        if norm.startswith(prefix):
            norm = norm[len(prefix) :]
    return norm


def classify_nc_output(
    src: str,
    filename: str,
    returncode: int,
    combined: str,
    lean_dir: Path | None = None,
    target_spans: list[tuple[int, int, int, int]] | list[tuple[int, int]] | None = None,
) -> tuple[bool, list[str], bool, str]:
    """Verify failure is a Lean kernel proof rejection strictly inside a target `theorem`/`example` claim in `filename`."""
    raw_spans = find_target_claim_spans(src) if target_spans is None else target_spans
    spans: list[tuple[int, int, int, int]] = [
        (sp[0], 0, sp[1], 10**9) if len(sp) == 2 else sp  # type: ignore[misc]
        for sp in raw_spans
    ]
    lines = combined.splitlines()
    first_err = next((ln.strip() for ln in lines if "error:" in ln), combined[:200])
    first_err = re.sub(r"^.*?(NegativeControls/)", r"\1", first_err)

    if not spans:
        return False, ["missing_target_theorem_or_example"], False, first_err

    hit_forbidden = [p.pattern for p in FORBIDDEN_ERROR_PATTERNS if p.search(combined)]
    if hit_forbidden:
        return False, hit_forbidden, False, first_err

    diagnostics: list[tuple[str, int, int, str]] = []
    cur_file: str | None = None
    cur_line = 0
    cur_col = 0
    cur_kind = ""
    cur_buf: list[str] = []
    for ln in lines:
        m = DIAG_HEADER_RE.match(ln)
        if m:
            if cur_file is not None and cur_kind == "error":
                diagnostics.append((cur_file, cur_line, cur_col, "\n".join(cur_buf)))
            cur_file = m.group(1).strip()
            cur_line = int(m.group(2))
            cur_col = int(m.group(3))
            cur_kind = m.group(4)
            cur_buf = [m.group(5)]
        elif cur_file is not None:
            cur_buf.append(ln)
    if cur_file is not None and cur_kind == "error":
        diagnostics.append((cur_file, cur_line, cur_col, "\n".join(cur_buf)))

    if not diagnostics:
        return False, ["no_structured_lean_error_diagnostic"], False, first_err

    expected_rel = f"NegativeControls/{filename}"
    hit_kernel = False
    for diag_file, diag_line, diag_col, diag_body in diagnostics:
        norm_file = normalize_diag_path(diag_file, lean_dir or LEAN_DIR)
        if norm_file != expected_rel:
            return False, [f"error_in_foreign_file:{norm_file}"], False, first_err
        pos = (diag_line, diag_col)
        in_target_span = any((l1, c1) <= pos <= (l2, c2) for l1, c1, l2, c2 in spans)
        if not in_target_span:
            first_start = (spans[0][0], spans[0][1])
            if pos < first_start:
                return False, [f"error_before_target_claim:line_{diag_line}_col_{diag_col}_lt_{first_start[0]}_{first_start[1]}"], False, first_err
            return False, [f"error_outside_target_claim:line_{diag_line}_col_{diag_col}"], False, first_err
        if any(p.search(diag_body) for p in KERNEL_REJECTION_PATTERNS):
            hit_kernel = True

    passed = (returncode != 0) and hit_kernel
    return passed, [], hit_kernel, first_err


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
    lean_spans = extract_target_spans_via_lean(files, env, LEAN_DIR)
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
        passed, hit_forbidden, hit_kernel, first_err = classify_nc_output(
            src, fpath.name, proc.returncode, combined, LEAN_DIR, lean_spans.get(fpath.name, [])
        )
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

    c2 = [r["id"] for r in results]
    if len(set(c2)) != len(c2):
        print(f"ERROR: Duplicate negative control IDs detected: {c2}", file=sys.stderr)
        return 1

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    out_file = OUT_DIR / "negative_controls.json"

    if args.check:
        if not out_file.exists():
            print(f"ERROR: {out_file} missing in --check mode.", file=sys.stderr)
            return 1
        committed = json.loads(out_file.read_text(encoding="utf-8"))
        c1 = [r["id"] for r in committed.get("controls", [])]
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

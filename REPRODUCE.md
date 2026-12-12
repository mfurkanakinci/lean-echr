# Reproducibility and Independent Verification Guide

This guide describes how to rebuild the Lean 4 formalization of the European Convention on Human Rights (ECHR), its Protocols, and the ECtHR Rules of Court from scratch and verify every theorem, negative control, treaty-text check, and Blueprint invariant.

## 1. Prerequisites

- Lean 4 pinned by [`lean/lean-toolchain`](lean/lean-toolchain) (`leanprover/lean4:v4.36.0`) and `lake`
- Python 3.11+

## 2. Build the Lean 4 library and run the executable self-check

```bash
cd lean
lake build
lake exe echr
```

The build completes with zero errors and zero warnings (`-DwarningAsError` clean). `lake exe echr` verifies the 57-article catalog, 21 explicit textual cross-references, 2 doctrinal links, and executes the 50-node Dung chain and 20-node cycle benchmarks.

## 3. Run all CI verification gates

From the repository root:

```bash
python3 tools/audit_axioms.py --check
python3 tools/run_negative_controls.py --check
python3 tools/verify_treaty_anchors.py --check
python3 tools/build_blueprint.py --check
```

What each gate checks:

- `tools/audit_axioms.py --check`: Runs `#print axioms` across all 723 public theorems in `lean/Echr/`, verifies zero occurrences of `sorry`, `admit`, `native_decide`, custom `axiom`, or `unsafe` in comment-stripped source, ensures only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`) appear, and verifies zero drift against `results/axiom_audit.json`.
- `tools/run_negative_controls.py --check`: Compiles all 24 negative controls (`lean/NegativeControls/NC01_*.lean` through `NC24_*.lean`) and verifies every false legal claim is rejected strictly by the Lean 4 kernel (never by syntax, import, or identifier errors), matching `results/negative_controls.json`.
- `tools/verify_treaty_anchors.py --check`: Verifies all 45 bidirectional treaty and Rules of Court checks against the official Council of Europe consolidated texts (`data/corpus/convention_eng.txt`, `data/corpus/rules_court_eng.txt`) and comment-stripped Lean 4 definitions/theorems, matching `results/treaty_anchors.json`.
- `tools/build_blueprint.py --check`: Verifies 100% coverage across all 10 Blueprint nodes, 13 Lean modules, 723 public theorems, 24 negative controls, and 45 treaty checks, matching `results/blueprint.json`.

## 4. Regenerating `results/*.json` after edits

To refresh the committed JSON artifacts after modifying Lean modules or verification tables, run the four scripts without `--check`:

```bash
python3 tools/audit_axioms.py
python3 tools/run_negative_controls.py
python3 tools/verify_treaty_anchors.py
python3 tools/build_blueprint.py
```

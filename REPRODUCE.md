# Reproducibility and Independent Verification Guide

This guide describes how to rebuild the Lean 4 formalization of the European Convention on Human Rights (ECHR), its Protocols, and the ECtHR Rules of Court from scratch and verify every theorem, negative control, treaty-text check, Blueprint invariant, and JSON verifier claim.

## 1. Prerequisites

- Lean 4 pinned by [`lean/lean-toolchain`](lean/lean-toolchain) (`leanprover/lean4:v4.36.0`) and `lake`
- Python 3.11+
- Node.js 20+

## 2. Build the Lean 4 library and run the executable verifier

```bash
cd lean
lake build --wfail
lake exe echr
lake exe echr verify --input ../data/demo_verifier_dossier.json
```

The build completes with zero errors and zero warnings (`--wfail` clean). `lake exe echr` verifies the 57-article catalog, 21 explicit textual cross-references, 2 doctrinal links, and executes the 50-node Dung chain and 20-node cycle benchmarks.

To verify a full dossier (Layer 1 official HUDOC citation & treaty-registry checks + Layer 2 compiled Lean 4 kernel evaluation):

```bash
python3 tools/verify_dossier.py --input data/demo_verifier_dossier.json
```

## 3. Run all CI verification gates

From the repository root:

```bash
python3 tools/audit_axioms.py --check
python3 tools/run_negative_controls.py --check
python3 tools/build_treaty_registry.py --validate
python3 tools/verify_derogation_register.py --check
python3 tools/verify_treaty_anchors.py --check
python3 tools/build_blueprint.py --check
python3 tools/eval_axis_decisiveness.py --check
python3 tools/eval_reading_invariance.py --check
python3 tools/verify_claim_bundles.py --check
python3 tools/integrate_ecthr_judgments.py --check
python3 tools/verify_formalisation.py --check
python3 tools/test_v02_verifier.py
node tools/verify_golden.mjs
node tools/verify_external_cases.mjs
```

What each gate checks:

- `tools/audit_axioms.py --check`: Runs `#print axioms` across all 931 public theorems across 24 Lean modules in `lean/Echr/`, verifies zero occurrences of `sorry`, `admit`, `native_decide`, custom `axiom`, or `unsafe` in comment-stripped source, ensures only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`) appear, and verifies zero drift against `results/axiom_audit.json`.
- `tools/run_negative_controls.py --check`: Compiles all 41 negative controls (`lean/NegativeControls/NC01_*.lean` through `NC41_*.lean`, including `NC30`–`NC34` locking `Echr.Core.Precedent` and Art. 5 § 3 Limb-1/Limb-2 separation, `NC35` locking `DerogationRegister`, `NC36` locking VCLT Art. 33 EN–FR `Concordance`, `NC37`–`NC38` locking `ReadingInvariance`, `NC39` locking `ClaimBundle` non-empty `paragraphRefs`, `NC40` locking Art. 15 § 2 sequential guard-bypass rejection, and `NC41` rejecting the false claim that `.respect` compliance guarantees `.protect` compliance) and verifies every false legal claim is rejected strictly by the Lean 4 kernel on or after the target `theorem`/`example` line inside the NC file itself (never by syntax, import, foreign-file, or pre-target helper errors), matching `results/negative_controls.json`.
- `tools/build_treaty_registry.py --validate`: Validates the v2.0.0 pan-European Treaty Registry (`data/treaty_registry.json`, 46 active CoE States + former party Russia, 316 exact-day ratified/ceased bindings, 0 `status_only`, 230 reservations/declarations, 83 Article 56 territorial extensions, successor continuity and historical denunciation intervals).
- `tools/verify_derogation_register.py --check`: Validates the 27-entry, 17-State ECHR Article 15 Derogation Register (`data/art15_derogation_register.json`) via strict field-by-field parsing against `lean/Echr/Core/DerogationRegister.lean`, `data/treaty_registry.json` binding intervals, and pinned SHA-256 CoE source snapshots in `data/corpus/provenance.json`.
- `tools/verify_treaty_anchors.py --check`: Verifies all 60 bidirectional EN–FR treaty and Rules of Court checks (`45` English + `15` authentic French) against the official Council of Europe consolidated texts (`data/corpus/convention_eng.txt`, `data/corpus/convention_fra.txt`, `data/corpus/rules_court_eng.txt`) and comment-stripped Lean 4 definitions/theorems, matching `results/treaty_anchors.json`.
- `tools/build_blueprint.py --check`: Verifies 100% coverage across all 16 Blueprint nodes, 24 Lean modules, 931 public theorems, 41 negative controls, and 60 treaty checks — locking every Blueprint `keyTheorem` to its compiled Lean 4 kernel `fullName` and canonical `typeSha256` signature — matching `results/blueprint.json`.
- `tools/eval_axis_decisiveness.py --check`: Computes and checks exact 4-axis single-flip decisiveness profiles across all `20 × 16 = 320` compiled Strasbourg Atlas coordinates (`results/atlas_16.json` → `results/axis_decisiveness.json`, verifying exact involution pairing and zero drift).
- `tools/eval_reading_invariance.py --check`: Evaluates `lake exe echr reading-invariance --stdin` across all 918 blind HUDOC cases in Mode A (22 seeds) and Mode B (22 seeds + 199 chronological `< t` LFO pool) over canonical product reading spaces `∏ R(p)`, verifying zero soundness violations against `results/scale_v3_4_eval.json` and zero drift against `results/reading_invariance_eval.json`.
- `tools/verify_claim_bundles.py --check`: Runs mandatory two-stage verification (Stage 1 offline pinned-source SHA-256, `sourceVersion`, paragraph-localized verbatim substring membership strictly inside the claimed article/paragraph section, non-empty `paragraphRefs`, comment-stripped audited theorem registry + Stage 2 `lake exe echr verify-bundle --stdin`) across 160 real ECHR bundles and 550 balanced corrupted bundles (`100.0%` rejection, `0` false accepts, including 50 wrong-paragraph-ref swaps with authentic spans), matching `results/claim_bundles_eval.json`.
- `tools/integrate_ecthr_judgments.py --check`: Offline zero-dependency verification of `results/ecthr_judgments_integration.json` against `lean/Echr/Core/Precedent.lean` (`22/22` seeds), `results/scale_v3_4_eval.json` (`918/918` Track 1B cases, full-judgment and `Merits`-only Mode A/B exact-support citation alignment + explicit `citationFunctionCaveat` + deterministic Unicode/NBSP-normalized, parenthesis-aware per-clause `classify_citation_occurrences` / `classify_citation_functions` / `classify_citation_context` multi-function self-tests (same-paragraph forward/reverse and separate-paragraph invariance, parenthetical semicolon chain vs. contrast isolation, negated-departure and negated-similarity guards), judgment-scoped short-name alias resolution and raw-offset span self-tests (`build_judgment_case_aliases`, `classify_citation_spans`, `classify_citation_span_at`, fail-closed collision / qualifier / inter-State / anonymized-initial / `ibid.` guards), discourse-layer self-tests (`classify_judgment_section_header`, `detect_clause_speaker`, bare `(compare ...)` / `, and compare ...` isolation, standalone-citation `prev_sentence` attachment, and concessive `next_sentence` contrast guards), refined-cue and `subFunction` self-tests (`contrast,`, `a contrario`, `conversely`, `unlike <Case>`, `compare and contrast`, `cannot be transposed`, `general_principle` vs `applied_to_facts` / `followed`, `not_followed` / `overruled`), strictly non-kernel Layer 2 calibrated fusion and selective-abstention self-tests (`apply_temperature_scaling`, `validate_layer2_prediction`, `layer1_polarity_prior`, `fuse_citation_context`, `compute_expected_calibration_error`, real subprocess `--fuse-stdin` CLI checks, per-class thresholds, margin gating, strict `speaker == "court"` lock, exact-tie / uncalibrated / whitespace-span / unordered-ECE / duplicate-key / NaN fail-closed guards), Chamber-vs-Grand-Chamber same-application version resolution, and topic-specific applied-precedent ranking self-tests), `results/jurisprudence_timeline.json` (`10/10` Grand Chamber departure-chain citation links), pinned `lszoszk/ecthr-judgments` commit `2dd50699d6dc3e54c4149ff93a7ef766a7f219ba` shard SHA-256 digests, and strict zero CC BY-NC-SA 4.0 raw-text redistribution. To rebuild from Hugging Face locally (requires `duckdb`), run `python3 tools/integrate_ecthr_judgments.py --fetch --cache-dir /tmp/ecthr_judgments_hf` followed by `--build --cache-dir /tmp/ecthr_judgments_hf` (preserving the existing verified leakage cross-audit, or pass `--blind-jsonl <path>` to re-run all 918 non-empty blind packets) or `--extract-circumstances <HUDOC_ID>`.
- `tools/eval_coverage_and_votes.py --check`: Re-runs the compiled Lean 4 `reading-invariance` binary across all 918 Track 1B blind HUDOC cases to verify zero drift on the symbolic selective-abstention Coverage–Accuracy Frontier (`results/coverage_and_votes_eval.json`) and validates the `sxu/SV-ECHR` (Xu et al., ACL 2024, commit `f08bc241c3c733b5a1971d8ca7a9002c4a3ef64f`) Article 10 judicial split-vote cross-analysis (`412/412` verified ground-truth overlap, `68` split-vote judgments, Art. 5 § 3 Limb-2 explicitly excluded) plus deterministic unit checks (selective frontier math, 10-row-per-case deduplication, `[0, 0]` never treated as unanimous, cross-article vote isolation).
- `tools/verify_formalisation.py --check`: Validates `formalisation.json` against `STANDARDS.md` Section 1, verifying all 64-hex SHA-256 checksums on disk, dual license fields (`Apache-2.0` / `CC-BY-4.0`), and exact metric parity with `results/*.json`.
- `tools/test_v02_verifier.py`: Runs the complete end-to-end verification and fault-injection suite (`39/39` suites) covering all 17 `lake exe echr verify` claim kinds, fail-closed partial-input handling, 6-tier institutional precedent authority + non-ECHR body scope guard (`Echr.Core.Authority`), temporal case-based precedent constraint (`Echr.Core.Precedent`, 22 HUDOC precedents across Art. 10, Art. 5 § 3-promptness, and Art. 5 § 3-remand), Art. 10 stepwise premature-before-balancing detection, ReadingInvariance same-day vacuity boundary, authoritative treaty-registry interval/continuity overrides, joint single-record HUDOC citation checks against the exhaustive 83,089-record official HUDOC catalog, and composite Vertical A/B invariants.
- `tools/verify_golden.mjs`: Verifies 85/85 deterministic Lean–TypeScript parity assertions (20 Art. 35 § 1 deadlines + 65 closed legitimate-aim checks) comparing `tools/echrCalc.ts` against `results/golden_vectors.json` generated by `lake exe echr golden`.
- `tools/verify_external_cases.mjs`: Verifies 24/24 HUDOC-cited ECtHR benchmark cases across all 9 modules (`M1`–`M9`) against `tools/echrCalc.ts` and the compiled Lean 4 `results/atlas_16.json` (`20 × 16 = 320` coordinates).

## 4. Regenerating `results/*.json` after edits

To refresh the committed JSON artifacts after modifying Lean modules or verification tables, run the four scripts without `--check`:

```bash
python3 tools/audit_axioms.py
python3 tools/run_negative_controls.py
python3 tools/verify_treaty_anchors.py
python3 tools/build_blueprint.py
```

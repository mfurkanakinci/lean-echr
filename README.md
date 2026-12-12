# lean-echr

[![Lean 4 CI](https://github.com/mfurkanakinci/lean-echr/actions/workflows/ci.yml/badge.svg)](https://github.com/mfurkanakinci/lean-echr/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-informational.svg)](lean/lean-toolchain)

Machine-checked Lean 4 formalization and multi-reading defeasible legal reasoning library for the **European Convention on Human Rights (ECHR)**, **Protocols Nos. 1, 4, 6, 7, 12, 13, and 16**, and the **ECtHR Rules of Court** (edition entering into force 15 September 2025).

Interactive web explorer (Turkish and English): **[echr.mfurkan.dev](https://echr.mfurkan.dev/)**
Companion Turkish legislation formalization: **[mfurkanakinci/lean-turkish-law](https://github.com/mfurkanakinci/lean-turkish-law)**

## Verified Snapshot

Every metric below is mechanically checked in GitHub Actions CI on every push and pull request:

| Metric | Verified Value | Gate |
|---|---:|---|
| Lean 4 toolchain | `v4.36.0` (zero Mathlib) | `cd lean && lake build` |
| Formalized modules | `13` (`4` core + `9` Level-3 reasoning) | `results/axiom_audit.json` |
| Public axiom-clean theorems | `742` (`551` universal, `52` zero-axiom) | `python3 tools/audit_axioms.py --check` |
| `sorry`, `admit`, `native_decide`, custom `axiom`, `unsafe` | `0` | `python3 tools/audit_axioms.py --check` |
| Kernel-rejected negative controls | `26 / 26` (`NC01`–`NC26`) | `python3 tools/run_negative_controls.py --check` |
| Bidirectional treaty & Rules of Court checks | `45 / 45` (`ECHR-A01`–`ECHR-A45`) | `python3 tools/verify_treaty_anchors.py --check` |
| Formal Blueprint matrix nodes | `10 / 10` (100% module/NC/check coverage) | `python3 tools/build_blueprint.py --check` |
| Strasbourg 16-reading Atlas (M1–M9) | `20 × 16 = 320` compiled Lean coordinates | `cd lean && lake exe echr atlas` |
| Compiled interactive decision tables (M5, M6, M8) | `102` input states · `1,092` Lean verdicts | `cd lean && lake exe echr tables` |
| Lean–TypeScript golden parity (Level 2) | `85 / 85` assertions (20 deadlines + 65 aims) | `node tools/verify_golden.mjs` |
| HUDOC-verified scenario suite | `24 / 24` unique official HUDOC IDs (`M1`–`M9`) | `node tools/verify_external_cases.mjs` |
| Independent 100-case pan-European HUDOC benchmark | `100 / 100` disjoint landmarks across `32` CoE States (`47` 16-reading invariant · `15` direct · `12` split · `16` evaluative `.undet` · `10` scope boundaries; `124` disjoint HUDOC IDs) | `node tools/verify_independent_pilot_100.mjs --check-lean` |
| Cataloged Convention & Protocol articles | `57` (`21` textual cross-refs, `2` doctrinal links) | `cd lean && lake exe echr` |

## What This Library Does *Not* Decide with Booleans

A common first-glance misconception about legal formalization is that it reduces judicial balancing to hand-entered booleans (`proportionate := .yes`). This library enforces the opposite:

1. **Objective-only non-circular locks (`evalArt8/9/10/11ObjectiveOnly`, `evalP1Art1/P1Art3/P4Art2/Protocol12Art1ObjectiveOnly`):** Strip every evaluative judicial-balancing input (`pressingSocialNeed`, `proportionateMeasure`, `fairBalanceAchieved`, `veryWeightyReasons`) to `.unknown` (`EvaluativeJudgment.openToCourt`). Even if a caller passes `proportionateMeasure := .yes` and `pressingSocialNeed := .yes`, Lean's kernel **rejects** forcing `.sat` ([`NC26`](lean/NegativeControls/NC26_Art10ObjectiveOnlyCannotBeForcedSat.lean)) and returns `.undet` (`openTexture`).
2. **Hard treaty boundaries proven *without* balancing booleans:** Even with all evaluative prongs locked to `.unknown`, Lean still proves `.viol` for invoking `"national security"` under Art. 9 § 2 (*Nolan and K.*), for blanket automatic prisoner disenfranchisement (*Hirst No. 2*), for an exclusive ethnic candidacy bar (*Sejdić and Finci*), for Art. 3 non-refoulement despite national security (*Chahal*/*Saadi*), and for Art. 5 § 3 review by a prosecutor (*Medvedyev*, `NC15`). Separately, `deriveProtocolBinding` derives optional Protocol applicability directly from entry-into-force, denunciation, and event calendar dates (returning `.notRatifiedOrNotYetInForce` / inapplicable `.sat` when unbound, or fail-closed `.bindingUnknown` if any supplied date is invalid).
3. **Explicit scope & evaluative honesty:** In the 100-case pan-European benchmark, 16 landmarks where proportionality or fair balance is genuinely evaluative return `.undet`, and 10 landmarks outside current rule schemas are explicitly listed as `outside_current_model_scope`.

> **Epistemological separation:** Formal Lean 4 proofs (`lean/`, `results/axiom_audit.json`, `results/blueprint.json`, `results/atlas_16.json`) are strictly separated from the companion empirical case-law datasets (`results/hudoc_empirical_map.json` covering 23,562 ECtHR judgments from 1960–2021 + post-2021 live HUDOC counts, and `results/aym_echr_bridge.json` containing anonymized aggregate Turkish Constitutional Court citation statistics). Case frequency is never treated as a criterion of legal validity.

## Architecture

- **Zero Mathlib, standard kernel axioms only.** Every public theorem is audited via `#print axioms` and uses only standard Lean foundations (`propext`, `Quot.sound`, `Classical.choice`).
- **Four-valued verdict calculus (`Echr.Core.Verdict`).** Distinguishes `sat` (compliant), `viol` (violation), `undet` (undetermined), and `conf` (unresolved horizontal normative collision). Explicitly separates missing facts (`missingFact`) from Strasbourg evaluative open texture (`openTexture`) and preserves full chronological reason traces across strictly associative conjunction and disjunction.
- **Defeasible & multi-reading reasoning (`Echr.Core.Defeasible` + `Echr.Reasoning.*`).**
  - Polynomial memoized Dung grounded-extension engine with a universally proven finite-graph fixpoint theorem (`stepGrounded_computeGrounded_fixpoint`).
  - Each of the 9 reasoning modules (`M1`–`M9`) exposes a 16-point interpretive reading space encoding documented Strasbourg doctrinal axes (e.g., *Bankovic* vs *Al-Skeini*, *Georgia v. Russia (II)* vs *Ukraine and the Netherlands v. Russia*, *Scoppola No. 2* *lex mitior*, *Zolotukhin* vs *A and B v. Norway*, *Roman Zakharov* vs *Big Brother Watch*).
  - Core treaty invariants (such as Art. 15 § 2 non-derogable rights, Art. 9 § 2 exclusion of national security per *Nolan and K.*, Art. 3 non-refoulement, or Art. 5 § 3 prompt judicial review) are proven across **all 16 readings**, while genuine interpretive divergence is surfaced explicitly.
- **Official Council of Europe corpus (`data/corpus/`).** Consolidated English authentic text (`convention_eng.txt`), Turkish official translation (`convention_tur.txt`), and ECtHR Rules of Court (`rules_court_eng.txt`) with SHA-256 provenance recorded in [`data/corpus/provenance.json`](data/corpus/provenance.json).

## Module Map

| Node | Module | Scope | Public Theorems | Negative Controls |
|---|---|---|---:|---|
| Core | `Echr.Core.Date` | Checked Gregorian calendar arithmetic, P15 4-month cutoff (`2022-02-01`), COVID-19 windows | 18 | — |
| Core | `Echr.Core.Verdict` | 4-valued `Verdict`, `WellFormedFields`, associative `TracedVerdict`, `EvaluativeJudgment`, non-blank guards | 36 | — |
| Core | `Echr.Core.Defeasible` | Hohfeldian positions, memoized Dung grounded fixpoint, typed three-stage test, *Merabishvili* Art. 18 | 20 | — |
| Core | `Echr.Core.Corpus` | 57-article ECHR/Protocol catalog, textual vs doctrinal cross-refs, paragraph derogability | 6 | — |
| M1 | `Echr.Reasoning.JurisdictionAttributionDefeasible` | Arts. 1, 32, 33, 34, 47, 56–58, P16, *Al-Skeini*, *Bosphorus*, *Belilos*, *Silih*/*Janowiec*, *Quark Fishing* | 92 | `NC01`–`NC02`, `NC25` |
| M2 | `Echr.Reasoning.AdmissibilityDefeasible` | Arts. 34–35, 4/6-month rule (*Orhan*), COVID extensions (*Saakashvili*/*Kryuk*/*Hajili*), Rule 47 | 78 | `NC03`–`NC05` |
| M3 | `Echr.Reasoning.DerogationAbuseDefeasible` | Arts. 15–18, non-derogable hard core, *Perincek*/*Piermont*, *Merabishvili*/*Demirtas No. 2* | 72 | `NC06`–`NC08` |
| M4 | `Echr.Reasoning.RemediesExecutionDefeasible` | Rule 39, Art. 37 / Rule 43, Art. 41 / Rule 60, Art. 30 / Rule 72, Art. 43, Art. 46 / Rule 61, P16 | 72 | `NC09`–`NC10` |
| M5 | `Echr.Reasoning.Articles2to4Defeasible` | Arts. 2, 3, 4, Protocols 6 & 13 (*McCann*, *Osman*, *Bouyid*, *Gafgen*, *Saadi*, *Ocalan*, *S.M.*) | 61 | `NC11`–`NC13` |
| M6 | `Echr.Reasoning.Article5Defeasible` | Art. 5 §§ 1–5 (*Guzzardi*, *Austin*, *S., V. and A.*, *Brogan*, *Medvedyev*, *Alparslan Altan*) | 59 | `NC14`–`NC15` |
| M7 | `Echr.Reasoning.Articles6and7Defeasible` | Arts. 6 & 7 (*Engel*, *Eskelinen*, *Astradsson*, *Allen*, *Salduz*/*Beuze*, *Scoppola No. 2*, *Kononov*) | 61 | `NC16`–`NC18` |
| M8 | `Echr.Reasoning.Articles8to11Defeasible` | Arts. 8–11 closed-aim asymmetries (*Nolan and K.*), surveillance (*Zakharov*/*BBW*), objective-only locks | 80 | `NC19`–`NC21`, `NC26` |
| M9 | `Echr.Reasoning.Articles13_14_ProtocolsDefeasible` | Arts. 12–14 & Protocols 1, 4, 7, 12, date-derived `deriveProtocolBinding`, objective-only locks | 87 | `NC22`–`NC24` |

## Quick Verification

```bash
cd lean
lake build
lake exe echr
cd ..
python3 tools/audit_axioms.py --check
python3 tools/run_negative_controls.py --check
python3 tools/verify_treaty_anchors.py --check
python3 tools/build_blueprint.py --check
```

For step-by-step instructions and artifact details, see [REPRODUCE.md](REPRODUCE.md).

## Repository Layout

```text
lean-echr/
├── .github/workflows/ci.yml      # Full Lean 4 + axiom + NC + treaty-text + Blueprint CI
├── data/corpus/                  # Official Council of Europe texts + SHA-256 provenance
├── lean/                         # Lean 4.36.0 library (Echr/Core, Echr/Reasoning, NegativeControls)
├── results/                      # Committed zero-drift JSON audit & Blueprint artifacts
├── tools/                        # Independent Python verification scripts (--check CI gates)
├── CITATION.cff
├── LICENSE
├── README.md
├── REPRODUCE.md
└── SECURITY.md
```

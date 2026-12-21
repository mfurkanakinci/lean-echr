# lean-echr

[![Lean 4 CI](https://github.com/mfurkanakinci/lean-echr/actions/workflows/ci.yml/badge.svg)](https://github.com/mfurkanakinci/lean-echr/actions/workflows/ci.yml)
[![Code License: Apache 2.0](https://img.shields.io/badge/Code_License-Apache_2.0-blue.svg)](LICENSE)
[![Data & Docs: CC BY 4.0](https://img.shields.io/badge/Data_%26_Docs-CC_BY_4.0-lightgrey.svg)](LICENSE-DATA)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-informational.svg)](lean/lean-toolchain)

Machine-checked Lean 4 formalization, cross-module defeasible reasoning library, and executable neuro-symbolic legal verifier for the **European Convention on Human Rights (ECHR)**, **Protocols Nos. 1, 4, 6, 7, 12, 13, and 16**, and the **ECtHR Rules of Court** (edition entering into force 15 September 2025).

Interactive web explorer (Turkish and English): **[echr.mfurkan.dev](https://echr.mfurkan.dev/)**
Companion Turkish legislation formalization: **[mfurkanakinci/lean-turkish-law](https://github.com/mfurkanakinci/lean-turkish-law)**

## Try the Executable Verifier in 10 Seconds (`v0.5.0`)

`lean-echr` is not only a proof library — it ships a zero-default compiled Lean 4 verifier (`lake exe echr verify`, `reading-invariance`, and `verify-bundle`) with **17 claim kinds** spanning all 9 reasoning modules (`M1`–`M9`), 6-tier institutional precedent-hierarchy verification (`Echr.Core.Authority`), temporal case-based precedent constraint (`Echr.Core.Precedent`, Horty reason/dimension model + *Chapman v. UK* [GC] § 70), polynomial-time reading-invariant precedent reasoning over exponential product reading spaces (`Echr.Core.ReadingInvariance`), and offline proof-carrying legal claim bundles (`Echr.ClaimBundle`, `schemas/claim_bundle.schema.json`), paired with a Layer 1 exact-day treaty/reservation registry & exhaustive 83,089-record HUDOC citation orchestrator (`tools/verify_dossier.py`):

```bash
cd lean && lake build --wfail && cd ..

# Run Layer 1 (46 CoE States + Russia treaty registry + complete 83,089-record HUDOC catalog with 6-tier originatingbody hierarchy)
# + Layer 2 (compiled Lean 4 Vertical A + Vertical B + precedent authority verifier) on the demo dossier:
python3 tools/verify_dossier.py --input data/demo_verifier_dossier.json

# Or invoke the compiled Lean 4 verifier directly via stdin/file (exit 0 = clean, 2 = legal error/premature, 1 = parse error):
./lean/.lake/build/bin/echr verify --input data/demo_verifier_dossier.json
```

On [`data/demo_verifier_dossier.json`](data/demo_verifier_dossier.json), the verifier deterministically separates three distinct outcomes in one pass:

- **Layer 1 & 2 Contradictions (`contradicted`, exit `2`):** catches Protocol 15 4-month expiry (`Art. 35 § 1`), an Art. 15 derogation attempting to validate a prosecutor under Art. 5 § 3 (`m3_m6_derogation_cannot_substitute_prosecutor_for_judge`), an Art. 15 derogation targeting non-derogable Art. 3, `"national security"` invoked under Art. 9 § 2 (*Nolan and K.*), a Rule 39 interim measure mistakenly treated as curing a non-suspensive domestic remedy under Art. 13 (`rule39_compliance_never_cures_missing_suspensive_art13_remedy`), a self-contradictory domestic remedy claimed ineffective under Art. 35 yet effective under Art. 13, *Scordino* acknowledgment + Art. 5 § 5 availability without adequate redress, unratified Protocol No. 4 (`GBR`), post-cessation `RUS` (`2022-09-16`), and a Chamber mis-citation of *Salduz v. Turkey* [GC] (`001-89893`).
- **Skipped Mandatory Prongs (`premature_conclusion`, exit `2`):** catches an Art. 10 compliance claim where `domesticLegalBasis` was omitted (zero-default wire decoding forces omitted fields to `.unknown`).
- **Judicial Discretion Boundary (`requires_judicial_assessment`):** when all objective Art. 10 gates hold, proportionality and necessity remain strictly locked to `.openTexture` (`evalArt10ObjectiveOnly_refuses_sat_when_only_law_and_aim_hold`), and Art. 17 smuggling is blocked (`evalArt10ObjectiveOnly_blocks_art17_smuggling`).

## Verified Snapshot

Every metric below is mechanically checked in GitHub Actions CI on every push and pull request:

| Metric | Verified Value | Gate |
|---|---:|---|
| Lean 4 toolchain | `v4.36.0` (zero Mathlib) | `cd lean && lake build --wfail` |
| Formalized modules | `24` (`11` core + `11` Level-3/composite/obligation-spectrum + `2` verifier/claim-bundle) | `results/axiom_audit.json` |
| Public axiom-clean theorems | `932` (`708` universal, `63` zero-axiom) | `python3 tools/audit_axioms.py --check` |
| `sorry`, `admit`, `native_decide`, custom `axiom`, `unsafe` | `0` | `python3 tools/audit_axioms.py --check` |
| Kernel-rejected negative controls | `41 / 41` (`NC01`–`NC41`) | `python3 tools/run_negative_controls.py --check` |
| Bidirectional EN–FR treaty & Rules of Court checks | `60 / 60` (`ECHR-A01`–`ECHR-A60`: `45` EN + `15` FR authentic) | `python3 tools/verify_treaty_anchors.py --check` |
| Formal Blueprint matrix nodes | `16 / 16` (100% module/NC/check coverage) | `python3 tools/build_blueprint.py --check` |
| Tripartite Obligation Spectrum (`Echr.Reasoning.ObligationSpectrum`) | Universal `respect–protect–fulfil` passive-state separation across Art. 1/*Ilaşcu* scope, *Osman* § 116 burden guard & compiled M1/M4/M5/M8/M9 evaluators across all 16 readings (`NC41`) | `lean/Echr/Reasoning/ObligationSpectrum.lean` |
| Article 15 Derogation Register (`1957`–`2024`) | `28` canonical CoE episodes across all `17` derogating States (`17/17` `treaty_registry` binding-interval parity, explicit `TerminationKind`, `0` non-derogable core derogations, Ukraine 2022 structural-clause flag cleared in 2024, Türkiye 2023 earthquake notice naming derogable Art. 4 § 2) | `python3 tools/verify_derogation_register.py --check` |
| VCLT Art. 33 EN–FR authentic concordance | `57/57` articles paragraph-equal, Arts. 8–11 closed legitimate-aim parity in both authentic languages, `12` VCLT Art. 33 doctrinal pairs | `lean/Echr/Core/Concordance.lean` |
| v0.5.1 Verifier regression & fault-injection suite | `40 / 40` suites (17 CLI claim kinds across M1–M9 + 6-tier Authority & non-ECHR body guard + Art. 5 § 3 Limb-1/Limb-2 separated Horty/Chapman Precedent Constraint + Art. 10 stepwise premature-conclusion guard + ReadingInvariance vacuity boundary + Treaty Registry v2.0.0 + CLI exit codes) | `python3 tools/test_v02_verifier.py` |
| Symbolic Coverage–Accuracy Frontier & SV-ECHR Art. 10 split-vote cross-analysis | `918` blind HUDOC cases (`Mode A` T1 `134/155` [16.88% cov, 86.45% acc] → T2 `84/97` [10.57%, 86.60%] → T3 `93/102` [11.11%, 91.18%]; `Mode B` T1 `120/145` [15.80%, 82.76%] → T2 `30/36` [3.92%, 83.33%] → T3 `69/75` [8.17%, 92.00%]); `412/412` verified Art. 10 ground-truth overlap with `sxu/SV-ECHR` (`68` split-vote judgments: `reading_sensitive` split-vote rate `20.83%` [Mode A] / `18.50%` [Mode B] vs `10.00%` / `9.09%` for reading-invariant constrained cases; Art. 5 § 3 explicitly excluded due to article-level label conflation) | `python3 tools/eval_coverage_and_votes.py --check` |
| Reading-Invariant Precedent Reasoning (`Echr.Core.ReadingInvariance`) | `918 / 918` blind HUDOC cases over canonical product space `∏ R(p)` (`0` soundness violations): Mode A `84/97` (`86.60%`) invariant-constrained, `282` reading-sensitive exposed, `727` with 1-step counterfactual flip; Mode B (`199` `< t` LFO pool) `30/36` (`83.33%`) invariant-constrained, `388` reading-sensitive | `python3 tools/eval_reading_invariance.py --check` |
| Offline Proof-Carrying Claim Bundles (`Echr.ClaimBundle`) | `160 / 160` real ECHR bundles verified across `5` claim kinds (two-stage: offline pinned-source SHA-256 + paragraph-localized verbatim substring + non-empty `paragraphRefs` + Lean kernel replay), `550 / 550` corrupted bundles rejected (`100.0%`, `0` false accepts) | `python3 tools/verify_claim_bundles.py --check` |
| Exhaustive official HUDOC metadata catalog | `83,089` records (`29,507` judgments · `53,512` decisions · `70` advisory-opinion collection records: 24 opinion texts, 14 request/competence decisions, 32 legal summaries in ENG/FRE; 6-tier `originatingbody` hierarchy: `564` GC · `104` Plenary Court 1959–1994 · `42,733` Chamber · `70` AO · `28,295` Committee · `11,302` former Commission 1955–1998 · `21` unclassified, `1955-09-23` to `2026-12-10`) | `results/hudoc_catalog_manifest.json` |
| Pan-European Treaty Registry (`v2.0.0`) | `46` active CoE States + former party `RUS` (`2022-09-16` cessation), `316/316` exact-day bindings (`0` `status_only`), `230` official reservations/declarations, `83` Art. 56 territorial extensions (cross-verified via `verdragenbank.overheid.nl` & UNTS Reg. No. 2889) | `python3 tools/build_treaty_registry.py --validate` |
| Strasbourg 16-reading Atlas (M1–M9) & per-axis decisiveness | `20 × 16 = 320` compiled Lean coordinates · `11/80` active axes (`11` single-axis sensitive at `16/16`, `9` invariant at `0/16`, `0` multi-axis confounding) | `python3 tools/eval_axis_decisiveness.py --check` |
| Compiled interactive decision tables (M5, M6, M8) | `102` input states · `1,092` Lean verdicts | `cd lean && lake exe echr tables` |
| Lean–TypeScript golden parity (Level 2) | `85 / 85` assertions (20 deadlines + 65 aims) | `node tools/verify_golden.mjs` |
| HUDOC-verified scenario suite | `24 / 24` unique official HUDOC IDs (`M1`–`M9`) | `node tools/verify_external_cases.mjs` |
| Independent 100-case pan-European HUDOC benchmark | `100 / 100` disjoint landmarks across `32` CoE States (`47` 16-reading invariant · `15` direct · `12` split · `16` evaluative `.undet` · `10` scope boundaries; `124` disjoint HUDOC IDs) | `node tools/verify_independent_pilot_100.mjs --check-lean` |
| Pre-registered blind full-text HUDOC scale evaluation (`v3.4`) | `918` qualifying 1999–2021 ENG GC/CH judgments across `43` respondent States (`42` active CoE + `RUS`; `482` Art. 10 · `436` pure Limb-2 Art. 5 § 3-remand; `0/918` audited identifying-channel leaks & `0` seed appno overlap); zero-strip raw `§` spans `99.58%` / `99.51%`; Mode A `134/155` (`86.45%`, Art. 10 `21/28` `+10.71pp` vs always-violation baseline, state-side `3.17×` NV base-rate lift); Mode B (`199` chronological `< t` `extraCases`) `120/145` (`82.76%`, `103` *Chapman* § 70 tensions, Art. 5 § 3-remand `70/81` `86.42%`, state-side `4.04×` NV lift) | `results/scale_v3_4_eval.json` |
| Cataloged Convention & Protocol articles | `57` (`21` textual cross-refs, `2` doctrinal links) | `cd lean && lake exe echr` |

## What This Library Does *Not* Decide with Booleans

A common first-glance misconception about legal formalization is that it reduces judicial balancing to hand-entered booleans (`proportionate := .yes`). This library enforces the opposite:

1. **Information-order monotonicity & orthogonal `AuditVerdict` (`Echr.Core.Partial`):** Proves universally that refining `.unknown` fields to `.yes`/`.no` can NEVER flip a definite `.sat` to `.viol`/`.undet` or a definite `.viol` to `.sat`/`.undet` (`audit_monotone_viol_cannot_be_rescued_by_refinement`). Separates meta-audit outcomes (`consistent_with_model`, `contradicted`, `premature_conclusion`, `missing_fact`, `requires_judicial_assessment`) from the underlying four-valued `Verdict` and never overclaims `"verified"`.
2. **Objective-only non-circular locks (`evalArt8/9/10/11ObjectiveOnly`, `evalP1Art1/P1Art3/P4Art2/Protocol12Art1ObjectiveOnly`):** Strip every evaluative judicial-balancing input (`pressingSocialNeed`, `proportionateMeasure`, `fairBalanceAchieved`, `veryWeightyReasons`, *Delfi* factors, and Art. 17 guillotine smuggling) to `.unknown`. Even if a caller passes `proportionateMeasure := .yes` and `pressingSocialNeed := .yes`, Lean's kernel **rejects** forcing `.sat` ([`NC26`](lean/NegativeControls/NC26_Art10ObjectiveOnlyCannotBeForcedSat.lean)) and returns `.undet` (`openTexture`).
3. **True cross-module non-override theorems (`Echr.Reasoning.Composite`):** Quantifies universally across M3 × M6 (`m3_m6_derogation_cannot_cure_art5_1_no_domestic_law`, `m3_m6_derogation_cannot_substitute_prosecutor_for_judge`, [`NC27`](lean/NegativeControls/NC27_Art15DerogationCannotCureProsecutor.lean)), M2 × M6 × M4 (`art5_5_remedy_availability_does_not_strip_victim_status`, *Scordino* + *Jeronovičs*), and M5 × M4 × M9 × M2 (`rule39_compliance_never_cures_missing_suspensive_art13_remedy`, `cross_module_remedy_contradiction_always_contradicted`).
4. **Institutional formation hierarchy (`Echr.Core.Authority`):** Formalizes the Convention's six institutional tiers (`Grand Chamber` > pre-1998 `Plenary Court` > `Chamber` > `Committee` [WECL only, Art. 28 § 1(b)] > former `Commission` [1955–1998], plus non-binding Protocol 16 `Advisory Opinion` [P16 Art. 5]). Proves universally that Committees never supersede precedent, Chambers cannot depart from Grand Chamber or Plenary Court without Art. 30 / Rule 72 § 2 relinquishment ([`NC28`](lean/NegativeControls/NC28_CommitteeOrChamberCannotOverrideGrandChamber.lean)), Chamber splits never auto-resolve (`requires_judicial_assessment`), and Protocol 16 opinions are never legally binding overrides.
5. **Explicit scope & empirical honesty:** Formal Lean 4 proofs (`lean/`, `results/axiom_audit.json`, `results/blueprint.json`) are strictly separated from empirical HUDOC metadata (`data/hudoc_complete_catalog.json.gz`, 83,089 records — metadata only, no full paragraph text; citation checks return `matched` / `mismatch` / `out_of_coverage`). All `316/316` ratified/ceased treaty bindings in `data/treaty_registry.json` carry verified exact day-level dates cross-checked across the official Netherlands Treaty Database (`verdragenbank.overheid.nl`) and UNTS Registration No. 2889; invalid or missing dates fail closed to `bindingUnknown`.

## Module Map

| Node | Module | Scope | Public Theorems | Negative Controls |
|---|---|---|---:|---|
| Core | `Echr.Core.Date` | Checked Gregorian calendar arithmetic, P15 4-month cutoff (`2022-02-01`), COVID-19 windows | 18 | — |
| Core | `Echr.Core.Verdict` | 4-valued `Verdict`, `WellFormedFields`, associative `TracedVerdict`, `EvaluativeJudgment`, non-blank guards | 36 | — |
| Core | `Echr.Core.Partial` | Information-order monotonicity (`TriBool.infoLe`, `StatusTag.infoLe`), orthogonal `AuditVerdict` meta-layer | 30 | — |
| Core | `Echr.Core.Authority` | 6-tier ECtHR formation hierarchy (`GC`, `PL_COURT`, `CH`, `AO`, `CM`, `COMM`), Art. 28/30/43/44, P16 Art. 5 & non-ECHR body scope guard | 16 | `NC28` |
| Core | `Echr.Core.Defeasible` | Hohfeldian positions, memoized Dung grounded fixpoint, typed three-stage test, *Merabishvili* Art. 18 | 20 | — |
| P1 | `Echr.Core.Precedent` | Horty directional dimension/reason model + *Chapman* § 70, strict `< t` temporal filter, Art. 5 § 3 Limb-1/Limb-2 split, Authority-gated GC departures, partial-departure & cross-article isolation, vacuity/empty-fact/leave-one-out diagnostics, 22 HUDOC precedents | 23 | `NC30`–`NC34` |
| P2 | `Echr.Core.ReadingInvariance` | Polynomial-time universal quantification over exponential product reading spaces `∏ R(p)`, constructive separation witness, refinement monotonicity, maximal applicable ratio, vacuity fidelity, counterfactual flips | 17 | `NC37`–`NC38` |
| P2 | `Echr.Core.AxisDecisiveness` | Exact per-axis single-flip decisiveness quantification over 4-axis (`2^4 = 16`) reading cubes: involution pairing (`2 * pairCount`), parity (`even`), zero/full `↔` equivalences | 12 | — |
| Core | `Echr.Core.Corpus` | 57-article ECHR/Protocol catalog, textual vs doctrinal cross-refs, 3-way derogability partition (`8` non-derogable / `21` derogable / `28` institutional) | 10 | — |
| C2 | `Echr.Core.DerogationRegister` | 28 canonical CoE Art. 15 derogation episodes across 17 States (1957–2024), exact-day binding intervals, termination kinds, non-derogable & structural-clause flags | 13 | `NC35` |
| C2 | `Echr.Core.Concordance` | 57-article EN–FR authentic text concordance (VCLT Art. 33), Arts. 8–11 closed-aim bilingual parity, 12 doctrinal pairs | 8 | `NC36` |
| M1 | `Echr.Reasoning.JurisdictionAttributionDefeasible` | Arts. 1, 32, 33, 34, 47, 56–58, P16, *Al-Skeini*, *Bosphorus*, *Belilos*, *Silih*/*Janowiec*, *Quark Fishing* | 92 | `NC01`–`NC02`, `NC25`, `NC29` |
| M2 | `Echr.Reasoning.AdmissibilityDefeasible` | Arts. 34–35, 4/6-month rule (*Orhan*), COVID extensions (*Saakashvili*/*Kryuk*/*Hajili*), Protocol 15 vs COVID axis decisiveness, multi-ground completeness & partial-cure persistence, Rule 47 | 88 | `NC03`–`NC05` |
| M3 | `Echr.Reasoning.DerogationAbuseDefeasible` | Arts. 15–18, non-derogable hard core & sequential Art. 15 § 2 self-entrenchment, *Perincek*/*Piermont*, *Merabishvili*/*Demirtas No. 2* | 79 | `NC06`–`NC08`, `NC40` |
| M4 | `Echr.Reasoning.RemediesExecutionDefeasible` | Rule 39, Art. 37 / Rule 43, Art. 41 / Rule 60, Art. 30 / Rule 72, Art. 43, Art. 46 / Rule 61, P16 | 72 | `NC09`–`NC10` |
| M5 | `Echr.Reasoning.Articles2to4Defeasible` | Arts. 2, 3, 4, Protocols 6 & 13 (*McCann*, *Osman*, *Bouyid*, *Gafgen*, *Saadi*, *Ocalan*, *S.M.*) | 61 | `NC11`–`NC13` |
| M6 | `Echr.Reasoning.Article5Defeasible` | Art. 5 §§ 1–5 (*Guzzardi*, *Austin*, *S., V. and A.*, *Brogan*, *Medvedyev*, *Alparslan Altan*), `evalArt5ObjectiveOnly` lock | 62 | `NC14`–`NC15` |
| M7 | `Echr.Reasoning.Articles6and7Defeasible` | Arts. 6 & 7 (*Engel*, *Eskelinen*, *Astradsson*, *Allen*, *Salduz*/*Beuze*, *Scoppola No. 2*, *Kononov*) | 61 | `NC16`–`NC18` |
| M8 | `Echr.Reasoning.Articles8to11Defeasible` | Arts. 8–11 closed-aim asymmetries (*Nolan and K.*), surveillance (*Zakharov*/*BBW*), objective-only & Art. 17 locks | 82 | `NC19`–`NC21`, `NC26` |
| M9 | `Echr.Reasoning.Articles13_14_ProtocolsDefeasible` | Arts. 12–14 & Protocols 1, 4, 7, 12, date-derived `deriveProtocolBinding`, objective-only locks | 87 | `NC22`–`NC24` |
| V2 | `Echr.Reasoning.Composite` & `Echr.Verify` | Vertical A (M3×M6×M2×M4) & Vertical B (M5×M4×M9×M2+M8) composite theorems, stepwise Art. 10 premature-conclusion guard + zero-default JSON CLI verifier | 17 | `NC27` |
| V3 | `Echr.ClaimBundle` | Offline proof-carrying claim bundles (`verify-bundle --stdin`), Unicode blank/paragraphRefs/pinned-source/theorem-allowlist guards & kernel replay | 11 | `NC39` |

## Quick Verification

```bash
cd lean
lake build --wfail
lake exe echr
cd ..
python3 tools/audit_axioms.py --check
python3 tools/run_negative_controls.py --check
python3 tools/build_treaty_registry.py --validate
python3 tools/verify_derogation_register.py --check
python3 tools/verify_treaty_anchors.py --check
python3 tools/build_blueprint.py --check
python3 tools/eval_reading_invariance.py --check
python3 tools/verify_claim_bundles.py --check
python3 tools/integrate_ecthr_judgments.py --check
python3 tools/verify_formalisation.py --check
python3 tools/test_v02_verifier.py
```

## Integration with `lszoszk/ecthr-judgments` (Paragraph-Level Section Labels & 247k Citation Graph)

`tools/integrate_ecthr_judgments.py` connects `lean-echr` to the curated paragraph-level ECtHR corpus created by **Łukasz Szoszkiewicz and Sebastian Marcisz** (Adam Mickiewicz University, Poznań) on Hugging Face ([`lszoszk/ecthr-judgments`](https://huggingface.co/datasets/lszoszk/ecthr-judgments), [HUDOC Researcher](https://lszoszk.github.io/ECHR-Dashboard/), DOI [`10.5281/zenodo.21319703`](https://doi.org/10.5281/zenodo.21319703), pinned commit `2dd50699d6dc3e54c4149ff93a7ef766a7f219ba`, 9 October 2026 snapshot: `20,154` judgments, `3,323,788` paragraph rows, `247,436` paragraph-level citation links):

- **Clean `Circumstances` vs. `Merits` section labels & independent blindness cross-audit:** `918/918` (`100%`) Track 1B blind evaluation judgments match the upstream corpus (`918/918` carry clean `Circumstances`/`Facts`/`Subject Matter` sections). Cross-checking all `918` blind facts-only packets against `lszoszk/ecthr-judgments`'s independent `main_judgment` numbered paragraphs confirms **`0/918` Merits, Operative part, Admissibility, or Just Satisfaction leakage** (the `17`-case / `26`-row substring echo consists solely of verbatim domestic-court/press quotations reproduced in both `Circumstances` and `Merits`). `--extract-circumstances <HUDOC_ID>` provides a clean, zero-heuristic facts extractor for future runs.
- **247,436-link paragraph-level citation graph (`results/ecthr_judgments_integration.json`):** `22/22` (`100%`) Lean 4 `Echr.Core.Precedent` canonical seeds match upstream and receive **`7,470` incoming paragraph-level citation edges from `4,802` judgments** (`1,667` direct edges from `761/918` Track 1B cases + `6,178` internal edges within the 918-case cohort; `10/10` pairwise Grand Chamber departure-chain links verified with exact citing `§` numbers).
- **Blind Lean precedent vs. actual ECtHR citation alignment:** Even though the blind facts extractor never saw citations or Merits text, across **all judgment sections** **`145/155` (`93.5%`)** Mode A constrained judgments cite a Lean seed and **`102/155` (`65.8%`)** cite the **exact Lean-derived supporting seed**, where outcome alignment reaches **`93/102` (`91.2%`)** vs. `41/53` (`77.4%`) when uncited (**`+13.82pp`**); restricting strictly to **`Merits`-section citations** yields **`92/101` (`91.1%`)** vs. `42/54` (`77.8%`) (**`+13.31pp`**). In Mode B (`145` constrained), **`75/145` (`51.7%`)** cite an exact Lean-derived supporting precedent (seed or `< t` chronological) across the judgment, achieving **`69/75` (`92.0%`)** alignment vs. `51/70` (`72.9%`) otherwise (**`+19.14pp`**; **`Merits`-only:** `67/73` [`91.8%`] vs. `53/72` [`73.6%`], **`+18.17pp`**). Upstream citation links record syntactic citation occurrences with paragraph numbers rather than semantic citation polarity (`applied` / `distinguished` / `party_submission`), documented explicitly via `citationFunctionCaveat` alongside the deterministic `classify_citation_context` helper in `tools/integrate_ecthr_judgments.py`.
- **License boundary (`CC BY-NC-SA 4.0`):** Because `lszoszk/ecthr-judgments` curation is licensed under CC BY-NC-SA 4.0 while `lean-echr` uses Apache-2.0 / CC-BY-4.0, no raw upstream judgment text or Parquet rows are redistributed in this repository; `--fetch` downloads the pinned SHA-256-verified shards directly from Hugging Face at runtime, and `results/ecthr_judgments_integration.json` commits only aggregate counts, HUDOC IDs, and paragraph `§` numbers.

For step-by-step instructions and artifact details, see [REPRODUCE.md](REPRODUCE.md). For an explicit boundary between what the Lean 4 kernel proves, what deterministic software checks, and what remains outside formal proof, see [WHAT_LEAN_PROVES.md](WHAT_LEAN_PROVES.md) and the machine-readable project manifest [formalisation.json](formalisation.json).

## Repository Layout

```text
lean-echr/
├── .github/workflows/ci.yml           # Full Lean 4 + axiom + NC + EN-FR treaty-text + Art. 15 register + ReadingInvariance + ClaimBundles + Blueprint + v0.5.0 verifier CI
├── archive/track1b/                   # Frozen superseded Track 1B pre-registration iteration scripts (pilot50..scale_v3_3)
├── data/
│   ├── corpus/                        # Official Council of Europe EN/FR/TR texts, Art. 15 snapshots + SHA-256 provenance
│   ├── art15_derogation_register.json # Curated register of 28 CoE Art. 15 derogation episodes across 17 States (1957-2024)
│   ├── hudoc_complete_catalog.json.gz # Exhaustive 83,089-record official HUDOC catalog (6-tier originatingbody, 1955-2026)
│   ├── treaty_registry.json           # 46 active CoE States + Russia treaty status & verified dates
│   └── demo_verifier_dossier.json     # End-to-end Layer 1 + Layer 2 verifier demonstration dossier
├── lean/                              # Lean 4.36.0 library (Echr/Core, Echr/Reasoning, Echr/Verify, NegativeControls)
├── results/                           # Committed zero-drift JSON audit, Blueprint & manifest artifacts
├── tools/                             # Verifier CLI, HUDOC/treaty/register checkers & independent --check CI scripts
├── formalisation.json                 # Machine-readable project metadata & pinned source SHA-256 manifest
├── WHAT_LEAN_PROVES.md                # Explicit scope boundary: kernel proofs vs deterministic checks vs judicial judgment
├── CITATION.cff
├── LICENSE                            # Apache License 2.0 (Lean 4 & tools code)
├── LICENSE-DATA                       # CC BY 4.0 (curated datasets, benchmarks & docs)
├── NOTICE                             # Mandatory Apache 2.0 Section 4(d) attribution notice
├── README.md
└── REPRODUCE.md
```

## License, Attribution, and Acknowledgments

- **Software & Lean 4 formalizations (`lean/`, `tools/`):** Licensed under the **[Apache License, Version 2.0](LICENSE)**. Redistributions and derivative works must retain the attribution notices in **[NOTICE](NOTICE)** pursuant to Section 4(d).
- **Curated datasets, treaty/reservation registries, golden vectors & documentation (`data/`, `results/`, `*.md`):** Licensed under **[Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-DATA)** — any public distribution, interface, dataset, or research work using or adapting these materials must give visible attribution (`CITATION.cff`) and indicate if changes were made. Official Council of Europe treaty texts and HUDOC case-law metadata remain the property of the Council of Europe and are cited for academic and research verification purposes.

### Acknowledgments & External Dataset Citation (`lszoszk/ecthr-judgments`)

We gratefully thank **Łukasz Szoszkiewicz** and **Sebastian Marcisz** (Adam Mickiewicz University, Poznań) for curating and openly sharing the [`lszoszk/ecthr-judgments`](https://huggingface.co/datasets/lszoszk/ecthr-judgments) dataset (*HUDOC Researcher*).

Specifically, the empirical cross-audit and optional extraction pipeline in `tools/integrate_ecthr_judgments.py` and `results/ecthr_judgments_integration.json` drew on three curated components of `lszoszk/ecthr-judgments` (pinned commit `2dd50699d6dc3e54c4149ff93a7ef766a7f219ba`, CC BY-NC-SA 4.0, fetched directly from Hugging Face at runtime with zero raw-text redistribution):

1. **Paragraph-level section and role annotations (`paragraphs`):** `section` labels (`Circumstances`, `Facts`, `Subject Matter`, `Merits`, `Operative part`, `Admissibility`, `Just Satisfaction`), `numbering_block`, and `row_role` tags used for the independent `0/918` blindness leakage cross-audit and the `--extract-circumstances` facts-only extractor.
2. **Paragraph-level citation graph (`citations`):** the `247,436` resolved citation links (`citing_case_id`, `cited_case_id`, `citing_para_idx`, `citing_paragraph_number`, `method`) used to verify `7,470` incoming citations to our `22` Lean `Precedent.lean` seeds, `10/10` Grand Chamber departure-chain lineage links, and full-judgment vs. `Merits`-only precedent citation alignment.
3. **Normalized judgment metadata (`judgments`):** `case_id`, `judgment_date`, `originating_body`, and `articles` used for corpus coverage (`918/918` Track 1B cases, `22/22` Lean seeds) and chronological graph validation.

**Upstream citation:**

> Szoszkiewicz, Ł., & Marcisz, S. (2026). *HUDOC Researcher — ECtHR case-law search and RAG* [Computer software and dataset: `lszoszk/ecthr-judgments`]. Zenodo. https://doi.org/10.5281/zenodo.21319703 · https://huggingface.co/datasets/lszoszk/ecthr-judgments · https://lszoszk.github.io/ECHR-Dashboard/

### Acknowledgments & External Dataset Citation (`sxu/SV-ECHR`)

We gratefully thank **Shanshan Xu, Santosh T.Y.S.S., Oana Ichim, Barbara Plank, and Matthias Grabmair** for releasing the [`sxu/SV-ECHR`](https://huggingface.co/datasets/sxu/SV-ECHR) judicial split-vote dataset (pinned commit `f08bc241c3c733b5a1971d8ca7a9002c4a3ef64f`; zero raw judgment text redistributed — only pinned SHA-256 CSV vote counts are read at build time by `tools/eval_coverage_and_votes.py` to cross-check Article 10 judicial split-vote rates against Lean `ReadingInvariance` categories in `results/coverage_and_votes_eval.json`).

**Upstream citation:**

> Xu, S., Santosh, T.Y.S.S., Ichim, O., Plank, B., & Grabmair, M. (2024). *Through the Lens of Split Vote: Exploring Disagreement, Difficulty and Calibration in Legal Case Outcome Classification*. In *Proceedings of the 62nd Annual Meeting of the Association for Computational Linguistics (ACL 2024)*, pp. 217–234. https://doi.org/10.18653/v1/2024.acl-long.13 · https://huggingface.co/datasets/sxu/SV-ECHR

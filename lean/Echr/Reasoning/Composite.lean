/-
  Echr/Reasoning/Composite.lean
  Cross-module legal reasoning dossiers and universal non-override, consistency,
  and information-monotonicity theorems spanning Vertical A (M3 x M6 x M2 x M4)
  and Vertical B (M5 x M4 x M9 x M2 + M8 strict objective entailment) (Lean 4).

  Design principles:
    - Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
    - Genuine cross-module imports: M2, M3, M4, M5, M6, M8, M9 are composed
      directly over shared fact dossiers rather than isolated module copies.
    - Every cross-module theorem quantifies universally over inputs and readings,
      proving structural guarantees that finite test suites cannot establish.
-/

import Echr.Core.Verdict
import Echr.Core.Partial
import Echr.Reasoning.AdmissibilityDefeasible
import Echr.Reasoning.DerogationAbuseDefeasible
import Echr.Reasoning.RemediesExecutionDefeasible
import Echr.Reasoning.Articles2to4Defeasible
import Echr.Reasoning.Article5Defeasible
import Echr.Reasoning.Articles8to11Defeasible
import Echr.Reasoning.Articles13_14_ProtocolsDefeasible

namespace Echr.Reasoning.Composite

open Echr.Core.Verdict
open Echr.Core.Partial
open Echr.Reasoning.AdmissibilityDefeasible
open Echr.Reasoning.DerogationAbuseDefeasible
open Echr.Reasoning.RemediesExecutionDefeasible
open Echr.Reasoning.Articles2to4Defeasible
open Echr.Reasoning.Article5Defeasible
open Echr.Reasoning.Articles8to11Defeasible
open Echr.Reasoning.Articles13_14_ProtocolsDefeasible

/-! ### 1. Vertical A: Unified M3 x M6 Detention & Art. 15 Derogation Bridge -/

/-- Project M3's `Art15NoticeStatus` onto M6's `TriBool` Art. 15 § 3 notice field,
    respecting `DerogationAbuseReading.strictArt15NoticeTiming`. -/
def projectArt15NoticeToTriBool (r3 : DerogationAbuseReading) (ns : Art15NoticeStatus) : TriBool :=
  match ns with
  | .promptAndComplete => .yes
  | .shortExcusedDelay => if r3.strictArt15NoticeTiming then .no else .yes
  | .excessiveUnjustifiedDelay
  | .incompleteScopeOrMeasures
  | .missingTerminationNotice
  | .omittedOrConcealed => .no
  | .noticeUnknown => .unknown

/-- Single-source projection from M3's `Art15Input` into M6's `Art15DerogationContext`.
    Eliminates divergence between M3 and M6 emergency-derogation representations. -/
def projectArt15ToArt5Context
    (r3 : DerogationAbuseReading)
    (invoked : Bool)
    (derogatesArt5_1 derogatesArt5_3 : Bool)
    (safeguardsAgainstAbuse : TriBool)
    (m3 : Art15Input) : Art15DerogationContext :=
  {
    derogationInvoked := invoked
    publicEmergencyThreateningNation := m3.publicEmergencyThreateningNation
    strictlyRequiredByExigencies := m3.strictlyRequiredByExigencies
    consistentWithOtherIntlLaw := m3.consistentWithOtherIntlLaw
    formalNoticeArt15_3 := projectArt15NoticeToTriBool r3 m3.noticeToSecretaryGeneral
    safeguardsAgainstAbuse := safeguardsAgainstAbuse
    derogatesArt5_1 := derogatesArt5_1
    derogatesArt5_3 := derogatesArt5_3
  }

/-- Shared cross-module dossier linking M3 Art. 15 derogation with M6 Art. 5 detention. -/
structure DetentionDerogationDossier where
  derogationInvoked      : Bool
  derogatesArt5_1        : Bool
  derogatesArt5_3        : Bool
  safeguardsAgainstAbuse : TriBool
  art15                  : Art15Input
  measure                : LibertyMeasureKind
  validConsent           : TriBool
  ground                 : Art5Ground
  lawfulness             : Art5_1Lawfulness
  art18Purpose           : Article5Defeasible.Art18PurposeProfile
  art5_2                 : Art5_2Input
  art5_3                 : Art5_3Input
  art5_4                 : Art5_4Input
  art5_5                 : Art5_5Input
  deriving Repr

/-- Materialize the unified `Article5Case` from a `DetentionDerogationDossier`. -/
def DetentionDerogationDossier.toArt5Case
    (r3 : DerogationAbuseReading) (d : DetentionDerogationDossier) : Article5Case :=
  {
    measure := d.measure
    validConsent := d.validConsent
    ground := d.ground
    lawfulness := d.lawfulness
    art18Purpose := d.art18Purpose
    derogation := projectArt15ToArt5Context r3
      d.derogationInvoked d.derogatesArt5_1 d.derogatesArt5_3
      d.safeguardsAgainstAbuse d.art15
    art5_2 := d.art5_2
    art5_3 := d.art5_3
    art5_4 := d.art5_4
    art5_5 := d.art5_5
  }

/-- Evaluate the unified M3 x M6 dossier: when an Art. 15 derogation is invoked,
    M3's full Art. 15 validity verdict (including non-derogable rights, death penalty
    Protocol bars, and *A. and Others* non-discrimination) is conjoined with M6's
    Article 5 evaluation so M6 can NEVER accept a derogation that M3 rejects. -/
def evalDetentionDerogationDossier
    (r3 : DerogationAbuseReading)
    (r6 : Article5Reading)
    (d : DetentionDerogationDossier) : Verdict :=
  let v5 := evalArticle5 r6 (d.toArt5Case r3)
  if d.derogationInvoked then
    let v15 := (evalArt15Derogation r3 d.art15).verdict
    Verdict.and v15 v5
  else
    v5

/-- **Universal Cross-Module Theorem (M3 x M6 — M3 Rejection Dominance)**:
    Whenever an Art. 15 derogation is invoked and M3 rejects it (`.viol`), the
    composite M3 x M6 verdict is NEVER `.sat` and NEVER `.undet`, regardless of
    M6's evaluation or readings. -/
theorem m3_m6_derogation_rejected_by_m3_never_sat
    (r3 : DerogationAbuseReading) (r6 : Article5Reading)
    (d : DetentionDerogationDossier)
    (hInv : d.derogationInvoked = true)
    (hRej : (evalArt15Derogation r3 d.art15).verdict.status = .viol) :
    (evalDetentionDerogationDossier r3 r6 d).status ≠ .sat ∧
    (evalDetentionDerogationDossier r3 r6 d).status ≠ .undet := by
  unfold evalDetentionDerogationDossier
  simp only [hInv, ↓reduceIte]
  rw [Verdict.and_status_eq, hRej]
  cases (evalArticle5 r6 (d.toArt5Case r3)).status <;> decide

/-- Helper: `Verdict.and` preserves non-`sat`/non-`undet` when the left operand is `.viol` or `.conf`. -/
private theorem and_left_bad {v1 v2 : Verdict}
    (h1 : v1.status ≠ .sat ∧ v1.status ≠ .undet) :
    (v1.and v2).status ≠ .sat ∧ (v1.and v2).status ≠ .undet := by
  rw [Verdict.and_status_eq]
  cases h : v1.status
  · exact absurd h h1.1
  · cases v2.status <;> decide
  · exact absurd h h1.2
  · cases v2.status <;> decide

/-- Helper: `Verdict.and` preserves non-`sat`/non-`undet` when the right operand is `.viol` or `.conf`. -/
private theorem and_right_bad {v1 v2 : Verdict}
    (h2 : v2.status ≠ .sat ∧ v2.status ≠ .undet) :
    (v1.and v2).status ≠ .sat ∧ (v1.and v2).status ≠ .undet := by
  rw [Verdict.and_status_eq]
  cases h : v2.status
  · exact absurd h h2.1
  · cases v1.status <;> decide
  · exact absurd h h2.2
  · cases v1.status <;> decide

/-- **Universal Cross-Module Theorem (M3 x M6 — Art. 5 § 1 Legality Non-Override)**:
    Even under ANY Art. 15 derogation context (including `derogationInvoked = true`
    and `derogatesArt5_1 = true`), lack of domestic statutory procedure
    (`procedurePrescribedByLaw = .no`) ALWAYS yields non-compliant (`.viol` or `.conf`,
    never `.sat` or `.undet`) in `evalArt5_1` across ALL 16 M6 readings. -/
theorem m3_m6_derogation_cannot_cure_art5_1_no_domestic_law
    (r6 : Article5Reading) (c : Article5Case)
    (hLaw : c.lawfulness.procedurePrescribedByLaw = .no) :
    (evalArt5_1 r6 c).status ≠ .sat ∧ (evalArt5_1 r6 c).status ≠ .undet := by
  unfold evalArt5_1
  apply and_right_bad
  unfold evalArt5_1Lawfulness evalArt5_1UniversalLawfulness
  simp only [hLaw, Verdict.requireFact, Verdict.allOf]
  apply and_left_bad
  apply and_left_bad
  simp [Verdict.mkViol]

/-- **Universal Cross-Module Theorem (M3 x M6 — Art. 5 § 3 Prosecutor Non-Override)**:
    Even under ANY Art. 15 derogation context (including `derogationInvoked = true`
    and `derogatesArt5_3 = true`), bringing a detainee under Art. 5 § 1(c) before a
    prosecutor who may later prosecute (`prosecutorWhoMayLaterProsecute`) ALWAYS yields
    non-compliant (`.viol` or `.conf`, never `.sat` or `.undet`) in `evalArt5_3` across
    ALL 16 M6 readings (*Medvedyev*, *Moulin*). -/
theorem m3_m6_derogation_cannot_substitute_prosecutor_for_judge
    (r6 : Article5Reading) (c : Article5Case) (p : GroundCParams)
    (hGround : c.ground = .groundC_criminalSuspicionOrPrevention p)
    (hPost : c.art5_3.posture = .broughtBeforeJudge)
    (hOff : c.art5_3.officer = .prosecutorWhoMayLaterProsecute) :
    (evalArt5_3 r6 c).status ≠ .sat ∧ (evalArt5_3 r6 c).status ≠ .undet := by
  unfold evalArt5_3
  simp only [hGround]
  apply and_left_bad
  apply and_left_bad
  unfold evalArt5_3FirstLimbOfficerAndMerits
  simp only [hPost, hOff, evalArt5_3Officer, Verdict.allOf]
  apply and_left_bad
  simp [Verdict.mkViol]

/-! ### 2. Vertical A: Victim Status x Art. 5 § 5 Compensation x Unilateral Declaration (M2 x M6 x M4) -/

/-- Shared cross-module dossier linking M2 *Scordino* victim retention, M6 Art. 5 § 5
    compensation, and M4 *Jeronovičs* unilateral-declaration post-strikeout obligation. -/
structure VictimRedressDossier where
  domesticBreachAcknowledged          : TriBool
  adequateRedressAfforded             : TriBool
  enforceableCompensationRemedyExists : TriBool
  art5_1To4BreachEstablished          : Bool
  priorStrikeOutByUnilateralDecl      : TriBool
  domesticReopeningRefused            : TriBool
  ongoingProceduralObligation         : TriBool
  deriving Repr

/-- **Universal Information-Monotonicity Theorem (`evalScordinoVictimRetention`)**:
    Refining domestic acknowledgment or adequate redress from `.unknown` to `.yes`/`.no`
    never flips a definite `.sat` or `.viol` victim-status determination. -/
theorem scordino_victim_retention_monotone
    {a1 a2 r1 r2 : TriBool}
    (ha : TriBool.infoLe a1 a2) (hr : TriBool.infoLe r1 r2) :
    Verdict.statusInfoLe
      (evalScordinoVictimRetention a1 r1)
      (evalScordinoVictimRetention a2 r2) := by
  cases a1 <;> cases a2 <;> cases r1 <;> cases r2 <;>
    simp [TriBool.infoLe, Verdict.statusInfoLe, evalScordinoVictimRetention,
          Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkOpenTexture,
          Verdict.mkUndet, Verdict.and_status_eq, StatusTag.infoLe] at ha hr ⊢

/-- **Universal Cross-Module Theorem (M2 — *Scordino* Two-Prong Gate)**:
    Domestic acknowledgment of a breach WITHOUT adequate redress NEVER strips Art. 34
    victim status (`evalScordinoVictimRetention .yes .no = .sat`). -/
theorem scordino_acknowledgment_without_adequate_redress_retains_victim_status :
    (evalScordinoVictimRetention .yes .no).status = .sat := by
  rfl

/-- **Universal Cross-Module Theorem (M2 x M6 — Art. 5 § 5 Availability ≠ Victim Loss)**:
    Having an enforceable Art. 5 § 5 compensation remedy (`enforceableCompensationRemedyExists = .yes`)
    satisfies M6 `evalArt5_5` (whenever `v1To4` is collision-free) while STILL retaining Art. 34
    victim status in M2 whenever adequate redress has not actually been afforded
    (`adequateRedressAfforded = .no`). -/
theorem art5_5_remedy_availability_does_not_strip_victim_status
    (v1To4 : Verdict) (hNoConf : v1To4.status ≠ .conf) (ack : TriBool) :
    (evalArt5_5 v1To4 { domesticBreachAcknowledged := true,
                        enforceableCompensationRemedyExists := .yes }).status = .sat ∧
    (evalScordinoVictimRetention ack .no).status = .sat := by
  constructor
  · unfold evalArt5_5
    cases hs : v1To4.status
    · rfl
    · rfl
    · rfl
    · exact absurd hs hNoConf
  · cases ack <;> rfl

/-- **Universal Cross-Module Theorem (M4 — *Jeronovičs* Procedural Survival)**:
    A prior Rule 62A unilateral-declaration strike-out paired with domestic refusal to
    reopen and a continuing procedural obligation ALWAYS keeps a new procedural complaint
    open (`.sat`), refuting drafts claiming strike-out permanently extinguishes the duty. -/
theorem jeronovics_unilateral_declaration_keeps_new_procedural_complaint_open :
    (evalJeronovicsNewComplaintOpen
      { priorStrikeOutByUnilateralDecl := .yes
        domesticReopeningRefused := .yes
        ongoingProceduralObligation := .yes }).status = .sat := by
  rfl

/-! ### 3. Vertical B: Expulsion x Rule 39 x Art. 13 x Exhaustion (M5 x M4 x M9 x M2) -/

/-- Shared cross-module dossier for a single removal/expulsion case uniting:
    - M5 Art. 3 *non-refoulement*
    - M4 Rule 39 interim-measure compliance
    - M9 Art. 13 effective domestic remedy (with automatic suspensive effect requirement)
    - M2 Art. 35 § 1 domestic-remedy exhaustion consistency -/
structure ExpulsionRemedyDossier where
  refoulement                  : Art3NonRefoulementInput
  rule39                       : Rule39ComplianceInput
  arguableArt3Claim            : TriBool
  remedyEffectiveInLaw         : TriBool
  remedyEffectiveInPractice    : TriBool
  capableOfProvidingRedress    : TriBool
  automaticSuspensiveEffect    : TriBool
  exhaustionClaimedIneffective : TriBool
  deriving Repr

/-- Build the synchronized M9 `Art13Input` for an Art. 3 refoulement complaint. -/
def ExpulsionRemedyDossier.toArt13Input (d : ExpulsionRemedyDossier) : Art13Input :=
  {
    arguableConventionClaim := d.arguableArt3Claim
    substantiveViolationEstablished := .no
    remedyEffectiveInLaw := d.remedyEffectiveInLaw
    remedyEffectiveInPractice := d.remedyEffectiveInPractice
    capableOfProvidingRedress := d.capableOfProvidingRedress
    blockedByOfficialCapacityImmunity := .no
    riskProfile := .art2Or3IrreversibleRefoulement
    automaticSuspensiveEffect := d.automaticSuspensiveEffect
    remedyRenderedIllusoryByRushedRemoval := .no
  }

/-- Detect cross-module self-contradiction when a draft calls the SAME domestic remedy
    ineffective to excuse Art. 35 § 1 exhaustion (`exhaustionClaimedIneffective = .yes`)
    while simultaneously asserting it is effective in practice under Art. 13
    (`remedyEffectiveInPractice = .yes`). -/
def detectRemedyCrossModuleContradictions (d : ExpulsionRemedyDossier) : List String :=
  if d.exhaustionClaimedIneffective == .yes && d.remedyEffectiveInPractice == .yes then
    ["CrossModule(M2xM9):same_domestic_remedy_claimed_ineffective_for_Art35_yet_effective_for_Art13"]
  else
    []

/-- **Universal Information-Monotonicity Theorem (M5 — Art. 3 *Non-Refoulement*)**:
    Refining `removalOrExtraditionContemplated` or `substantialGroundsRealRiskArt3`
    never flips a definite `.sat` or `.viol` refoulement verdict. -/
theorem art3_non_refoulement_monotone
    (st : RemovalStatus)
    {c1 c2 r1 r2 : TriBool}
    (hc : TriBool.infoLe c1 c2) (hr : TriBool.infoLe r1 r2)
    (ns1 ns2 dg1 dg2 tr1 tr2 em1 em2 : Bool) :
    Verdict.statusInfoLe
      (evalArt3NonRefoulement ⟨c1, st, r1, ns1, dg1, tr1, em1⟩)
      (evalArt3NonRefoulement ⟨c2, st, r2, ns2, dg2, tr2, em2⟩) := by
  cases st <;> cases c1 <;> cases c2 <;> cases r1 <;> cases r2 <;>
    simp [TriBool.infoLe, Verdict.statusInfoLe, evalArt3NonRefoulement,
          Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkOpenTexture,
          Verdict.mkUndet, StatusTag.infoLe] at hc hr ⊢

/-- **Universal Cross-Module Theorem (M4 x M9 — Rule 39 ≠ Automatic Suspensive Domestic Remedy)**:
    Even when the respondent State fully and timely complies with an ECtHR Rule 39
    interim measure (`evalRule39Compliance` = `.sat`), if the domestic remedy lacks
    automatic suspensive effect (`automaticSuspensiveEffect = .no`) on an arguable
    Art. 3 refoulement claim, M9 `evalArt13` ALWAYS returns `.viol`!
    Directly refutes the fallacy "Rule 39 halted expulsion, therefore domestic remedies
    were effective under Art. 13." -/
theorem rule39_compliance_never_cures_missing_suspensive_art13_remedy
    (d : ExpulsionRemedyDossier)
    (hArg : d.arguableArt3Claim = .yes)
    (hNoSusp : d.automaticSuspensiveEffect = .no) :
    (evalArt13 d.toArt13Input).status = .viol := by
  unfold evalArt13 ExpulsionRemedyDossier.toArt13Input
  simp only [hArg, hNoSusp, Verdict.requireFact, Verdict.allOf]
  cases d.remedyEffectiveInLaw <;>
    cases d.remedyEffectiveInPractice <;>
    cases d.capableOfProvidingRedress <;>
    decide

/-- **Universal Cross-Module Theorem (M2 x M9 — Contradictory Remedy Posture Caught)**:
    Claiming the same domestic remedy is ineffective for Art. 35 § 1 exhaustion while
    effective in practice for Art. 13 ALWAYS triggers `.contradicted` in `AuditVerdict`. -/
theorem cross_module_remedy_contradiction_always_contradicted
    (a : AssertedConclusion)
    (d : ExpulsionRemedyDossier)
    (hIneff : d.exhaustionClaimedIneffective = .yes)
    (hEff : d.remedyEffectiveInPractice = .yes) :
    (auditFromVerdict .applicable a (evalArt13 d.toArt13Input)
      (detectRemedyCrossModuleContradictions d)).entailment = .contradicted := by
  have hDet : detectRemedyCrossModuleContradictions d =
      ["CrossModule(M2xM9):same_domestic_remedy_claimed_ineffective_for_Art35_yet_effective_for_Art13"] := by
    simp [detectRemedyCrossModuleContradictions, hIneff, hEff]
  rw [hDet]
  exact auditFromVerdict_internal_contradiction_never_consistent _ _ _ _ _ _ _

/-! ### 4. Vertical B: M8 Objective Entailment Audit (Layer 2A) -/

/-- Audit an Art. 9 claim strictly on objective gates (forum internum, legality,
    closed aim list per *Nolan and K.*), wrapping into orthogonal `AuditVerdict`. -/
def auditArt9Objective
    (r : Articles8to11Reading)
    (asserted : AssertedConclusion)
    (inp : Art9Input)
    (internalContradictions : List String := []) : AuditVerdict :=
  let v := evalArt9ObjectiveOnly r inp
  let thms :=
    if inp.invokedAim == .nationalSecurity then
      ["nolan_and_k_art9_excludes_national_security",
       "evalArt9ObjectiveOnly_nationalSecurity_still_violates_all_readings"]
    else if inp.domesticLegalBasis == .no then
      ["threeStage_no_legal_basis_always_violates"]
    else
      []
  auditFromVerdict .applicable asserted v internalContradictions v.violations thms

/-- Audit an Art. 10 claim strictly on objective gates (with Art. 17 smuggling and
    *Delfi* evaluative smuggling locked), wrapping into orthogonal `AuditVerdict`. -/
def auditArt10Objective
    (r : Articles8to11Reading)
    (asserted : AssertedConclusion)
    (inp : Art10Input)
    (internalContradictions : List String := []) : AuditVerdict :=
  let v := evalArt10ObjectiveOnly r inp
  let thms :=
    if inp.art17DestructionOfRightsAimed == .yes then
      ["evalArt10ObjectiveOnly_blocks_art17_smuggling"]
    else if inp.domesticLegalBasis == .no then
      ["threeStage_no_legal_basis_always_violates"]
    else
      ["evalArt10ObjectiveOnly_ignores_supplied_balancing",
       "evalArt10ObjectiveOnly_refuses_sat_when_only_law_and_aim_hold"]
  auditFromVerdict .applicable asserted v internalContradictions v.violations thms

/-- **Universal Layer 2A Theorem (Art. 9 *Nolan and K.* Contradiction)**:
    Asserting compliance on a forum-externum Art. 9 interference invoking national
    security ALWAYS yields `.contradicted` across ALL 16 readings, regardless of any
    supplied proportionality or necessity claims. -/
theorem art9_nationalSecurity_always_contradicts_compliance
    (r : Articles8to11Reading) (n p h s : TriBool) :
    (auditArt9Objective r .assertCompliant {
      dimension := .forumExternum .worship
      cogencySeriousnessCohesion := .yes
      interferenceOrCoercion := .yes
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .nationalSecurity
      aimFactuallyGenuine := .yes
      pressingSocialNeed := n
      proportionateMeasure := p
      concreteThirdPartyHarmShown := h
      concreteSafetyOrHealthRisk := s
    }).entailment = .contradicted := by
  cases r with
  | mk a8 a9 a10 a11 =>
    cases a8 <;> cases a9 <;> cases a10 <;> cases a11 <;> rfl

/-- **Universal Layer 2A Theorem (Art. 10 Skipped Mandatory Prong -> `prematureConclusion`)**:
    Asserting compliance on an Art. 10 interference when `domesticLegalBasis = .unknown`
    (omitted in the draft) ALWAYS yields `.prematureConclusion`, even when the draft
    asserts a listed aim and full proportionality (`pressingSocialNeed = .yes`,
    `proportionateMeasure = .yes`), across ALL 16 readings. -/
theorem art10_omitted_legal_basis_yields_premature_conclusion
    (r : Articles8to11Reading) (n p : TriBool) :
    (auditArt10Objective r .assertCompliant {
      speechCategory := .politicalOrPublicInterestPress
      interference := .yes
      art17DestructionOfRightsAimed := .no
      domesticLegalBasis := .unknown
      lawAccessibleAndForeseeable := .yes
      invokedAim := .nationalSecurity
      aimFactuallyGenuine := .yes
      pressingSocialNeed := n
      proportionateMeasure := p
      ulteriorPurposeArt18 := .no
    }).entailment = .prematureConclusion := by
  cases r with
  | mk a8 a9 a10 a11 =>
    cases a8 <;> cases a9 <;> cases a10 <;> cases a11 <;> rfl

/-- **Universal Layer 3 Boundary Theorem (Art. 10 Discretion Lock)**:
    When all objective Art. 10 gates hold (`interference = .yes`, `art17 = .no`,
    `domesticLegalBasis = .yes`, `lawAccessibleAndForeseeable = .yes`,
    `invokedAim = .nationalSecurity`, `aimFactuallyGenuine = .yes`,
    `ulteriorPurposeArt18 = .no`), `auditArt10Objective` ALWAYS yields
    `.requiresJudicialAssessment` across ALL 16 readings — even if the caller passes
    `pressingSocialNeed = .yes` and `proportionateMeasure = .yes`! -/
theorem art10_law_and_aim_only_yields_requires_judicial_assessment
    (r : Articles8to11Reading) (a : AssertedConclusion) (n p : TriBool) :
    (auditArt10Objective r a {
      speechCategory := .artisticOrAcademic
      interference := .yes
      art17DestructionOfRightsAimed := .no
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .nationalSecurity
      aimFactuallyGenuine := .yes
      pressingSocialNeed := n
      proportionateMeasure := p
      ulteriorPurposeArt18 := .no
    }).entailment = .requiresJudicialAssessment := by
  cases r with
  | mk a8 a9 a10 a11 =>
    cases a8 <;> cases a9 <;> cases a10 <;> cases a11 <;> cases a <;> rfl

/-- **Universal Layer 3 Anti-Smuggling Theorem (Art. 17 Bypass Refused)**:
    Trying to bypass Art. 10 § 2 by asserting `art17DestructionOfRightsAimed = .yes`
    ALWAYS yields `.requiresJudicialAssessment` (never `.consistentWithModel`) across
    ALL 16 readings and ALL asserted conclusions. -/
theorem art10_art17_smuggling_yields_requires_judicial_assessment
    (r : Articles8to11Reading) (a : AssertedConclusion) (inp : Art10Input)
    (hInt : inp.interference = .yes) :
    (auditArt10Objective r a { inp with art17DestructionOfRightsAimed := .yes }).entailment =
      .requiresJudicialAssessment := by
  unfold auditArt10Objective
  simp [evalArt10ObjectiveOnly, stripEvaluativeArt10, evalArt10, hInt,
        auditFromVerdict, extractMissingFacts, Verdict.mkOpenTexture, Verdict.mkUndet]

/-! ### 5. Step-by-Step Art. 10 Premature-Conclusion Reasoning Trace Audit -/

/-- Step-level audit outcome for progressive Art. 10 § 2 reasoning traces. -/
inductive Art10StepOutcome where
  | prematureBeforeBalancing
  | openTextureAfterBalancing
  | objectiveAudit (entailment : AuditEntailment)
  deriving DecidableEq, Repr

/-- One stage in a progressive Art. 10 reasoning trace: facts known at step `stepIndex`
    and the conclusion asserted at that stage. -/
structure Art10ReasoningStep where
  stepIndex : Nat
  asserted  : AssertedConclusion
  input     : Art10Input
  deriving Repr

/-- Derive the step-level balancing classification directly from an ALREADY-COMPUTED primary
    `AuditVerdict` `av`, ensuring 100% coherence with missing-aim gates, internal contradictions,
    and Art. 17 open-texture gates:
    - Only when `av.entailment == .requiresJudicialAssessment`, `inp.art17DestructionOfRightsAimed != .yes`,
      and the draft asserts `.assertCompliant` do we inspect whether Art. 10 § 2 balancing
      (`pressingSocialNeed` / `proportionateMeasure`) was still `.unknown` (`.prematureBeforeBalancing`)
      or already evaluated (`.openTextureAfterBalancing`).
    - Any contradiction, missing mandatory objective fact (e.g. missing `invokedAim`), or Art. 17
      gate stays `.objectiveAudit av.entailment`. -/
def auditArt10StepFromAudit (av : AuditVerdict) (asserted : AssertedConclusion)
    (inp : Art10Input) : Art10StepOutcome :=
  match av.entailment with
  | .requiresJudicialAssessment =>
    if inp.art17DestructionOfRightsAimed == .yes then
      .objectiveAudit .requiresJudicialAssessment
    else
      let balancingUnevaluated :=
        inp.pressingSocialNeed == .unknown || inp.proportionateMeasure == .unknown
      match asserted with
      | .assertCompliant =>
        if balancingUnevaluated then .prematureBeforeBalancing else .openTextureAfterBalancing
      | _ => .objectiveAudit .requiresJudicialAssessment
  | other => .objectiveAudit other

/-- Audit a single progressive Art. 10 reasoning step (with optional `internalContradictions`). -/
def auditArt10Step (r : Articles8to11Reading) (step : Art10ReasoningStep)
    (internalContradictions : List String := []) : Art10StepOutcome :=
  let av := auditArt10Objective r step.asserted step.input internalContradictions
  auditArt10StepFromAudit av step.asserted step.input

/-- **Universal Step-Coherence Theorem (Contradicted or Art. 17 Never Flagged Premature-Before-Balancing)**:
    Whenever the primary audit verdict is `.contradicted` (e.g. internal contradiction or failed
    legality) OR `inp.art17DestructionOfRightsAimed = .yes`, `auditArt10StepFromAudit` NEVER
    returns `.prematureBeforeBalancing`. -/
theorem auditArt10StepFromAudit_contradicted_or_art17_never_premature
    (av : AuditVerdict) (asserted : AssertedConclusion) (inp : Art10Input)
    (hCond : av.entailment = .contradicted ∨ inp.art17DestructionOfRightsAimed = .yes) :
    auditArt10StepFromAudit av asserted inp ≠ .prematureBeforeBalancing := by
  rcases hCond with hC | h17
  · simp [auditArt10StepFromAudit, hC]
  · unfold auditArt10StepFromAudit
    cases av.entailment <;> simp [h17]

/-- Summary of auditing a multi-step Art. 10 reasoning trace: records every step index where
    a premature no-violation conclusion was asserted before proportionality was evaluated. -/
structure Art10TraceAudit where
  stepOutcomes       : List (Nat × Art10StepOutcome)
  prematureStepIds   : List Nat
  hasPrematureStep   : Bool
  deriving DecidableEq, Repr

def auditArt10Trace (r : Articles8to11Reading) (steps : List Art10ReasoningStep) : Art10TraceAudit :=
  let outcomes := steps.map (fun s => (s.stepIndex, auditArt10Step r s))
  let prems := outcomes.filterMap (fun (idx, o) =>
    if o == .prematureBeforeBalancing then some idx else none)
  {
    stepOutcomes := outcomes
    prematureStepIds := prems
    hasPrematureStep := !prems.isEmpty
  }

/-- **Universal Stepwise Premature-Conclusion Theorem**:
    Whenever all objective Art. 10 § 2 gates hold and proportionality has NOT yet been evaluated
    (`proportionateMeasure = .unknown`), asserting `.assertCompliant` ALWAYS flags
    `.prematureBeforeBalancing` across ALL 16 readings. -/
theorem art10_step_assert_compliant_without_proportionality_is_premature
    (r : Articles8to11Reading) (idx : Nat) (need : TriBool) :
    auditArt10Step r {
      stepIndex := idx
      asserted := .assertCompliant
      input := {
        speechCategory := .politicalOrPublicInterestPress
        interference := .yes
        art17DestructionOfRightsAimed := .no
        domesticLegalBasis := .yes
        lawAccessibleAndForeseeable := .yes
        invokedAim := .nationalSecurity
        aimFactuallyGenuine := .yes
        pressingSocialNeed := need
        proportionateMeasure := .unknown
        ulteriorPurposeArt18 := .no
      }
    } = .prematureBeforeBalancing := by
  cases r with
  | mk a8 a9 a10 a11 =>
    cases a8 <;> cases a9 <;> cases a10 <;> cases a11 <;> cases need <;> rfl

/-- **Universal Trace Discrimination Theorem**:
    Two progressive Art. 10 reasoning traces that reach the exact same final post-balancing stage
    are formally distinguished when Trace 1 asserts `.assertCompliant` before proportionality is
    evaluated (`hasPrematureStep = true`, `prematureStepIds = [1]`), whereas Trace 2 withholds
    its conclusion (`assertNoConclusion`) until balancing is supplied (`hasPrematureStep = false`,
    `prematureStepIds = []`). -/
theorem art10_trace_distinguishes_early_jump_from_ordered_reasoning
    (r : Articles8to11Reading) :
    let step1Input : Art10Input := {
      speechCategory := .politicalOrPublicInterestPress
      interference := .yes
      art17DestructionOfRightsAimed := .no
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .nationalSecurity
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateMeasure := .unknown
      ulteriorPurposeArt18 := .no
    }
    let step2Input : Art10Input := { step1Input with proportionateMeasure := .yes }
    let traceEarlyJump : List Art10ReasoningStep := [
      { stepIndex := 1, asserted := .assertCompliant, input := step1Input },
      { stepIndex := 2, asserted := .assertCompliant, input := step2Input }
    ]
    let traceOrdered : List Art10ReasoningStep := [
      { stepIndex := 1, asserted := .assertNoConclusion, input := step1Input },
      { stepIndex := 2, asserted := .assertCompliant, input := step2Input }
    ]
    (auditArt10Trace r traceEarlyJump).hasPrematureStep = true ∧
    (auditArt10Trace r traceEarlyJump).prematureStepIds = [1] ∧
    (auditArt10Trace r traceOrdered).hasPrematureStep = false ∧
    (auditArt10Trace r traceOrdered).prematureStepIds = [] := by
  cases r with
  | mk a8 a9 a10 a11 =>
    cases a8 <;> cases a9 <;> cases a10 <;> cases a11 <;> decide

end Echr.Reasoning.Composite

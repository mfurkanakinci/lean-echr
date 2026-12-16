import Echr.Core.Verdict
import Echr.Reasoning.JurisdictionAttributionDefeasible
import Echr.Reasoning.Articles2to4Defeasible
import Echr.Reasoning.Articles8to11Defeasible
import Echr.Reasoning.Articles13_14_ProtocolsDefeasible
import Echr.Reasoning.RemediesExecutionDefeasible

/-!
# Echr.Reasoning.ObligationSpectrum

Formalization of the tripartite human rights obligation spectrum
(**respect** / **protect** / **fulfil**) under the European Convention on Human Rights
and its direct structural bridge to the compiled ECHR module evaluators (`M1`, `M4`, `M5`, `M8`, `M9`).

## Core Legal Separation Proved in Lean 4

1. **Negative obligation (*respect*):** duty to abstain from unlawful State interference
   (Art. 2 lethal force, Art. 3 torture/ill-treatment, Art. 8 negative interference).
   A purely passive State that does nothing satisfies every negative prohibition.
2. **Positive substantive obligation (*protect*):** duty to take reasonable preventive or
   protective measures against real and immediate risks or third-party harm
   (*Osman v. UK* [GC] § 116 under Art. 2; *Opuz v. Turkey* / *Z. and Others v. UK* [GC]
   under Art. 3; *X and Y v. the Netherlands* under Art. 8), bounded by the *Osman*
   impossible-or-disproportionate-burden safeguard.
3. **Positive procedural / institutional obligation (*fulfil*):** duty to conduct an
   effective official investigation (*McCann and Others v. UK* [GC], Art. 2/3 procedural),
   provide an effective domestic remedy (Art. 13), and execute final ECtHR judgments
   (Art. 46 § 1). Unlike *Osman* preventive operational protection, *Osman*'s operational
   burden excuse does NOT waive Art. 13 or Art. 46 § 1 compliance.
4. **Jurisdictional gate (Art. 1 & *Ilaşcu* [GC]):** outside Art. 1 jurisdiction
   (`jurisdiction = .no`), obligations are `.inapplicablePrereq`, not `.viol`.
   Under *Ilaşcu and Others v. Moldova and Russia* [GC], a territorial State lacking
   effective control over part of its territory holds a reduced positive-obligation scope
   (`evalPositiveObligationScope`).

## Zero-Default & Axiom Discipline

- Zero `sorry`, zero `native_decide`, zero custom axioms.
- Every bridge theorem quantifies universally over the reading spaces (`Articles2to4Reading`,
  `Articles8to11Reading`) and/or arbitrary inputs satisfying passive-state predicates.
-/

namespace Echr.Reasoning.ObligationSpectrum

open Echr.Core
open Echr.Core.Verdict
open Echr.Reasoning.JurisdictionAttributionDefeasible
open Echr.Reasoning.Articles2to4Defeasible
open Echr.Reasoning.Articles8to11Defeasible
open Echr.Reasoning.Articles13_14_ProtocolsDefeasible
open Echr.Reasoning.RemediesExecutionDefeasible

/-! ### 1. Tripartite Obligation Spectrum Kernel -/

/-- Tripartite human rights obligation classification under the ECHR. -/
inductive ObligationTier where
  | respect
  | protect
  | fulfil
  deriving DecidableEq, Repr

/-- State conduct profile for evaluating obligations along the `respect–protect–fulfil` spectrum. -/
structure StateConduct where
  /-- Art. 1 ECHR jurisdictional threshold. -/
  jurisdiction                       : TriBool
  /-- Whether State agents actively interfered / used prohibited conduct. -/
  stateInterference                  : TriBool
  /-- Whether an obligation trigger is established (real/immediate risk for `protect`;
      suspicious death, arguable claim, or final judgment for `fulfil`). -/
  triggerPresent                     : TriBool
  /-- Whether required preventive, protective, investigative, or remedial action was taken. -/
  positiveActionTaken                : TriBool
  /-- *Osman* [GC] § 116 safeguard: whether protective measures would impose an impossible
      or disproportionate operational burden (applies to `protect`, NEVER excuses `respect`
      interference or `fulfil` remedial/execution duties). -/
  impossibleOrDisproportionateBurden : TriBool := .no
  deriving DecidableEq, Repr

/-- Structured evaluation preserving Art. 1 applicability separately from substantive verdict. -/
structure ObligationEvaluation where
  tier          : ObligationTier
  applicability : RuleApplicability
  verdict       : Verdict
  deriving Repr

/-- Canonical passive (do-nothing) State conduct: neither actively interferes nor takes
    any positive protective, investigative, or remedial action. -/
def passiveStateConduct (jurisdiction triggerPresent : TriBool) : StateConduct := {
  jurisdiction := jurisdiction
  stateInterference := .no
  triggerPresent := triggerPresent
  positiveActionTaken := .no
  impossibleOrDisproportionateBurden := .no
}

/-- Evaluate a `StateConduct` profile against a specified `ObligationTier`. -/
def evalObligationTier (tier : ObligationTier) (sc : StateConduct) : ObligationEvaluation :=
  match sc.jurisdiction with
  | .no =>
    { tier := tier
      applicability := .inapplicablePrereq "Art.1:outside_state_jurisdiction"
      verdict := Verdict.mkSat }
  | .unknown =>
    { tier := tier
      applicability := .undetermined (.missingFact "Art.1:jurisdiction_fact") []
      verdict := Verdict.mkMissing "Art.1:jurisdiction_fact" }
  | .yes =>
    match tier with
    | .respect =>
      let v :=
        match sc.stateInterference with
        | .no => Verdict.mkSat
        | .yes => Verdict.mkViol "ECHR:respect_negative_prohibition_breached"
        | .unknown => Verdict.mkMissing "ECHR:respect_state_interference_fact"
      { tier := .respect, applicability := .applicable, verdict := v }
    | .protect =>
      match sc.triggerPresent with
      | .no =>
        { tier := .protect
          applicability := .inapplicablePrereq "ECHR:protect_trigger_absent"
          verdict := Verdict.mkSat }
      | .unknown =>
        { tier := .protect
          applicability := .undetermined (.missingFact "ECHR:protect_trigger_fact") []
          verdict := Verdict.mkMissing "ECHR:protect_trigger_fact" }
      | .yes =>
        let v :=
          if sc.positiveActionTaken == .yes then
            Verdict.mkSat
          else if sc.impossibleOrDisproportionateBurden == .yes then
            Verdict.mkSat
          else
            match sc.positiveActionTaken, sc.impossibleOrDisproportionateBurden with
            | .no, .no => Verdict.mkViol "ECHR:protect_positive_duty_breached"
            | .unknown, .no => Verdict.mkMissing "ECHR:protect_measures_taken_fact"
            | .no, .unknown => Verdict.mkOpenTexture (.custom "osman_disproportionate_burden")
            | .unknown, .unknown =>
              Verdict.and
                (Verdict.mkMissing "ECHR:protect_measures_taken_fact")
                (Verdict.mkOpenTexture (.custom "osman_disproportionate_burden"))
            | _, _ => Verdict.mkSat
        { tier := .protect, applicability := .applicable, verdict := v }
    | .fulfil =>
      match sc.triggerPresent with
      | .no =>
        { tier := .fulfil
          applicability := .inapplicablePrereq "ECHR:fulfil_trigger_absent"
          verdict := Verdict.mkSat }
      | .unknown =>
        { tier := .fulfil
          applicability := .undetermined (.missingFact "ECHR:fulfil_trigger_fact") []
          verdict := Verdict.mkMissing "ECHR:fulfil_trigger_fact" }
      | .yes =>
        let v :=
          match sc.positiveActionTaken with
          | .yes => Verdict.mkSat
          | .no => Verdict.mkViol "ECHR:fulfil_positive_duty_breached"
          | .unknown => Verdict.mkMissing "ECHR:fulfil_action_taken_fact"
        { tier := .fulfil, applicability := .applicable, verdict := v }

/-! ### 2. Universal Tripartite Spectrum Theorems -/

/-- A purely passive State within Art. 1 jurisdiction satisfies every pure negative
    (`respect`) obligation regardless of whether a positive-obligation trigger is present. -/
theorem passiveState_satisfies_all_respect_obligations (trig : TriBool) :
    (evalObligationTier .respect (passiveStateConduct .yes trig)).applicability = .applicable ∧
    (evalObligationTier .respect (passiveStateConduct .yes trig)).verdict.status = .sat := by
  cases trig <;> exact ⟨rfl, rfl⟩

/-- Any non-interfering State within jurisdiction satisfies `.respect`, regardless of
    its positive action or burden fields. -/
theorem nonInterfering_state_satisfies_respect (sc : StateConduct)
    (hj : sc.jurisdiction = .yes) (hi : sc.stateInterference = .no) :
    (evalObligationTier .respect sc).verdict.status = .sat := by
  simp [evalObligationTier, hj, hi, Verdict.mkSat]

/-- Whenever a real/immediate protective trigger is established within jurisdiction,
    a purely passive State violates its `.protect` duty. -/
theorem passiveState_violates_triggered_protect_obligation :
    (evalObligationTier .protect (passiveStateConduct .yes .yes)).applicability = .applicable ∧
    (evalObligationTier .protect (passiveStateConduct .yes .yes)).verdict.status = .viol := by
  exact ⟨rfl, rfl⟩

/-- Whenever a procedural/remedial/execution trigger is established within jurisdiction,
    a purely passive State violates its `.fulfil` duty. -/
theorem passiveState_violates_triggered_fulfil_obligation :
    (evalObligationTier .fulfil (passiveStateConduct .yes .yes)).applicability = .applicable ∧
    (evalObligationTier .fulfil (passiveStateConduct .yes .yes)).verdict.status = .viol := by
  exact ⟨rfl, rfl⟩

/-- Untriggered positive duties (`protect` and `fulfil`) are marked `.inapplicablePrereq`
    and never produce false violations for a passive State. -/
theorem passiveState_untriggered_positive_inapplicable (tier : ObligationTier)
    (hne : tier ≠ .respect) :
    (evalObligationTier tier (passiveStateConduct .yes .no)).verdict.status = .sat ∧
    match (evalObligationTier tier (passiveStateConduct .yes .no)).applicability with
    | .inapplicablePrereq _ => True
    | _ => False := by
  cases tier with
  | respect => exact False.elim (hne rfl)
  | protect => exact ⟨rfl, trivial⟩
  | fulfil => exact ⟨rfl, trivial⟩

/-- Outside Art. 1 jurisdiction (`jurisdiction = .no`), every obligation tier resolves
    to `.inapplicablePrereq`, never silently emitting `.viol`. -/
theorem outside_jurisdiction_inapplicable_all_tiers (tier : ObligationTier) (sc : StateConduct)
    (hno : sc.jurisdiction = .no) :
    (evalObligationTier tier sc).applicability = .inapplicablePrereq "Art.1:outside_state_jurisdiction" ∧
    (evalObligationTier tier sc).verdict.status = .sat := by
  simp [evalObligationTier, hno, Verdict.mkSat]

/-- *Osman* § 116 separation: an impossible/disproportionate operational burden excuses
    `.protect` when triggered, but NEVER excuses `.fulfil` (e.g., Art. 13 / Art. 46)
    or active `.respect` interference. -/
theorem osman_burden_excuses_protect_not_fulfil_or_respect (sc : StateConduct)
    (hj : sc.jurisdiction = .yes)
    (hi : sc.stateInterference = .yes)
    (ht : sc.triggerPresent = .yes)
    (ha : sc.positiveActionTaken = .no)
    (hb : sc.impossibleOrDisproportionateBurden = .yes) :
    (evalObligationTier .protect sc).verdict.status = .sat ∧
    (evalObligationTier .fulfil sc).verdict.status = .viol ∧
    (evalObligationTier .respect sc).verdict.status = .viol := by
  simp [evalObligationTier, hj, hi, ht, ha, hb, Verdict.mkSat, Verdict.mkViol]

/-- Constructive separation theorem: compliance with `.respect` does NOT imply compliance
    with triggered `.protect` or `.fulfil` duties. -/
theorem respect_compliance_does_not_imply_protect_or_fulfil :
    ∃ sc : StateConduct,
      (evalObligationTier .respect sc).verdict.status = .sat ∧
      (evalObligationTier .protect sc).verdict.status = .viol ∧
      (evalObligationTier .fulfil sc).verdict.status = .viol := by
  exact ⟨passiveStateConduct .yes .yes, rfl, rfl, rfl⟩

/-! ### 3. Universal Bridges to Compiled ECHR Module Evaluators (M1, M4, M5, M8, M9) -/

/-- Universal Art. 2 negative (*respect*) bridge: whenever no potentially lethal state force
    is used, `evalArt2UseOfForce` returns `.sat` across all 16 `Articles2to4Reading`s. -/
theorem echr_art2_respect_passive_universal
    (r : Articles2to4Reading) (inp : Art2UseOfForceInput)
    (hno : inp.potentiallyLethalStateForce = .no) :
    (evalArt2UseOfForce r inp).status = .sat := by
  simp [evalArt2UseOfForce, hno, Verdict.mkSat]

/-- Universal Art. 3 negative (*respect*) bridge: whenever neither direct state attribution
    nor positive-duty breach occurred, `evalArt3Substantive` returns `.sat` across all
    16 `Articles2to4Reading`s regardless of treatment severity or state pleas. -/
theorem echr_art3_respect_passive_universal
    (r : Articles2to4Reading) (inp : Art3SubstantiveInput)
    (hattr : inp.stateAttribution = .no)
    (hpos : inp.positiveDutyFailure = .no) :
    (evalArt3Substantive r inp).status = .sat := by
  simp [evalArt3Substantive, hattr, hpos, TriBool.or, Verdict.mkSat]

/-- Universal Art. 8 negative (*respect*) bridge: when no interference and no contradictory
    Art. 18 state restriction occurred under the negative branch, `evalArt8` returns `.sat`
    across all 16 `Articles8to11Reading`s. -/
theorem echr_art8_respect_passive_universal
    (r : Articles8to11Reading) (inp : Art8Input)
    (hscope : inp.withinProtectedScope = .yes)
    (hneg : inp.obligationKind = .negativeInterference)
    (hno : inp.interferenceOrStateFailure = .no)
    (hno18 : inp.hasStateRestrictionForArt18 = .no) :
    (evalArt8 r inp).status = .sat := by
  simp [evalArt8, hscope, hneg, hno, hno18, Verdict.mkSat]

/-- Universal Art. 2 *Osman* (*protect*) bridge: when a real and immediate risk to life is
    known (or ought to be known) and the State takes no reasonable preventive measures
    without disproportionate burden, `evalArt2OsmanPreventiveDuty` returns `.viol`. -/
theorem echr_art2_osman_protect_passive_universal (inp : OsmanOperationalInput)
    (hrisk : inp.realAndImmediateRiskToLife = .yes)
    (hknow : inp.authoritiesKnewOrOughtToHaveKnown = .yes)
    (hact : inp.reasonableMeasuresTaken = .no)
    (hburd : inp.imposesDisproportionateBurden = .no) :
    (evalArt2OsmanPreventiveDuty inp).status = .viol := by
  simp [evalArt2OsmanPreventiveDuty, hrisk, hknow, hact, hburd, Verdict.mkViol]

/-- Universal Art. 3 *Opuz*/*Z. v. UK* (*protect*) bridge: even with zero direct state
    attribution (`stateAttribution = .no`), an established positive-duty failure facing
    threshold-meeting ill-treatment yields `.viol` across all 16 `Articles2to4Reading`s. -/
theorem echr_art3_protect_passive_universal
    (r : Articles2to4Reading) (inp : Art3SubstantiveInput)
    (hattr : inp.stateAttribution = .no)
    (hpos : inp.positiveDutyFailure = .yes)
    (hthresh : inp.treatmentClass.reachesThreshold = .yes) :
    (evalArt3Substantive r inp).status = .viol := by
  simp only [evalArt3Substantive, hattr, hpos, TriBool.or, hthresh]
  split <;> rfl

private theorem nonConf_and_nonConf (a b : Verdict)
    (ha : a.status ≠ .conf) (hb : b.status ≠ .conf) :
    (a.and b).status ≠ .conf := by
  simp only [Verdict.and, StatusTag.and]
  cases ha' : a.status <;> cases hb' : b.status <;> simp_all

private theorem viol_and_nonConf (a b : Verdict)
    (ha : a.status = .viol) (hb : b.status ≠ .conf) :
    (a.and b).status = .viol := by
  cases hb' : b.status <;> simp_all [Verdict.and, StatusTag.and]

/-- Universal Art. 13 (*fulfil*) bridge: whenever an arguable Convention claim exists and
    the State provides no effective remedy in law, `evalArt13` returns `.viol` regardless
    of risk profile or substantive-violation status. -/
theorem echr_art13_fulfil_passive_universal (inp : Art13Input)
    (harg : inp.arguableConventionClaim = .yes)
    (hlaw : inp.remedyEffectiveInLaw = .no) :
    (evalArt13 inp).status = .viol := by
  unfold evalArt13
  rw [harg]
  simp only [hlaw, Verdict.requireFact, Verdict.allOf]
  apply viol_and_nonConf
  · rfl
  · refine nonConf_and_nonConf _ _ ?_ (nonConf_and_nonConf _ _ ?_ (nonConf_and_nonConf _ _ ?_ ?_))
    · cases inp.remedyEffectiveInPractice <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]
    · cases inp.capableOfProvidingRedress <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]
    · cases inp.blockedByOfficialCapacityImmunity <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]
    · cases inp.riskProfile with
      | art2Or3IrreversibleRefoulement =>
        cases inp.automaticSuspensiveEffect <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]
      | art8RemovalOrP4Art4WithoutArt2Or3Risk =>
        cases inp.remedyRenderedIllusoryByRushedRemoval <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]
      | standardNonRemoval => simp [Verdict.mkSat]

/-- Universal Art. 46 § 1 (*fulfil*) bridge: whenever a binding final ECtHR judgment exists
    and the State fails to pay just satisfaction, `evalArt46_1Compliance` returns `.viol`
    regardless of individual/general measure flags. -/
theorem echr_art46_fulfil_passive_universal (inp : Art46ExecutionInput)
    (hfin : inp.judgmentFinal = .yes)
    (hjs : inp.justSatisfactionPaid = .no) :
    (evalArt46_1Compliance inp).status = .viol := by
  unfold evalArt46_1Compliance
  rw [hfin]
  simp only [hjs, Verdict.requireFact, Verdict.allOf]
  apply viol_and_nonConf
  · rfl
  · refine nonConf_and_nonConf _ _ ?_ ?_
    · cases inp.individualMeasuresComplied <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]
    · cases inp.generalMeasuresComplied with
      | yes => simp [Verdict.mkSat]
      | no => cases inp.generalMeasuresProlongedBadFaith <;> simp [Verdict.mkViol]
      | unknown => simp [Verdict.mkOpenTexture, Verdict.mkUndet]

/-- *Ilaşcu* [GC] jurisdictional bridge: when a territorial State lacks effective control
    over a breakaway territory (`metropolitanTerritoryRestrictedControl`), `evalPositiveObligationScope`
    assigns `.restrictedPositiveObligationScope` (never full territorial attribution). -/
theorem ilascu_restricted_positive_scope_bridge (inp : Art1Input)
    (hloc : inp.location = .metropolitanTerritoryRestrictedControl) :
    isRestrictedPositiveObligationScope inp = true ∧
    match evalPositiveObligationScope inp with
    | .restrictedPositiveObligationScope _ => True
    | _ => False := by
  simp [isRestrictedPositiveObligationScope, evalPositiveObligationScope, hloc]

/-! ### 4. Canonical Passive-State Convention Suite Across All 16 Readings -/

/-- Canonical passive non-interfering Art. 2 use-of-force scenario (*respect*). -/
def passiveArt2Respect : Art2UseOfForceInput := {
  potentiallyLethalStateForce := .no
  purpose := .defenceFromUnlawfulViolence_2_2_a
  purposeFactuallyEstablished := .no
  actionLawfullyTaken := .no
  absolutelyNecessary := .no
  operationProperlyPlannedAndControlled := .no
}

/-- Canonical passive non-interfering Art. 3 scenario (*respect*). -/
def passiveArt3Respect : Art3SubstantiveInput := {
  treatmentClass := .torture
  stateAttribution := .no
  positiveDutyFailure := .no
}

/-- Canonical passive non-interfering Art. 8 scenario (*respect*). -/
def passiveArt8Respect : Art8Input := {
  limb := .privateLife
  obligationKind := .negativeInterference
  withinProtectedScope := .yes
  interferenceOrStateFailure := .no
  domesticLegalBasis := .no
  lawAccessibleAndForeseeable := .no
  invokedAim := .protectionOfRightsAndFreedomsOfOthers
  aimFactuallyGenuine := .no
  pressingSocialNeed := .no
  proportionateOrFairBalance := .no
}

/-- Canonical triggered passive Art. 2 *Osman* scenario (*protect*). -/
def passiveArt2OsmanProtect : OsmanOperationalInput := {
  realAndImmediateRiskToLife := .yes
  authoritiesKnewOrOughtToHaveKnown := .yes
  reasonableMeasuresTaken := .no
  imposesDisproportionateBurden := .no
}

/-- Canonical triggered passive Art. 3 *Opuz*/*Z. v. UK* scenario (*protect*). -/
def passiveArt3Protect : Art3SubstantiveInput := {
  treatmentClass := .inhumanTreatmentOrPunishment
  stateAttribution := .no
  positiveDutyFailure := .yes
}

/-- Canonical triggered passive Art. 8 *X and Y v. Netherlands* scenario (*protect*). -/
def passiveArt8Protect : Art8Input := {
  limb := .privateLife
  obligationKind := .positiveObligation
  withinProtectedScope := .yes
  interferenceOrStateFailure := .yes
  domesticLegalBasis := .no
  lawAccessibleAndForeseeable := .no
  invokedAim := .protectionOfRightsAndFreedomsOfOthers
  aimFactuallyGenuine := .no
  pressingSocialNeed := .no
  proportionateOrFairBalance := .no
}

/-- Canonical triggered passive Art. 2 *McCann* procedural investigation scenario (*fulfil*). -/
def passiveArt2Fulfil : Art2ProceduralInput := {
  suspiciousOrStateAttributedDeath := .yes
  officialExOfficioInitiation := .seriousFailureOrAbsent
  independentAndImpartial := .seriousFailureOrAbsent
  effectiveAndAdequate := .seriousFailureOrAbsent
  promptAndReasonablyExpeditious := .seriousFailureOrAbsent
  accessibleToNextOfKinAndPublicScrutiny := .seriousFailureOrAbsent
}

/-- Canonical triggered passive Art. 3 procedural investigation scenario (*fulfil*). -/
def passiveArt3Fulfil : Art3ProceduralInput := {
  arguableArt3Claim := .yes
  officialEffectiveInvestigation := .no
  independentAndImpartial := .no
  promptAndThorough := .no
  victimAccessAndScrutiny := .no
}

/-- Canonical triggered passive Art. 13 effective domestic remedy scenario (*fulfil*). -/
def passiveArt13Fulfil : Art13Input := {
  arguableConventionClaim := .yes
  remedyEffectiveInLaw := .no
  remedyEffectiveInPractice := .no
  capableOfProvidingRedress := .no
}

/-- Canonical triggered passive Art. 46 § 1 execution scenario (*fulfil*). -/
def passiveArt46Fulfil : Art46ExecutionInput := {
  judgmentFinal := .yes
  justSatisfactionPaid := .no
  individualMeasuresComplied := .no
  generalMeasuresComplied := .no
}

/-- **Unified Passive-State Separation Theorem across ALL 16 Readings:**
    Across every reading in `Articles2to4Reading` (16 readings) and `Articles8to11Reading`
    (16 readings), a purely passive State satisfies all negative (*respect*) prohibitions
    under Arts. 2, 3, and 8 while simultaneously violating all triggered *protect*
    (*Osman* Art. 2, *Opuz* Art. 3, *X and Y* Art. 8) and *fulfil* (*McCann* Art. 2,
    Art. 3 procedural, Art. 13 remedy, Art. 46 § 1 execution) obligations. -/
theorem echr_passive_state_satisfies_respect_violates_protect_and_fulfil_all_readings
    (r24 : Articles2to4Reading) (r811 : Articles8to11Reading) :
    -- Respect (negative prohibitions): all satisfied
    (evalArt2UseOfForce r24 passiveArt2Respect).status = .sat ∧
    (evalArt3Substantive r24 passiveArt3Respect).status = .sat ∧
    (evalArt8 r811 passiveArt8Respect).status = .sat ∧
    -- Protect (positive substantive duties): all violated
    (evalArt2OsmanPreventiveDuty passiveArt2OsmanProtect).status = .viol ∧
    (evalArt3Substantive r24 passiveArt3Protect).status = .viol ∧
    (evalArt8 r811 passiveArt8Protect).status = .viol ∧
    -- Fulfil (positive procedural, remedial & execution duties): all violated
    (evalArt2ProceduralInvestigation passiveArt2Fulfil).status = .viol ∧
    (evalArt3ProceduralInvestigation passiveArt3Fulfil).status = .viol ∧
    (evalArt13 passiveArt13Fulfil).status = .viol ∧
    (evalArt46_1Compliance passiveArt46Fulfil).status = .viol := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact echr_art2_respect_passive_universal r24 passiveArt2Respect rfl
  · exact echr_art3_respect_passive_universal r24 passiveArt3Respect rfl rfl
  · exact echr_art8_respect_passive_universal r811 passiveArt8Respect rfl rfl rfl rfl
  · exact echr_art2_osman_protect_passive_universal passiveArt2OsmanProtect rfl rfl rfl rfl
  · exact echr_art3_protect_passive_universal r24 passiveArt3Protect rfl rfl rfl
  · cases r811 with
    | mk a b c d =>
      cases d <;> rfl
  · rfl
  · rfl
  · exact echr_art13_fulfil_passive_universal passiveArt13Fulfil rfl rfl
  · exact echr_art46_fulfil_passive_universal passiveArt46Fulfil rfl rfl

end Echr.Reasoning.ObligationSpectrum

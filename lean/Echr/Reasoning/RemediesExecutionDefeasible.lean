/-
  Echr/Reasoning/RemediesExecutionDefeasible.lean
  Module M4 of `lean-echr`:
  Interim Measures (Rule 39 + Art. 34), Striking Out & Unilateral Declarations
  (Art. 37 + Rule 43 + Rule 62A), Friendly Settlements (Art. 39 + Rule 62),
  Just Satisfaction (Art. 41 + Rule 60), Grand Chamber Relinquishment, Referral
  and Finality (Arts. 30, 43, 44 + Rules 72–73 + Protocol No. 15 Arts. 3, 8 § 2),
  Binding Force, Execution, Pilot Judgments and Infringement Proceedings
  (Art. 46 + Rule 61), and Advisory Opinions (Protocol No. 16 + Rules 92–94).

  Design principles:
    - Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`,
      zero custom axioms, zero `unsafe`, zero compiler warnings.
    - Faithful to the consolidated Council of Europe ECHR text (as amended by
      Protocols Nos. 11, 14 and 15), Protocol No. 16, and Rules of Court
      (15 September 2025).
    - Exact 4-valued `Verdict` calculus preserving `WellFormedFields` and
      separating factual gaps (`missingFact`) from Strasbourg evaluative
      doctrines (`openTexture`).
    - 16-reading interpretive coordinate space (`RemediesReading`, 2^4 readings)
      distinguishing invariant treaty rules from genuine doctrinal sensitivities.
    - Exact Gregorian 3-month arithmetic via `SimpleDate.addMonths 3` with
      explicit guards against invalid or inverted dates.
-/

import Echr.Core.Date
import Echr.Core.Verdict
import Echr.Core.Defeasible
import Echr.Core.Corpus

namespace Echr.Reasoning.RemediesExecutionDefeasible

open Echr.Core.Date
open Echr.Core.Verdict
open Echr.Core.Defeasible
open Echr.Core.Corpus

/-! ### 0. Helpers & Date Guards -/

/-- Exact validity and chronological order guard (`d1.isValid ∧ d2.isValid ∧ d1 ≤ d2`). -/
def validOrderedDates (d1 d2 : SimpleDate) : Bool :=
  d1.isValid && d2.isValid && d1.le d2

/-- Exact two-thirds majority check for Committee of Ministers decisions under
    Art. 46 §§ 3–4 ("majority vote of two-thirds of the representatives entitled
    to sit on the committee"). Uses exact cross-multiplication (`3 * votes ≥ 2 * entitled`)
    with `entitled > 0` and `votes ≤ entitled` to avoid integer-division truncation. -/
def cmTwoThirdsMajority (votesFor entitledTotal : Nat) : Bool :=
  entitledTotal > 0 && votesFor <= entitledTotal && 3 * votesFor >= 2 * entitledTotal

/-! ### 1. 16-Reading Interpretive Coordinate Space (`2^4 = 16`) -/

/-- Four orthogonal interpretive axes in Strasbourg remedies, referral, and execution practice. -/
inductive RemediesCoordinate where
  | r1_strictRule39ImpossibilityStandard
  | r2_strictUnilateralDeclRedressParity
  | r3_allowExOfficioArt41NonPecuniary
  | r4_treatSystemicFailureAsInfringementTrigger
  deriving DecidableEq, Repr

/-- Epistemic/legal provenance of each interpretive coordinate. -/
def coordinatePremiseKind : RemediesCoordinate → PremiseKind
  | .r1_strictRule39ImpossibilityStandard       => .grandChamberCaseLaw
  | .r2_strictUnilateralDeclRedressParity       => .interpretive
  | .r3_allowExOfficioArt41NonPecuniary         => .grandChamberCaseLaw
  | .r4_treatSystemicFailureAsInfringementTrigger => .interpretive

/-- Parametric 16-reading coordinate vector (`2^4` combinations).
    Hard Convention and Protocol rules (Art. 34 binding Rule 39, Art. 37 § 1 in fine
    human-rights safeguard, Rule 43 § 5 exceptional-circumstances restoration prerequisite,
    Art. 39 § 2 confidentiality & applicant-abuse attribution, Art. 41 violation prerequisite,
    Art. 43 exact 3-month deadline, Protocol 15 Art. 3 removal of party veto on Art. 30
    subject to Art. 8 § 2 transitional exception, Art. 46 §§ 3–4 CM 2/3 threshold + formal
    notice, Protocol 16 Art. 5 non-bindingness) are invariant across all 16 readings. -/
structure RemediesReading where
  /-- Under *Paladi v. Moldova* [GC], whether borderline delayed/partial Rule 39
      compliance with unknown objective impossibility is treated strictly as a pure
      factual gap (`true`) or additionally flags evaluative open texture alongside the
      factual gap (`false`). Outright non-compliance without objective impossibility
      violates Art. 34 under all 16 readings. -/
  strictRule39ImpossibilityStandard         : Bool
  /-- Under Rule 62A / *Tahsin Acar v. Turkey* [GC], whether a unilateral declaration
      offering redress below the Court's standard Art. 41 scale (`redressComparableToArt41 = .no`)
      is automatically inadequate (`true`) or assessed case-by-case when general redress
      is still offered (`false`). Absence of violation acknowledgment or adequate redress
      always blocks strike-out across all 16 readings. -/
  strictUnilateralDeclRedressParity         : Bool
  /-- Under Art. 41 + Rule 60 / *Nagmetov v. Russia* [GC], whether the Court may
      exceptionally award non-pecuniary just satisfaction absent a compliant itemized
      Rule 60 claim when all cumulative *Nagmetov* criteria hold (`true`)
      vs. strict Rule 60 § 3 rejection (`false`). -/
  allowExOfficioArt41NonPecuniary           : Bool
  /-- Under Art. 46 § 4 infringement proceedings, whether prolonged bad-faith refusal
      to adopt required general/systemic measures alone triggers an Art. 46 § 4
      infringement finding (`true`) vs. treating general-measure inertia alone as
      evaluative open texture when individual measures are fulfilled (`false`).
      Separate from Art. 46 § 1 compliance, where failure to adopt required general
      measures is ALWAYS a violation regardless of this coordinate. -/
  treatSystemicFailureAsInfringementTrigger : Bool
  deriving DecidableEq, Repr

/-- Orthodox Strasbourg Grand Chamber reading (incorporating *Paladi*, *Tahsin Acar*,
    *Nagmetov*, and *Ilgar Mammadov*/*Kavala*). -/
def r_orthodox : RemediesReading := ⟨true, true, true, false⟩

/-- Strict textual / procedural-discipline reading. -/
def r_strict : RemediesReading := ⟨true, true, false, true⟩

/-- Deferential / flexible reading. -/
def r_deferential : RemediesReading := ⟨false, false, true, false⟩

/-- Exhaustive enumeration of all 16 coordinate points (`2^4`). -/
def allReadings : List RemediesReading :=
  [false, true].flatMap fun b1 =>
    [false, true].flatMap fun b2 =>
      [false, true].flatMap fun b3 =>
        [false, true].map fun b4 =>
          ⟨b1, b2, b3, b4⟩

/-! ### 2. Rule 39 Interim Measures & Art. 34 Binding Force
        (*Mamatkulov and Askarov v. Turkey* [GC]; *Paladi v. Moldova* [GC]) -/

/-- Input for evaluating whether Rule 39 § 1 interim-measure indication thresholds are met. -/
structure Rule39IndicationInput where
  /-- Imminent risk of irreparable harm to a Convention right not susceptible to
      reparation, restoration, or adequate compensation (Rule 39 § 1). -/
  imminentRiskOfIrreparableHarm : TriBool
  /-- Necessary in the interests of the parties or the proper conduct of proceedings. -/
  necessaryForProceedings       : TriBool
  /-- Exceptional circumstances threshold (Rule 39 § 1). -/
  exceptionalCircumstances      : TriBool
  deriving DecidableEq, Repr

/-- Evaluates whether Rule 39 § 1 thresholds justify indicating an interim measure. -/
def evalRule39Indication (inp : Rule39IndicationInput) : Verdict :=
  let vRisk :=
    Verdict.requireEvaluative inp.imminentRiskOfIrreparableHarm
      "Rule39_1:no_imminent_risk_of_irreparable_harm"
      (.custom "Rule39_1:imminent_irreparable_harm_assessment")
  let vNec :=
    Verdict.requireEvaluative inp.necessaryForProceedings
      "Rule39_1:not_necessary_for_proceedings_or_parties"
      (.custom "Rule39_1:necessity_for_proper_conduct")
  let vExc :=
    Verdict.requireEvaluative inp.exceptionalCircumstances
      "Rule39_1:no_exceptional_circumstances"
      (.custom "Rule39_1:exceptional_circumstances_threshold")
  Verdict.allOf [vRisk, vNec, vExc]

/-- Input for evaluating State compliance with an indicated Rule 39 interim measure
    under Art. 34 (*Mamatkulov and Askarov* [GC]; *Paladi* [GC]). -/
structure Rule39ComplianceInput where
  /-- Did the Court (duty judge / Section President / Chamber / GC) indicate a Rule 39 measure? -/
  measureIndicated               : TriBool
  /-- Was the measure notified to the respondent State in time to act? -/
  timelyNotifiedToState          : TriBool
  /-- Even if notification arrived late (`timelyNotifiedToState = .no`), could the measure
      STILL be executed after receipt? Late notice does NOT excuse non-compliance if still
      executable. Safe default is `.unknown` so omitting it yields `missingFact`, never
      silent `.sat`. -/
  stillExecutableAfterLateNotice : TriBool := .unknown
  /-- Did the respondent State achieve full, timely compliance with the indicated measure? -/
  fullTimelyCompliance           : TriBool
  /-- Was there delayed or partial compliance (mutually exclusive with full timely compliance)? -/
  delayedOrPartialCompliance     : TriBool := .no
  /-- *Paladi* defeasible exception prong 1: State proves objective impediment making
      compliance impossible. -/
  objectiveImpossibility         : TriBool
  /-- *Paladi* defeasible exception prong 2: State took all reasonable steps to remove
      the impediment and kept the Court informed. -/
  allReasonableStepsTaken        : TriBool
  /-- Whether a substantive violation (e.g. Art. 3) was ultimately established on the merits.
      Per *Mamatkulov*, this does NOT excuse non-compliance with Rule 39 under Art. 34. -/
  substantiveViolationFound      : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Internal helper evaluating Rule 39 compliance once consistency is checked and the
    measure is indicated and actionable (either timely notified or still executable after
    late notice). -/
private def evalRule39ActionableBody (r : RemediesReading) (inp : Rule39ComplianceInput) : Verdict :=
  match inp.fullTimelyCompliance with
  | .yes => Verdict.mkSat
  | .unknown => Verdict.mkMissing "Rule39:state_compliance_fact"
  | .no =>
    let vImp :=
      match inp.objectiveImpossibility with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "Art.34+Rule39:non_compliance_without_objective_impossibility"
      | .unknown =>
        let vMissing := Verdict.mkMissing "Rule39:objective_impossibility_proof"
        if inp.delayedOrPartialCompliance == TriBool.yes && !r.strictRule39ImpossibilityStandard then
          vMissing.and
            (Verdict.mkOpenTexture (.custom "Rule39:borderline_delayed_compliance_impossibility"))
        else
          vMissing
    let vSteps :=
      Verdict.requireFact inp.allReasonableStepsTaken
        "Art.34+Rule39:failure_to_take_all_reasonable_steps_Paladi"
        "Rule39:all_reasonable_steps_proof"
    vImp.and vSteps

/-- Evaluates Art. 34 compliance with an indicated Rule 39 interim measure.
    Defeasible rule (*Mamatkulov*; *Paladi*):
    - Mutual exclusion (`fullTimelyCompliance = .yes ∧ delayedOrPartialCompliance = .yes`)
      is checked FIRST before late-notice or indication short-circuits, returning
      `.undet (.missingFact ...)`.
    - No measure indicated -> `.sat` (no Rule 39 duty triggered).
    - Late notice excuses non-compliance ONLY if `stillExecutableAfterLateNotice = .no`;
      if `.yes`, full compliance evaluation applies; if `.unknown` (the safe default),
      returns `missingFact`.
    - When `fullTimelyCompliance = .no`:
      * Both *Paladi* prongs (`objectiveImpossibility`, `allReasonableStepsTaken`) are
        combined via `Verdict.and`, preserving BOTH violation codes when both are `.no`
        and ALWAYS preserving `missingFact` from `objectiveImpossibility = .unknown` even
        under `r_deferential` (where `openTexture` is conjoined with `missingFact`, never
        overwriting it).
      * Defeated ONLY if BOTH `objectiveImpossibility = .yes` AND `allReasonableStepsTaken = .yes`.
    - Crucially, `substantiveViolationFound` is legally irrelevant to the Art. 34 breach. -/
def evalRule39Compliance (r : RemediesReading) (inp : Rule39ComplianceInput) : Verdict :=
  if inp.fullTimelyCompliance == TriBool.yes && inp.delayedOrPartialCompliance == TriBool.yes then
    Verdict.mkMissing "Rule39:inconsistent_full_and_partial_compliance_facts"
  else
    match inp.measureIndicated with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "Rule39:measure_indicated_fact"
    | .yes =>
      match inp.timelyNotifiedToState with
      | .yes => evalRule39ActionableBody r inp
      | .unknown => Verdict.mkMissing "Rule39:timely_notification_fact"
      | .no =>
        match inp.stillExecutableAfterLateNotice with
        | .no => Verdict.mkSat
        | .unknown => Verdict.mkMissing "Rule39:late_notice_executability_fact"
        | .yes => evalRule39ActionableBody r inp

/-! ### 3. Art. 37 Striking Out, Rule 62A Unilateral Declarations & Art. 37 § 2 Restoration
        (*Tahsin Acar v. Turkey* [GC]; *Jeronovičs v. Latvia* [GC]) -/

/-- Input for evaluating a Rule 62A unilateral declaration under Art. 37 § 1(c). -/
structure UnilateralDeclarationInput where
  /-- Prior friendly-settlement proposal refused by applicant (Rule 62A § 1(a)). -/
  priorFriendlySettlementRefused             : TriBool
  /-- Exceptional circumstances justifying filing without prior FS attempt (Rule 62A § 2). -/
  exceptionalNoPriorFs                       : TriBool
  /-- Clear acknowledgment of a violation of the Convention (Rule 62A § 1(b)). -/
  clearAcknowledgmentOfViolation             : TriBool
  /-- Undertaking to provide adequate redress (Rule 62A § 1(b)). -/
  adequateRedressUndertaking                 : TriBool
  /-- Whether remedial measures are appropriate in the circumstances of the case
      (Rule 62A § 1(b): "as appropriate, to take necessary remedial measures"). -/
  remedialMeasuresAppropriate                : TriBool
  /-- Undertaking to take necessary remedial measures (evaluated conditionally when
      remedial measures are appropriate under Rule 62A § 1(b)). -/
  remedialMeasuresUndertaking                : TriBool
  /-- Redress amount comparable to standard Art. 41 awards (*Tahsin Acar* parity).
      Safe default is `.unknown` so parity is never silently assumed. -/
  redressComparableToArt41                   : TriBool := .unknown
  /-- Filed in public and adversarial proceedings separately from and respecting
      Art. 39 § 2 / Rule 62 § 2 confidentiality (Rule 62A § 1(c)). -/
  publicAdversarialRespectingConfidentiality : TriBool
  /-- Art. 37 § 1 in fine safeguard: does respect for human rights require continuing
      examination of the application? -/
  respectForHumanRightsRequiresContinuation  : TriBool
  deriving DecidableEq, Repr

/-- Authoritative Art. 37 § 1 in fine human-rights safeguard check (emitted at most once). -/
private def evalArt37HumanRightsSafeguard (requiresContinuation : TriBool) : Verdict :=
  match requiresContinuation with
  | .no => Verdict.mkSat
  | .yes => Verdict.mkViol "Art.37_1_in_fine:respect_for_human_rights_requires_continuation"
  | .unknown => Verdict.mkOpenTexture (.custom "Art.37_1_in_fine:respect_for_human_rights_safeguard")

/-- Evaluates Rule 62A § 1(a)–(c) + *Tahsin Acar* parity conditions without emitting
    a duplicate Art. 37 § 1 in fine safeguard code. -/
private def evalUnilateralDeclarationCore (r : RemediesReading)
    (ud : UnilateralDeclarationInput) : Verdict :=
  let vPriorOrExc :=
    (Verdict.requireFact ud.priorFriendlySettlementRefused
      "Rule62A_1a:no_prior_friendly_settlement_refusal"
      "Rule62A_1a:prior_friendly_settlement_fact").or
    (Verdict.requireEvaluative ud.exceptionalNoPriorFs
      "Rule62A_2:no_exceptional_circumstances_excusing_prior_fs"
      (.custom "Rule62A_2:exceptional_circumstances_without_prior_fs"))
  let vAck :=
    Verdict.requireFact ud.clearAcknowledgmentOfViolation
      "Rule62A_1b:missing_clear_acknowledgment_of_violation"
      "Rule62A_1b:acknowledgment_fact"
  let vRedress :=
    Verdict.requireEvaluative ud.adequateRedressUndertaking
      "Rule62A_1b:inadequate_redress_undertaking"
      (.custom "Rule62A_1b:adequate_redress_assessment")
  let vRemedial :=
    match ud.remedialMeasuresAppropriate with
    | .no => Verdict.mkSat
    | .yes =>
      Verdict.requireEvaluative ud.remedialMeasuresUndertaking
        "Rule62A_1b:missing_remedial_measures_undertaking"
        (.custom "Rule62A_1b:remedial_measures_adequacy")
    | .unknown =>
      match ud.remedialMeasuresUndertaking with
      | .yes => Verdict.mkSat
      | .no | .unknown =>
        Verdict.mkOpenTexture (.custom "Rule62A_1b:whether_remedial_measures_appropriate")
  let vParity :=
    match ud.redressComparableToArt41 with
    | .yes => Verdict.mkSat
    | .no =>
      if r.strictUnilateralDeclRedressParity then
        Verdict.mkViol "Rule62A_TahsinAcar:redress_below_art41_parity"
      else
        Verdict.mkSat
    | .unknown =>
      if r.strictUnilateralDeclRedressParity then
        Verdict.mkOpenTexture (.custom "Rule62A_TahsinAcar:art41_redress_parity")
      else
        Verdict.mkSat
  let vConf :=
    Verdict.requireFact ud.publicAdversarialRespectingConfidentiality
      "Rule62A_1c:breach_of_public_adversarial_or_art39_confidentiality"
      "Rule62A_1c:public_adversarial_confidentiality_fact"
  Verdict.allOf [vPriorOrExc, vAck, vRedress, vRemedial, vParity, vConf]

/-- Evaluates whether a Rule 62A unilateral declaration provides a valid legal basis
    for striking out under Art. 37 § 1(c), including the Art. 37 § 1 in fine safeguard. -/
def evalUnilateralDeclaration (r : RemediesReading) (ud : UnilateralDeclarationInput) : Verdict :=
  Verdict.allOf [evalUnilateralDeclarationCore r ud,
    evalArt37HumanRightsSafeguard ud.respectForHumanRightsRequiresContinuation]

/-- Art. 37 § 1 strike-out ground selection. -/
inductive StrikeOutGround where
  | doesNotIntendToPursue_a
  | matterResolved_b
  | noLongerJustifiedGeneral_c
  | unilateralDeclaration_Rule62A (ud : UnilateralDeclarationInput)
  | noGroundEstablished
  deriving DecidableEq, Repr

/-- Input for evaluating Art. 37 § 1 striking out of an application. -/
structure Art37StrikeOutInput where
  ground                                    : StrikeOutGround
  /-- Factual/evaluative confirmation that the invoked ground (a), (b), or (c) holds.
      Never ignored: if `.no`, strike-out is blocked even when UD sub-fields are positive. -/
  groundEstablished                         : TriBool
  /-- Art. 37 § 1 in fine mandatory safeguard: "However, the Court shall continue the
      examination of the application if respect for human rights as defined in the
      Convention and the Protocols thereto so requires." -/
  respectForHumanRightsRequiresContinuation : TriBool
  deriving DecidableEq, Repr

/-- Evaluates whether striking out an application under Art. 37 § 1 is legally permissible.
    - Art. 37 § 1 in fine ALWAYS blocks strike-out whenever respect for human rights
      requires continuation, evaluated through a single deduplicated safeguard check.
    - `groundEstablished = .no` ALWAYS blocks strike-out across all grounds, including
      `.unilateralDeclaration_Rule62A`. -/
def evalArt37StrikeOut (r : RemediesReading) (inp : Art37StrikeOutInput) : Verdict :=
  let hrFlag :=
    match inp.ground with
    | .unilateralDeclaration_Rule62A ud =>
      inp.respectForHumanRightsRequiresContinuation.or ud.respectForHumanRightsRequiresContinuation
    | _ => inp.respectForHumanRightsRequiresContinuation
  let vSafeguard := evalArt37HumanRightsSafeguard hrFlag
  let vGround :=
    match inp.ground with
    | .noGroundEstablished =>
      Verdict.mkViol "Art.37_1:no_strikeout_ground_a_b_c_established"
    | .doesNotIntendToPursue_a =>
      Verdict.requireFact inp.groundEstablished
        "Art.37_1a:applicant_still_intends_to_pursue"
        "Art.37_1a:intent_to_pursue_fact"
    | .matterResolved_b =>
      Verdict.requireEvaluative inp.groundEstablished
        "Art.37_1b:matter_not_resolved"
        (.custom "Art.37_1b:matter_resolved_assessment")
    | .noLongerJustifiedGeneral_c =>
      Verdict.requireEvaluative inp.groundEstablished
        "Art.37_1c:continuation_still_justified"
        (.custom "Art.37_1c:no_longer_justified_assessment")
    | .unilateralDeclaration_Rule62A ud =>
      let vGroundEst :=
        Verdict.requireEvaluative inp.groundEstablished
          "Art.37_1c:unilateral_declaration_ground_not_established"
          (.custom "Art.37_1c:unilateral_declaration_ground_assessment")
      Verdict.allOf [vGroundEst, evalUnilateralDeclarationCore r ud]
  Verdict.allOf [vGround, vSafeguard]

/-- Input for Art. 37 § 2 & Rule 43 § 5 restoration to the list of cases
    (*Jeronovičs v. Latvia* [GC], §§ 69, 116–117). -/
structure Art37RestorationInput where
  /-- Was the application previously struck out under Art. 37? -/
  previouslyStruckOut               : TriBool
  /-- Factor/trigger for seeking restoration (or a new procedural complaint): did the State
      fail to comply with terms/undertakings of a unilateral declaration or friendly settlement?
      NOTE: Under Rule 43 § 5 (*Jeronovičs* [GC] §§ 69, 116), non-compliance alone does NOT
      override `exceptionalCircumstancesJustify = .no`. -/
  stateBreachedStrikeOutUndertaking : TriBool
  /-- Mandatory Rule 43 § 5 threshold: the Court considers that exceptional circumstances
      justify restoring the application to its list of cases. -/
  exceptionalCircumstancesJustify   : TriBool
  deriving DecidableEq, Repr

/-- Evaluates whether an application may be restored to the list under Art. 37 § 2 / Rule 43 § 5.
    Under Rule 43 § 5 (*Jeronovičs v. Latvia* [GC], §§ 69, 116), restoration ALWAYS requires
    the Court's finding of exceptional circumstances (`exceptionalCircumstancesJustify = .yes`);
    State non-compliance with a unilateral declaration undertaking is a factor/trigger for
    seeking restoration (or bringing a new complaint), NEVER an override of Rule 43 § 5. -/
def evalArt37Restoration (inp : Art37RestorationInput) : Verdict :=
  let vPrev :=
    Verdict.requireFact inp.previouslyStruckOut
      "Art.37_2:application_not_previously_struck_out"
      "Art.37_2:prior_strikeout_fact"
  let vExc :=
    Verdict.requireEvaluative inp.exceptionalCircumstancesJustify
      "Rule43_5:no_exceptional_circumstances_for_restoration"
      (.custom "Rule43_5:exceptional_circumstances_restoration")
  Verdict.allOf [vPrev, vExc]

/-- Input for evaluating whether a new/independent procedural complaint (e.g. under Art. 3
    procedural limb) remains open after a Rule 62A unilateral-declaration strike-out when
    restoration under Art. 37 § 2 / Rule 43 § 5 is refused (*Jeronovičs v. Latvia* [GC],
    §§ 69, 116–118). -/
structure JeronovicsNewComplaintInput where
  /-- Earlier application was struck out on the basis of a Rule 62A unilateral declaration. -/
  priorStrikeOutByUnilateralDecl : TriBool
  /-- Domestic authorities subsequently refused to reopen an effective investigation. -/
  domesticReopeningRefused       : TriBool
  /-- State's procedural obligation (e.g. Art. 3 effective investigation) was not extinguished
      by the unilateral declaration. -/
  ongoingProceduralObligation    : TriBool
  deriving DecidableEq, Repr

/-- Evaluates whether the applicant may pursue a new/separate procedural complaint following
    refusal of domestic reopening after a unilateral-declaration strike-out (*Jeronovičs* [GC]). -/
def evalJeronovicsNewComplaintOpen (inp : JeronovicsNewComplaintInput) : Verdict :=
  let vUd :=
    Verdict.requireFact inp.priorStrikeOutByUnilateralDecl
      "Jeronovics:no_prior_unilateral_declaration_strikeout"
      "Jeronovics:prior_ud_strikeout_fact"
  let vRef :=
    Verdict.requireFact inp.domesticReopeningRefused
      "Jeronovics:domestic_reopening_not_refused"
      "Jeronovics:domestic_reopening_fact"
  let vObl :=
    Verdict.requireEvaluative inp.ongoingProceduralObligation
      "Jeronovics:no_ongoing_procedural_obligation"
      (.custom "Jeronovics:ongoing_procedural_obligation_assessment")
  Verdict.allOf [vUd, vRef, vObl]

/-- Institutional supervision route after strike-out (distinguishing Art. 39 § 4 friendly
    settlements & Rule 43 § 3 judgments from Art. 37 § 1(c) Rule 62A unilateral declaration
    decisions, per *Jeronovičs v. Latvia* [GC]). -/
inductive StrikeOutSupervisionRoute where
  | committeeOfMinistersArt39_4
  | committeeOfMinistersArt46_2
  | courtRestorationOnlyArt37_2
  deriving DecidableEq, Repr

/-- Determines the execution/compliance supervision mechanism for each strike-out modality. -/
def strikeOutSupervisionRoute (isFriendlySettlement : Bool) (struckOutByJudgment : Bool) :
    StrikeOutSupervisionRoute :=
  if isFriendlySettlement then .committeeOfMinistersArt39_4
  else if struckOutByJudgment then .committeeOfMinistersArt46_2
  else .courtRestorationOnlyArt37_2

/-! ### 4. Art. 39 Friendly Settlement & Rule 62 (*Kalandia v. Georgia*) -/

/-- Input for evaluating an Art. 39 friendly settlement, its confidentiality rule,
    and Committee of Ministers execution supervision under Art. 39 §§ 3–4. -/
structure Art39FriendlySettlementInput where
  /-- Did both parties freely reach agreement on settlement terms? -/
  partiesAgreed                 : TriBool
  /-- Art. 39 § 1 & Rule 62 § 3: settlement reached on the basis of respect for human rights. -/
  respectForHumanRightsVerified : TriBool
  /-- Art. 39 § 2 & Rule 62 § 2: was confidentiality of friendly-settlement negotiations breached? -/
  confidentialityBreached       : TriBool
  /-- Was any confidentiality breach attributable to the applicant (as opposed to the State
      or a third party)? Per *Kalandia v. Georgia*, a confidentiality breach by the State
      NEVER constitutes abuse of the right of individual application by the applicant
      under Art. 35 § 3(a). -/
  breachAttributedToApplicant   : TriBool := .unknown
  /-- Was an applicant-attributed confidentiality breach intentional or in bad faith
      (required for Art. 35 § 3(a) abuse-of-petition inadmissibility)? -/
  intentionalOrBadFaithBreach   : TriBool := .unknown
  /-- Whether the Court formally adopted a friendly-settlement strike-out decision under
      Art. 39 § 3 (which directly triggers mandatory CM supervision under Art. 39 § 4). -/
  strikeOutDecisionAdopted      : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Evaluates whether an Art. 39 § 2 confidentiality breach constitutes abuse of the right
    of individual application by the applicant under Art. 35 § 3(a) (*Kalandia v. Georgia*).
    A breach NOT attributed to the applicant (e.g. State leak) NEVER yields `.viol`. -/
def evalArt39ApplicantAbuse (inp : Art39FriendlySettlementInput) : Verdict :=
  match inp.confidentialityBreached with
  | .no => Verdict.mkSat
  | .unknown => Verdict.mkMissing "Art.39_2:confidentiality_compliance_fact"
  | .yes =>
    match inp.breachAttributedToApplicant with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "Art.39_2+Art.35_3a:confidentiality_breach_attribution_fact"
    | .yes =>
      match inp.intentionalOrBadFaithBreach with
      | .yes => Verdict.mkViol "Art.39_2+Art.35_3a:applicant_intentional_confidentiality_breach_abuse"
      | .no => Verdict.mkSat
      | .unknown =>
        Verdict.mkOpenTexture (.custom "Art.39_2+Art.35_3a:applicant_breach_intent_or_bad_faith")

/-- Evaluates the validity and procedural regularity of an Art. 39 friendly settlement. -/
def evalArt39FriendlySettlement (inp : Art39FriendlySettlementInput) : Verdict :=
  let vAgreed :=
    Verdict.requireFact inp.partiesAgreed
      "Art.39_1:no_mutual_friendly_settlement_agreement"
      "Art.39_1:parties_agreement_fact"
  let vHr :=
    Verdict.requireEvaluative inp.respectForHumanRightsVerified
      "Art.39_1:settlement_contrary_to_respect_for_human_rights"
      (.custom "Art.39_1:friendly_settlement_human_rights_check")
  let vAbuse := evalArt39ApplicantAbuse inp
  Verdict.allOf [vAgreed, vHr, vAbuse]

/-- Evaluates Committee of Ministers execution supervision under Art. 39 § 4, based
    directly on adoption of the Court's Art. 39 § 3 friendly-settlement strike-out
    decision (independent of whether pre-settlement confidentiality status is unknown). -/
def evalArt39CmSupervision (inp : Art39FriendlySettlementInput) : Verdict :=
  Verdict.requireFact inp.strikeOutDecisionAdopted
    "Art.39_4:no_friendly_settlement_strikeout_decision_adopted"
    "Art.39_4:strikeout_decision_adoption_fact"

/-- Under Art. 39 § 4, an adopted friendly-settlement strike-out decision ALWAYS triggers
    transmission to the Committee of Ministers for supervision of execution of its terms. -/
def art39TriggersCmSupervision (inp : Art39FriendlySettlementInput) : Bool :=
  inp.strikeOutDecisionAdopted == TriBool.yes

/-! ### 5. Art. 41 Just Satisfaction & Rule 60 (*Nagmetov v. Russia* [GC]) -/

/-- Input for evaluating an Art. 41 just satisfaction award under Rule 60 §§ 1–3
    and *Nagmetov v. Russia* [GC] (30 March 2017, §§ 74–92). -/
structure Art41JustSatisfactionInput where
  /-- Prerequisite 1: Court found a violation of the Convention or Protocols (Art. 41). -/
  violationFound                       : TriBool
  /-- Prerequisite 2: Internal law allows full reparation (`.no` means only partial or no
      reparation is possible domestically, triggering Art. 41). -/
  internalLawAllowsFullReparation      : TriBool
  /-- Prerequisite 3: Causal link between the violation found and the alleged damage. -/
  causalLink                           : TriBool
  /-- Rule 60 §§ 1–2: Specific itemized claim submitted within the time-limit fixed for
      observations on the merits. -/
  timelyItemizedRule60Claim            : TriBool
  /-- Rule 60 § 2: Relevant supporting documents submitted with the itemized claim. -/
  supportingDocumentsSubmitted         : TriBool := .yes
  /-- Rule 60 § 2: President of the Chamber directed otherwise or extended the time-limit. -/
  presidentDirectedOtherwiseOrExtended : TriBool := .no
  /-- Rule 60 § 3: Partial non-compliance (rather than total failure), engaging the
      Chamber's discretion to reject claims "in whole or in part". -/
  partialRule60NonCompliance           : Bool := false
  /-- *Nagmetov* [GC] cumulative prong 1: Applicant clearly expressed a wish for just
      satisfaction (e.g. in the application form). -/
  applicantExpressedWishForJs          : TriBool := .unknown
  /-- *Nagmetov* [GC] cumulative prong 2: Applicant waived or relinquished just satisfaction
      (`.no` required for an exceptional *Nagmetov* ex officio award). -/
  applicantWaivedJs                    : TriBool := .unknown
  /-- *Nagmetov* [GC] cumulative prong 3: Compelling reasons / exceptional gravity justifying
      an ex officio non-pecuniary award (evaluative). -/
  compellingReasonsForExOfficioAward   : TriBool := .unknown
  /-- Art. 41 "if necessary" & equitable quantum evaluation (evaluative open texture). -/
  necessityAndEquitableQuantum         : TriBool
  deriving DecidableEq, Repr

private def evalArt41Rule60 (r : RemediesReading) (inp : Art41JustSatisfactionInput) : Verdict :=
  match inp.timelyItemizedRule60Claim with
  | .yes =>
    match inp.supportingDocumentsSubmitted with
    | .yes => Verdict.mkSat
    | .unknown => Verdict.mkMissing "Rule60_2:supporting_documents_fact"
    | .no =>
      match inp.presidentDirectedOtherwiseOrExtended with
      | .yes =>
        Verdict.mkOpenTexture (.custom "Rule60_2:president_directed_otherwise_or_extended_deadline")
      | .unknown =>
        Verdict.mkMissing "Rule60:president_extension_or_direction_fact"
      | .no =>
        Verdict.mkOpenTexture (.custom "rule60_3_chamber_discretion_whole_or_part")
  | .unknown => Verdict.mkMissing "Rule60:itemized_claim_submission_fact"
  | .no =>
    match inp.presidentDirectedOtherwiseOrExtended with
    | .yes =>
      Verdict.mkOpenTexture (.custom "Rule60_2:president_directed_otherwise_or_extended_deadline")
    | .unknown =>
      Verdict.mkMissing "Rule60:president_extension_or_direction_fact"
    | .no =>
      if inp.partialRule60NonCompliance then
        Verdict.mkOpenTexture (.custom "rule60_3_chamber_discretion_whole_or_part")
      else if r.allowExOfficioArt41NonPecuniary then
        let vWish :=
          Verdict.requireFact inp.applicantExpressedWishForJs
            "Nagmetov:no_expressed_wish_for_just_satisfaction"
            "Nagmetov:expressed_wish_fact"
        let vNoWaiver :=
          match inp.applicantWaivedJs with
          | .no => Verdict.mkSat
          | .yes => Verdict.mkViol "Nagmetov:applicant_waived_just_satisfaction"
          | .unknown => Verdict.mkMissing "Nagmetov:waiver_fact"
        let vCompelling :=
          Verdict.requireEvaluative inp.compellingReasonsForExOfficioAward
            "Nagmetov:no_compelling_reasons_for_ex_officio_award"
            (.custom "Nagmetov:compelling_reasons_exceptional_gravity")
        Verdict.allOf [vWish, vNoWaiver, vCompelling]
      else
        Verdict.mkViol "Rule60_1_3:missing_timely_itemized_just_satisfaction_claim"

/-- Evaluates whether an Art. 41 just satisfaction award is legally grounded.
    - Violation finding, lack of full domestic reparation, and causal link are invariant
      across all 16 readings.
    - Rule 60 §§ 2–3 requires itemized claims AND supporting documents within the fixed
      deadline unless the President of the Chamber directs otherwise:
      * If `presidentDirectedOtherwiseOrExtended = .unknown` on non-compliance, preserves
        `.missingFact "Rule60:president_extension_or_direction_fact"` (never silently `.viol`).
      * Under Rule 60 § 3 ("the Chamber may reject the claims in whole or in part"),
        when a timely itemized claim was filed without all supporting documents (or partial
        non-compliance occurred), preserves `openTexture (.custom "rule60_3_chamber_discretion_whole_or_part")`
        without restricting discretion to `partialRule60NonCompliance = true`.
    - Upon complete failure to submit any timely itemized claim (without President direction
      or partial non-compliance), strict reading rejects the claim (`.viol`), whereas
      *Nagmetov* [GC] reading (`allowExOfficioArt41NonPecuniary`) evaluates the cumulative
      criteria: expressed wish + non-waiver + causal link + compelling reasons / exceptional
      gravity (`openTexture` when evaluative). -/
def evalArt41JustSatisfaction (r : RemediesReading) (inp : Art41JustSatisfactionInput) : Verdict :=
  let vViol :=
    Verdict.requireFact inp.violationFound
      "Art.41:no_convention_violation_found"
      "Art.41:violation_finding_fact"
  let vDom :=
    match inp.internalLawAllowsFullReparation with
    | .no => Verdict.mkSat
    | .yes => Verdict.mkViol "Art.41:internal_law_allows_full_reparation"
    | .unknown => Verdict.mkMissing "Art.41:internal_law_reparation_scope_fact"
  let vCausal :=
    Verdict.requireFact inp.causalLink
      "Art.41:no_causal_link_between_violation_and_damage"
      "Art.41:causal_link_fact"
  let vRule60 := evalArt41Rule60 r inp
  let vEquitable :=
    Verdict.requireEvaluative inp.necessityAndEquitableQuantum
      "Art.41:just_satisfaction_not_necessary_finding_sufficient"
      (.custom "Art.41:necessity_and_equitable_quantum")
  Verdict.allOf [vViol, vDom, vCausal, vRule60, vEquitable]

/-! ### 6. Art. 43 Grand Chamber Referral, Art. 44 Finality & Art. 30 Relinquishment
        (Rules 72–73; Protocol No. 15 Arts. 3 & 8 § 2 effective `2021-08-01`) -/

/-- Exact 3-month deadline for Art. 43 § 1 / Rule 73 § 1 Grand Chamber referral requests,
    computed via `SimpleDate.addMonths 3` from the Chamber judgment delivery date. -/
def art43ReferralDeadline (chamberJudgmentDate : SimpleDate) : SimpleDate :=
  chamberJudgmentDate.addMonths 3

/-- Corresponding 3-month Chamber finality date under Art. 44 § 2(b) as recorded in official
    ECtHR practice (e.g. *Sarac v. Denmark*: Chamber judgment `2024-04-09` -> final on
    `2024-07-09` once the 3-month referral window closes without referral). -/
def art44ChamberFinalityDate (chamberJudgmentDate : SimpleDate) : SimpleDate :=
  chamberJudgmentDate.addMonths 3

/-- Pure timeliness evaluation for an Art. 43 § 1 referral request.
    Guards invalid Gregorian dates AND inverted dates (`requestDate < judgmentDate`)
    by returning `.undet (.missingFact ...)`. Preserves last-day filing on
    `art43ReferralDeadline chamberJudgmentDate`. -/
def evalArt43Timeliness (chamberJudgmentDate referralRequestDate : SimpleDate) : Verdict :=
  if !(chamberJudgmentDate.isValid && referralRequestDate.isValid) then
    Verdict.mkMissing "Art.43_1:invalid_gregorian_date"
  else if referralRequestDate.lt chamberJudgmentDate then
    Verdict.mkMissing "Art.43_1:inverted_date_request_before_judgment"
  else if referralRequestDate.le (art43ReferralDeadline chamberJudgmentDate) then
    Verdict.mkSat
  else
    Verdict.mkViol "Art.43_1:referral_request_outside_three_month_deadline"

/-- Input for full Art. 43 / Rule 73 Grand Chamber referral evaluation. -/
structure Art43ReferralInput where
  chamberJudgmentDate                     : SimpleDate
  referralRequestDate                     : SimpleDate
  /-- Request lodged by a party to the case (Art. 43 § 1). -/
  requestedByParty                        : TriBool
  /-- Rule 73 § 1: written request filed at the Registry specifying the serious question
      of interpretation/application or serious issue of general importance. -/
  writtenRequestSpecifyingSeriousQuestion : TriBool := .yes
  /-- Art. 43 § 2 prong 1: serious question affecting interpretation or application of ECHR. -/
  seriousQuestionInterp                   : TriBool
  /-- Art. 43 § 2 prong 2: serious issue of general importance. -/
  seriousIssueGeneralImp                  : TriBool
  deriving DecidableEq, Repr

/-- Evaluates an Art. 43 / Rule 73 Grand Chamber referral request (timeliness + party standing +
    Rule 73 § 1 written statement specifying the serious question + five-judge panel criteria). -/
def evalArt43Referral (inp : Art43ReferralInput) : Verdict :=
  let vTime := evalArt43Timeliness inp.chamberJudgmentDate inp.referralRequestDate
  let vParty :=
    Verdict.requireFact inp.requestedByParty
      "Art.43_1:requester_not_party_to_case"
      "Art.43_1:party_standing_fact"
  let vWritten :=
    Verdict.requireFact inp.writtenRequestSpecifyingSeriousQuestion
      "Rule73_1:missing_written_request_specifying_serious_question"
      "Rule73_1:written_request_statement_fact"
  let vSubstantive :=
    (Verdict.requireEvaluative inp.seriousQuestionInterp
      "Art.43_2:no_serious_question_of_interpretation_or_application"
      (.custom "Art.43_2:serious_question_interpretation_application")).or
    (Verdict.requireEvaluative inp.seriousIssueGeneralImp
      "Art.43_2:no_serious_issue_of_general_importance"
      (.custom "Art.43_2:serious_issue_general_importance"))
  Verdict.allOf [vTime, vParty, vWritten, vSubstantive]

/-- Chamber or Grand Chamber formation for Art. 44 finality analysis. -/
inductive JudgmentFormation where
  | grandChamber
  | chamber
  deriving DecidableEq, Repr

/-- Finality status under Art. 44 §§ 1–2. -/
inductive FinalityStatus where
  | finalImmediateGrandChamber_Art44_1
  | finalByPartiesWaiver_Art44_2a
  | finalByThreeMonthExpiry_Art44_2b
  | finalByPanelRejection_Art44_2c
  | notYetFinal
  | undeterminedInvalidDates
  | inconsistentReferralFacts
  deriving DecidableEq, Repr

/-- Input for determining judgment finality under Art. 44. -/
structure Art44FinalityInput where
  formation                        : JudgmentFormation
  judgmentDate                     : SimpleDate
  evaluationDate                   : SimpleDate
  /-- Art. 44 § 2(a): parties declared they will not request Grand Chamber referral. -/
  partiesDeclaredNoReferral        : Bool
  /-- Whether a referral request was filed within the 3-month period. -/
  referralRequestedInTime          : Bool
  /-- Art. 44 § 2(c): five-judge panel rejected the Art. 43 referral request. -/
  panelRejectedReferral            : Bool
  /-- When `evaluationDate == art44ChamberFinalityDate judgmentDate` (exact 3-month date,
      e.g. *Sarac v. Denmark* `2024-04-09` -> `2024-07-09`), `true` denotes that the 3-month
      filing window has closed at end-of-day without referral (matching official HUDOC
      finality dates), whereas `false` models intra-day while last-day Art. 43 filing
      remains open. -/
  threeMonthWindowClosedOnDeadline : Bool := true
  deriving DecidableEq, Repr

/-- Evaluates judgment finality under Art. 44 §§ 1–2.
    - Validates Gregorian date validity and chronological order (`judgmentDate ≤ evaluationDate`)
      for BOTH Grand Chamber AND Chamber formations.
    - Guards mutually inconsistent Chamber referral booleans (`partiesDeclaredNoReferral &&
      referralRequestedInTime` or `panelRejectedReferral && !referralRequestedInTime`).
    - Aligns Chamber 3-month finality with official ECtHR practice (*Sarac v. Denmark*) via
      `art44ChamberFinalityDate` + `threeMonthWindowClosedOnDeadline`. -/
def evalArt44Finality (inp : Art44FinalityInput) : FinalityStatus :=
  if !(validOrderedDates inp.judgmentDate inp.evaluationDate) then
    .undeterminedInvalidDates
  else
    match inp.formation with
    | .grandChamber => .finalImmediateGrandChamber_Art44_1
    | .chamber =>
      if (inp.partiesDeclaredNoReferral && inp.referralRequestedInTime) ||
         (inp.panelRejectedReferral && !inp.referralRequestedInTime) then
        .inconsistentReferralFacts
      else if inp.partiesDeclaredNoReferral then
        .finalByPartiesWaiver_Art44_2a
      else if inp.referralRequestedInTime then
        if inp.panelRejectedReferral then .finalByPanelRejection_Art44_2c
        else .notYetFinal
      else
        let deadline := art44ChamberFinalityDate inp.judgmentDate
        if deadline.lt inp.evaluationDate then
          .finalByThreeMonthExpiry_Art44_2b
        else if inp.evaluationDate == deadline && inp.threeMonthWindowClosedOnDeadline then
          .finalByThreeMonthExpiry_Art44_2b
        else
          .notYetFinal

/-- Predicate: is the judgment legally final under Art. 44? -/
def FinalityStatus.isFinal : FinalityStatus → Bool
  | .finalImmediateGrandChamber_Art44_1 => true
  | .finalByPartiesWaiver_Art44_2a      => true
  | .finalByThreeMonthExpiry_Art44_2b   => true
  | .finalByPanelRejection_Art44_2c     => true
  | .notYetFinal                        => false
  | .undeterminedInvalidDates           => false
  | .inconsistentReferralFacts          => false

/-- Rule 72 §§ 1–2 relinquishment modality:
    - Rule 72 § 2: mandatory relinquishment ("the Chamber shall relinquish jurisdiction")
      where resolution of a question might have a result inconsistent with the Court's case-law.
    - Rule 72 § 1: discretionary relinquishment ("the Chamber may relinquish jurisdiction")
      for a serious question affecting interpretation of the Convention or Protocols. -/
inductive Rule72RelinquishmentModality where
  | mandatory_Rule72_2
  | discretionary_Rule72_1
  | notTriggered
  | undetermined
  deriving DecidableEq, Repr

/-- Input for Art. 30 / Rule 72 relinquishment of jurisdiction by a Chamber in favour of
    the Grand Chamber, encoding Protocol No. 15 Art. 3 (`2021-08-01`) AND Protocol No. 15
    Art. 8 § 2 transitional exception plus Rule 72 §§ 1–3. -/
structure Art30RelinquishmentInput where
  /-- Date of the Chamber's relinquishment decision. -/
  relinquishmentDate               : SimpleDate
  /-- Must occur before the Chamber has rendered its judgment (Art. 30). -/
  beforeChamberJudgment            : TriBool
  /-- Rule 72 § 1 trigger (discretionary): serious question affecting interpretation
      of the Convention or its Protocols. -/
  seriousQuestionInterp            : TriBool
  /-- Rule 72 § 2 trigger (mandatory): resolution of a question before the Chamber might
      have a result inconsistent with the Court's prior case-law. -/
  inconsistentWithCaseLaw          : TriBool
  /-- Rule 72 § 3: parties notified of the Chamber's intention to relinquish and granted
      the two-week period to submit written observations. -/
  rule72_3NoticeAndTwoWeekPeriod   : TriBool := .yes
  /-- Did a party object to relinquishment?
      Vetoed relinquishment BEFORE `2021-08-01`; abolished on `2021-08-01` by Protocol 15
      Art. 3, subject to the Protocol 15 Art. 8 § 2 transitional exception below. -/
  partyObjected                    : TriBool
  /-- Protocol No. 15 Art. 8 § 2 transitional exception: whether a party had ALREADY
      objected prior to `2021-08-01` to a Chamber relinquishment proposal in this pending
      case. If `true`, the old party veto STILL governs even after `2021-08-01`. -/
  partyObjectedBeforeProtocol15Eif : Bool := false
  deriving DecidableEq, Repr

/-- Classifies whether relinquishment is mandatory under Rule 72 § 2 (potential case-law
    inconsistency — unconditionally mandatory per Rule 72 § 2), discretionary under Rule 72 § 1
    (serious question of interpretation), not triggered, or undetermined. -/
def rule72RelinquishmentModality (inp : Art30RelinquishmentInput) : Rule72RelinquishmentModality :=
  match inp.inconsistentWithCaseLaw with
  | .yes => .mandatory_Rule72_2
  | .unknown => .undetermined
  | .no =>
    match inp.seriousQuestionInterp with
    | .yes => .discretionary_Rule72_1
    | .unknown => .undetermined
    | .no => .notTriggered

/-- Evaluates whether a Chamber's relinquishment of jurisdiction under Art. 30 / Rule 72 is
    valid, enforcing:
    - Date validity, pre-judgment timing, and Rule 72 § 3 notice/two-week observation period;
    - Rule 72 § 1 (serious interpretation question) or Rule 72 § 2 (mandatory relinquishment
      upon potential case-law inconsistency);
    - Protocol No. 15 Art. 3 (`2021-08-01`) abolition of party veto AND Protocol No. 15
      Art. 8 § 2 transitional preservation of pre-EIF party objections. -/
def evalArt30Relinquishment (inp : Art30RelinquishmentInput) : Verdict :=
  if !inp.relinquishmentDate.isValid then
    Verdict.mkMissing "Art.30:invalid_relinquishment_date"
  else
    let vTiming :=
      Verdict.requireFact inp.beforeChamberJudgment
        "Art.30:chamber_already_rendered_judgment"
        "Art.30:before_judgment_timing_fact"
    let vNotice :=
      Verdict.requireFact inp.rule72_3NoticeAndTwoWeekPeriod
        "Rule72_3:missing_party_notice_or_two_week_observation_period"
        "Rule72_3:notice_and_two_week_period_fact"
    let vRule72_1 :=
      Verdict.requireEvaluative inp.seriousQuestionInterp
        "Art.30+Rule72_1:no_serious_interpretation_question"
        (.custom "Art.30+Rule72_1:serious_interpretation_question")
    let vRule72_2 :=
      Verdict.requireEvaluative inp.inconsistentWithCaseLaw
        "Art.30+Rule72_2:no_case_law_inconsistency"
        (.custom "Art.30+Rule72_2:case_law_inconsistency_assessment")
    let vTrigger := vRule72_1.or vRule72_2
    let vPartyVeto :=
      if inp.partyObjectedBeforeProtocol15Eif then
        -- Protocol 15 Art. 8 § 2 transitional rule: objection lodged before 2021-08-01
        -- preserves the party veto even if relinquishment is decided on/after 2021-08-01
        Verdict.mkViol "Art.30+P15_Art8_2:pre_eif_party_objection_preserves_veto"
      else if inp.relinquishmentDate.lt protocol15EntryIntoForce then
        -- Pre-Protocol 15 regime (before 2021-08-01): party objection vetoed relinquishment
        match inp.partyObjected with
        | .no => Verdict.mkSat
        | .yes => Verdict.mkViol "Art.30_pre_P15:party_objection_vetoed_relinquishment"
        | .unknown => Verdict.mkMissing "Art.30_pre_P15:party_objection_fact"
      else
        -- Post-Protocol 15 Art. 3 regime (on or after 2021-08-01, no pre-EIF objection):
        -- party veto abolished
        Verdict.mkSat
    Verdict.allOf [vTiming, vNotice, vTrigger, vPartyVeto]

/-! ### 7. Art. 46 Binding Force, Execution, Pilot Judgments (Rule 61)
        & Infringement Proceedings (Art. 46 §§ 3–5)
        (*Ilgar Mammadov v. Azerbaijan* [GC]; *Kavala v. Türkiye* [GC];
         *Broniowski v. Poland* [GC]) -/

/-- Input for evaluating Committee of Ministers referral competence under Art. 46 § 3
    (question of interpretation) or Art. 46 § 4 (infringement proceedings). -/
structure Art46CmReferralInput where
  /-- Judgment must be final under Art. 44. -/
  judgmentFinal            : TriBool
  /-- `true` = Art. 46 § 4 infringement referral; `false` = Art. 46 § 3 interpretation referral. -/
  isInfringementProceeding : Bool
  /-- For Art. 46 § 3: execution hindered by a problem of interpretation.
      For Art. 46 § 4: CM considers the State refuses to abide by the final judgment. -/
  cmSubstantiveTrigger     : TriBool
  /-- Art. 46 § 4 ONLY: formal notice served on the respondent Party prior to referral. -/
  formalNoticeServed       : TriBool
  /-- Number of CM representatives voting in favour of referral. -/
  cmVotesFor               : Nat
  /-- Total number of representatives entitled to sit on the Committee of Ministers. -/
  cmEntitledTotal          : Nat
  deriving DecidableEq, Repr

/-- Evaluates procedural validity of a Committee of Ministers referral under Art. 46 §§ 3–4.
    Invalid vote tallies (`cmEntitledTotal == 0` or `cmVotesFor > cmEntitledTotal`) return
    `.undet (.missingFact "Art46:invalid_cm_vote_count")` rather than a false majority violation. -/
def evalArt46CmReferral (inp : Art46CmReferralInput) : Verdict :=
  let vFinal :=
    Verdict.requireFact inp.judgmentFinal
      "Art.46:judgment_not_final"
      "Art.46:judgment_finality_fact"
  let vTrigger :=
    Verdict.requireEvaluative inp.cmSubstantiveTrigger
      (if inp.isInfringementProceeding then "Art.46_4:no_refusal_to_abide_found_by_cm"
       else "Art.46_3:no_interpretation_hindrance_found_by_cm")
      (.custom (if inp.isInfringementProceeding then "Art.46_4:cm_refusal_assessment"
                else "Art.46_3:cm_interpretation_hindrance_assessment"))
  let vNotice :=
    if inp.isInfringementProceeding then
      Verdict.requireFact inp.formalNoticeServed
        "Art.46_4:missing_formal_notice_to_respondent_party"
        "Art.46_4:formal_notice_fact"
    else
      Verdict.mkSat
  let vMajority :=
    if inp.cmEntitledTotal == 0 || inp.cmVotesFor > inp.cmEntitledTotal then
      Verdict.mkMissing "Art46:invalid_cm_vote_count"
    else if cmTwoThirdsMajority inp.cmVotesFor inp.cmEntitledTotal then
      Verdict.mkSat
    else
      Verdict.mkViol
        (if inp.isInfringementProceeding then "Art.46_4:cm_two_thirds_majority_not_met"
         else "Art.46_3:cm_two_thirds_majority_not_met")
  Verdict.allOf [vFinal, vTrigger, vNotice, vMajority]

/-- Input for evaluating substantive State compliance with Art. 46 § 1 binding force
    and Art. 46 § 4 infringement thresholds. -/
structure Art46ExecutionInput where
  /-- Final judgment binding the respondent State (Art. 46 § 1). -/
  judgmentFinal                    : TriBool
  /-- Payment of any awarded Art. 41 just satisfaction (`.yes` also when no monetary award
      was ordered and thus no unpaid sum exists). -/
  justSatisfactionPaid             : TriBool
  /-- Individual measures (`restitutio in integrum`, e.g., release from detention
      after Art. 5 + Art. 18 finding) adopted in good faith. -/
  individualMeasuresComplied       : TriBool
  /-- General measures to address structural/systemic recurrence adopted in good faith. -/
  generalMeasuresComplied          : TriBool
  /-- Prolonged bad-faith inertia specifically regarding required general measures.
      NEVER weakens Art. 46 § 1 compliance; escalates the Art. 46 § 4 infringement trigger. -/
  generalMeasuresProlongedBadFaith : Bool := false
  deriving DecidableEq, Repr

/-- Evaluates State compliance with Art. 46 § 1 binding force (separated from the Art. 46 § 4
    infringement-proceeding threshold). Whenever `judgmentFinal = .yes` and
    `generalMeasuresComplied = .no`, Art. 46 § 1 is ALWAYS `.viol` regardless of
    `generalMeasuresProlongedBadFaith` (which escalates the violation label, never downgrades it). -/
def evalArt46_1Compliance (inp : Art46ExecutionInput) : Verdict :=
  match inp.judgmentFinal with
  | .no => Verdict.mkSat
  | .unknown => Verdict.mkMissing "Art.46_1:judgment_finality_fact"
  | .yes =>
    let vJs :=
      Verdict.requireFact inp.justSatisfactionPaid
        "Art.46_1:just_satisfaction_unpaid"
        "Art.46_1:just_satisfaction_payment_fact"
    let vInd :=
      Verdict.requireFact inp.individualMeasuresComplied
        "Art.46_1:failure_to_adopt_individual_measures_restitutio"
        "Art.46_1:individual_measures_compliance_fact"
    let vGen :=
      match inp.generalMeasuresComplied with
      | .yes => Verdict.mkSat
      | .no =>
        if inp.generalMeasuresProlongedBadFaith then
          Verdict.mkViol "Art.46_1:prolonged_bad_faith_failure_to_adopt_general_measures"
        else
          Verdict.mkViol "Art.46_1:failure_to_adopt_general_measures"
      | .unknown => Verdict.mkOpenTexture (.custom "Art.46_1:general_measures_adequacy")
    Verdict.allOf [vJs, vInd, vGen]

/-- Evaluates the substantive Art. 46 § 4 infringement-proceeding threshold on a final judgment
    referred by the Committee of Ministers.
    - Non-final judgment NEVER yields `.sat` (returns `missingFact`).
    - Defiance of individual measures (`individualMeasuresComplied = .no`) or unpaid just
      satisfaction (`justSatisfactionPaid = .no`) yields `.viol` across all 16 readings.
    - For general measures (`generalMeasuresComplied = .no`), prolonged bad faith
      (`generalMeasuresProlongedBadFaith = true`) ESCALATES to `.viol` under
      `r.treatSystemicFailureAsInfringementTrigger = true` and yields evaluative
      `openTexture` under `false` (never downgrading a violation). -/
def evalArt46_4Infringement (r : RemediesReading) (inp : Art46ExecutionInput) : Verdict :=
  match inp.judgmentFinal with
  | .no => Verdict.mkMissing "Art.46_4:judgment_not_final_no_infringement_jurisdiction"
  | .unknown => Verdict.mkMissing "Art.46_4:judgment_finality_fact"
  | .yes =>
    let vJs :=
      Verdict.requireFact inp.justSatisfactionPaid
        "Art.46_4:just_satisfaction_unpaid_infringement"
        "Art.46_4:just_satisfaction_payment_fact"
    let vInd :=
      Verdict.requireFact inp.individualMeasuresComplied
        "Art.46_4:failure_to_adopt_individual_measures_restitutio"
        "Art.46_4:individual_measures_compliance_fact"
    let vGen :=
      match inp.generalMeasuresComplied with
      | .yes => Verdict.mkSat
      | .no =>
        if inp.generalMeasuresProlongedBadFaith && r.treatSystemicFailureAsInfringementTrigger then
          Verdict.mkViol "Art.46_4:prolonged_bad_faith_systemic_refusal_infringement"
        else if inp.generalMeasuresProlongedBadFaith then
          Verdict.mkOpenTexture (.custom "Art.46_4:systemic_failure_infringement_threshold")
        else
          Verdict.mkOpenTexture (.custom "Art.46_4:general_measures_execution_margin")
      | .unknown => Verdict.mkOpenTexture (.custom "Art.46_4:general_measures_adequacy")
    Verdict.allOf [vJs, vInd, vGen]

/-- Typed outcome of Grand Chamber Art. 46 § 4 infringement proceedings, strictly gated
    on a valid Committee of Ministers Art. 46 § 4 referral of a final judgment. -/
inductive Art46_4JudgmentOutcome where
  | violationOfArt46_1Found
  | noViolationOfArt46_1Found
  | referralInadmissibleOrNonFinal
  | undetermined
  deriving DecidableEq, Repr

/-- Evaluates a Grand Chamber Art. 46 § 4 infringement judgment. Because both a valid
    Art. 46 § 4 CM referral AND `exec.judgmentFinal = .yes` are strictly required before
    reaching `.noViolationOfArt46_1Found`, a non-final judgment can NEVER be routed to
    Art. 46 § 5 closure. -/
def evalArt46_4InfringementJudgment (r : RemediesReading)
    (ref : Art46CmReferralInput) (exec : Art46ExecutionInput) : Art46_4JudgmentOutcome :=
  if !ref.isInfringementProceeding then
    .referralInadmissibleOrNonFinal
  else
    match (evalArt46CmReferral ref).status, exec.judgmentFinal with
    | _, .no => .referralInadmissibleOrNonFinal
    | .viol, _ => .referralInadmissibleOrNonFinal
    | .sat, .yes =>
      match (evalArt46_4Infringement r exec).status with
      | .viol => .violationOfArt46_1Found
      | .sat  => .noViolationOfArt46_1Found
      | .undet | .conf => .undetermined
    | _, _ => .undetermined

/-- Institutional consequence under Art. 46 § 5 following the Grand Chamber's ruling
    on an Art. 46 § 4 infringement referral. -/
inductive Art46_5Outcome where
  | referToCmForMeasures
  | referToCmForClosure
  | noArt46_5ReferralInadmissible
  | pendingFurtherDetermination
  deriving DecidableEq, Repr

/-- Maps the typed `Art46_4JudgmentOutcome` to the exact Art. 46 § 5 consequence.
    Strictly takes an `Art46_4JudgmentOutcome` (never a raw `Verdict`), ensuring that
    a non-final judgment can NEVER be routed to `.referToCmForClosure`. -/
def art46_5Consequence : Art46_4JudgmentOutcome → Art46_5Outcome
  | .violationOfArt46_1Found        => .referToCmForMeasures
  | .noViolationOfArt46_1Found      => .referToCmForClosure
  | .referralInadmissibleOrNonFinal => .noArt46_5ReferralInadmissible
  | .undetermined                   => .pendingFurtherDetermination

/-- Input for Rule 61 pilot-judgment procedure (*Broniowski v. Poland* [GC] precursor,
    codified in Rule 61 of the Rules of Court in 2011). -/
structure Rule61PilotJudgmentInput where
  /-- Rule 61 § 1: structural or systemic problem / dysfunction giving rise or likely
      to give rise to similar applications. -/
  structuralOrSystemicProblem : TriBool
  /-- Rule 61 § 2(a): Court first sought the views of the parties on systemic problem
      and suitability of pilot-judgment procedure. -/
  partiesViewsSought          : TriBool
  /-- Rule 61 § 3: operative provisions identify both nature of systemic problem and
      type of domestic remedial measures required. -/
  operativeMeasuresIdentified : TriBool
  /-- Whether similar clone applications were adjourned under Rule 61 § 6(a). -/
  cloneApplicationsAdjourned  : Bool := false
  /-- Whether the State complied with the operative provisions within the specified time
      (Rule 61 § 8). -/
  stateCompliedWithPilot      : TriBool := .unknown
  /-- Rule 61 § 8 exception ("Subject to any decision to the contrary"):
      `.yes` defeats mandatory resumption of adjourned clone applications;
      `.unknown` yields a factual gap (`missingFact`) as to whether the Court issued
      a decision to the contrary. -/
  courtDecidedOtherwise       : TriBool := .no
  deriving DecidableEq, Repr

/-- Evaluates whether the procedural and substantive requirements for adopting a Rule 61
    pilot judgment are satisfied. -/
def evalRule61PilotJudgment (inp : Rule61PilotJudgmentInput) : Verdict :=
  let vSys :=
    Verdict.requireEvaluative inp.structuralOrSystemicProblem
      "Rule61_1:no_structural_or_systemic_problem"
      (.custom "Rule61_1:systemic_dysfunction_assessment")
  let vViews :=
    Verdict.requireFact inp.partiesViewsSought
      "Rule61_2a:parties_views_not_sought_prior_to_pilot"
      "Rule61_2a:parties_views_fact"
  let vOp :=
    Verdict.requireFact inp.operativeMeasuresIdentified
      "Rule61_3:operative_remedial_measures_not_identified"
      "Rule61_3:operative_provisions_fact"
  Verdict.allOf [vSys, vViews, vOp]

/-- Under Rule 61 § 8, if clone applications were adjourned and the State fails to comply
    with the operative provisions of the pilot judgment, the Court resumes examination of
    the adjourned clone applications — SUBJECT TO ANY DECISION TO THE CONTRARY
    (`courtDecidedOtherwise`).
    - `.sat`: mandatory resumption applies.
    - `.viol`: resumption does not apply (no adjourned clones, State complied, or Court decided otherwise).
    - `.undet`: compliance or contrary-decision status is undetermined. -/
def evalRule61CloneResumption (inp : Rule61PilotJudgmentInput) : Verdict :=
  if !inp.cloneApplicationsAdjourned then
    Verdict.mkViol "Rule61_8:no_adjourned_clone_applications"
  else
    let vNonComp :=
      match inp.stateCompliedWithPilot with
      | .no => Verdict.mkSat
      | .yes => Verdict.mkViol "Rule61_8:state_complied_with_pilot_judgment"
      | .unknown => Verdict.mkMissing "Rule61_8:pilot_compliance_fact"
    let vNoContrary :=
      match inp.courtDecidedOtherwise with
      | .no => Verdict.mkSat
      | .yes => Verdict.mkViol "Rule61_8:court_decided_otherwise_defeats_resumption"
      | .unknown => Verdict.mkMissing "Rule61_8:court_decision_otherwise_fact"
    Verdict.allOf [vNonComp, vNoContrary]

/-! ### 8. Protocol No. 16 Advisory Opinions (Arts. 1–5, 7–8, 10; Rules 92–94) -/

/-- Input for a Protocol No. 16 advisory opinion request. -/
structure Protocol16RequestInput where
  /-- Protocol No. 16 Arts. 7–8: Protocol No. 16 has been signed, ratified, AND entered
      into force for the High Contracting Party concerned. -/
  protocol16InForceForState           : TriBool
  /-- Is the requesting court/tribunal designated under Protocol No. 16 Art. 10? -/
  designatedHighestCourt              : TriBool
  /-- P16 Art. 1 § 2: requested strictly in the context of a pending domestic case. -/
  pendingDomesticCase                 : TriBool
  /-- P16 Art. 1 § 1: question of principle relating to interpretation/application of ECHR rights. -/
  questionOfPrinciple                 : TriBool
  /-- P16 Art. 1 § 3 & Rule 92 § 2.1: reasoned request setting out relevant legal and
      factual background of the pending case. -/
  reasonedWithLegalFactualBackground  : TriBool
  /-- Rule 92 § 2.1: accompanying supporting legal and factual material (relevant domestic
      legal provisions, issues raised, summary of parties' contentions, and requesting court's views). -/
  rule92_2_1SupportingMaterial        : TriBool
  /-- Rule 92 § 2.2: requesting court or tribunal submitted any further documents of
      relevance to the legal and factual background of the pending case. -/
  additionalRelevantDocumentsProvided : TriBool
  /-- Rule 92 § 2.3: requesting court or tribunal notified the Registrar of the withdrawal
      of its request (on receipt of such notification the Court shall discontinue the proceedings). -/
  requestWithdrawnByRequestingCourt   : TriBool
  /-- Rule 93 §§ 3–5: whether the five-judge Panel accepted the request for a Grand Chamber
      advisory opinion (`.no` = Panel refused with reasons under Rule 93 § 4; `.unknown` = pending). -/
  panelAcceptedRequest                : TriBool := .unknown
  /-- Rule 94 §§ 1, 7: whether the Grand Chamber has delivered the advisory opinion following
      Panel acceptance. -/
  grandChamberDeliveredOpinion        : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Evaluates admissibility/competence and procedural continuation of a Protocol No. 16
    advisory opinion request under Protocol No. 16 Arts. 1, 7–8, 10 and Rule 92 §§ 2.1–2.3.
    - If `requestWithdrawnByRequestingCourt = .yes` (Rule 92 § 2.3), proceedings are
      immediately terminated / discontinued (`Verdict.mkViol "Rule92_2_3:request_withdrawn_proceedings_discontinued"`).
    - If `requestWithdrawnByRequestingCourt = .unknown`, preserves a `missingFact` gap.
    - Enforces `additionalRelevantDocumentsProvided` (Rule 92 § 2.2) alongside Arts. 1, 7–8, 10
      and Rule 92 § 2.1. -/
def evalProtocol16Request (inp : Protocol16RequestInput) : Verdict :=
  match inp.requestWithdrawnByRequestingCourt with
  | .yes => Verdict.mkViol "Rule92_2_3:request_withdrawn_proceedings_discontinued"
  | _ =>
    let vInForce :=
      Verdict.requireFact inp.protocol16InForceForState
        "P16_Arts7_8:protocol16_not_in_force_for_state"
        "P16_Arts7_8:entry_into_force_fact"
    let vHigh :=
      Verdict.requireFact inp.designatedHighestCourt
        "P16_Art1_10:court_not_designated_highest_tribunal"
        "P16_Art1_10:designation_fact"
    let vPend :=
      Verdict.requireFact inp.pendingDomesticCase
        "P16_Art1_2:no_pending_domestic_case"
        "P16_Art1_2:pending_case_fact"
    let vPrin :=
      Verdict.requireEvaluative inp.questionOfPrinciple
        "P16_Art1_1:not_a_question_of_principle"
        (.custom "P16_Art1_1:question_of_principle_threshold")
    let vReas :=
      Verdict.requireFact inp.reasonedWithLegalFactualBackground
        "P16_Art1_3:unreasoned_request_or_missing_background"
        "P16_Art1_3:reasons_and_background_fact"
    let vSupp :=
      Verdict.requireFact inp.rule92_2_1SupportingMaterial
        "Rule92_2_1:missing_supporting_legal_factual_material"
        "Rule92_2_1:supporting_material_fact"
    let vAddDocs :=
      Verdict.requireFact inp.additionalRelevantDocumentsProvided
        "Rule92_2_2:missing_additional_relevant_documents"
        "Rule92_2_2:additional_relevant_documents_fact"
    let vNotWithdrawn :=
      match inp.requestWithdrawnByRequestingCourt with
      | .no => Verdict.mkSat
      | .yes => Verdict.mkViol "Rule92_2_3:request_withdrawn_proceedings_discontinued"
      | .unknown => Verdict.mkMissing "Rule92_2_3:withdrawal_notification_fact"
    Verdict.allOf [vInForce, vHigh, vPend, vPrin, vReas, vSupp, vAddDocs, vNotWithdrawn]

/-- Typed procedural outcome of a Protocol No. 16 advisory-opinion proceeding (Rules 92–94),
    separating request admissibility (`evalProtocol16Request`), five-judge Panel acceptance /
    reasoned refusal (Rule 93 §§ 3–5), Grand Chamber delivery of a non-binding advisory opinion
    (Rule 94 §§ 1, 7 & P16 Art. 5), and Rule 92 § 2.3 discontinuance upon withdrawal. -/
inductive Protocol16ProceedingOutcome where
  | admissiblePendingPanelDecision_Rule93
  | refusedByPanelWithReasons_Rule93_4
  | acceptedPendingGrandChamberOpinion_Rule94
  | advisoryOpinionNonBinding_Rule94
  | discontinuedByWithdrawal_Rule92_2_3
  | requestInadmissible
  | undetermined
  deriving DecidableEq, Repr

/-- Evaluates the Protocol No. 16 proceeding outcome across the three distinct stages:
    (1) Rule 92 § 2.3 withdrawal and `evalProtocol16Request` request competence/admissibility,
    (2) Rule 93 §§ 3–5 five-judge Panel acceptance or reasoned refusal,
    (3) Rule 94 §§ 1, 7 Grand Chamber delivery of the non-binding advisory opinion. -/
def evalProtocol16ProceedingOutcome (inp : Protocol16RequestInput) : Protocol16ProceedingOutcome :=
  match inp.requestWithdrawnByRequestingCourt with
  | .yes => .discontinuedByWithdrawal_Rule92_2_3
  | .no | .unknown =>
    match (evalProtocol16Request inp).status with
    | .sat =>
      match inp.panelAcceptedRequest with
      | .no => .refusedByPanelWithReasons_Rule93_4
      | .unknown => .admissiblePendingPanelDecision_Rule93
      | .yes =>
        match inp.grandChamberDeliveredOpinion with
        | .yes => .advisoryOpinionNonBinding_Rule94
        | .no | .unknown => .acceptedPendingGrandChamberOpinion_Rule94
    | .viol => .requestInadmissible
    | .undet | .conf => .undetermined

/-- Legal bindingness of each Protocol No. 16 proceeding outcome under Protocol No. 16 Art. 5
    ("Advisory opinions shall not be binding."). -/
def protocol16OutcomeIsBinding : Protocol16ProceedingOutcome → Bool
  | .admissiblePendingPanelDecision_Rule93      => false
  | .refusedByPanelWithReasons_Rule93_4         => false
  | .acceptedPendingGrandChamberOpinion_Rule94  => false
  | .advisoryOpinionNonBinding_Rule94           => false
  | .discontinuedByWithdrawal_Rule92_2_3        => false
  | .requestInadmissible                        => false
  | .undetermined                               => false

/-- Legal force of a Protocol No. 16 advisory opinion (Protocol No. 16 Art. 5:
    "Advisory opinions shall not be binding."), derived from `evalProtocol16ProceedingOutcome`
    and `evalProtocol16Request` across all 16 readings. -/
def protocol16OpinionIsBinding (_r : RemediesReading) (inp : Protocol16RequestInput) : Bool :=
  protocol16OutcomeIsBinding (evalProtocol16ProceedingOutcome inp)

/-- Contrast between five-judge Grand Chamber panel refusal duties:
    - Protocol No. 16 Art. 2 § 1 & Rule 93 § 4: panel MUST give reasons for refusal (`true`).
    - Art. 43 & Rule 73 § 2: reasons NEED NOT be given for refusal (`false`). -/
inductive PanelProcedure where
  | art43GrandChamberReferral
  | protocol16AdvisoryOpinion
  deriving DecidableEq, Repr

def panelMustGiveReasonsForRefusal : PanelProcedure → Bool
  | .art43GrandChamberReferral => false
  | .protocol16AdvisoryOpinion => true

/-! ### 9. Landmark Strasbourg Grand Chamber Case Fact Patterns -/

/-- *Mamatkulov and Askarov v. Turkey* [GC], nos. 46827/99 and 46951/99 (4 February 2005):
    Extradition to Uzbekistan in defiance of indicated Rule 39 interim measures breached Art. 34
    even though the Court could not conclude on the merits that Art. 3 had been violated. -/
def mamatkulovCase : Rule39ComplianceInput := {
  measureIndicated               := .yes
  timelyNotifiedToState          := .yes
  stillExecutableAfterLateNotice := .no
  fullTimelyCompliance           := .no
  delayedOrPartialCompliance     := .no
  objectiveImpossibility         := .no
  allReasonableStepsTaken        := .no
  substantiveViolationFound      := .no
}

/-- *Paladi v. Moldova* [GC], no. 39806/05 (10 March 2009):
    Authorities transferred the severely ill applicant away from a specialized neurological centre
    despite a timely Rule 39 indication and failed to prove objective impossibility or all
    reasonable steps -> breach of Art. 34. -/
def paladiCase : Rule39ComplianceInput := {
  measureIndicated               := .yes
  timelyNotifiedToState          := .yes
  stillExecutableAfterLateNotice := .no
  fullTimelyCompliance           := .no
  delayedOrPartialCompliance     := .yes
  objectiveImpossibility         := .no
  allReasonableStepsTaken        := .no
  substantiveViolationFound      := .yes
}

/-- *Tahsin Acar v. Turkey* [GC], no. 26307/95 (preliminary issue, 6 May 2003):
    Government's unilateral declaration failed to acknowledge violation or undertake an
    effective investigation into an unacknowledged disappearance; respect for human rights
    (Art. 37 § 1 in fine) required continuing examination. -/
def tahsinAcarCase : Art37StrikeOutInput := {
  ground := .unilateralDeclaration_Rule62A {
    priorFriendlySettlementRefused             := .yes
    exceptionalNoPriorFs                       := .no
    clearAcknowledgmentOfViolation             := .no
    adequateRedressUndertaking                 := .no
    remedialMeasuresAppropriate                := .yes
    remedialMeasuresUndertaking                := .no
    redressComparableToArt41                   := .no
    publicAdversarialRespectingConfidentiality := .yes
    respectForHumanRightsRequiresContinuation  := .yes
  }
  groundEstablished := .no
  respectForHumanRightsRequiresContinuation := .yes
}

/-- *Jeronovičs v. Latvia* [GC], no. 44898/10 (5 July 2016), §§ 69, 116–118:
    After an earlier strike-out decision on a Rule 62A unilateral declaration, domestic
    authorities refused to reopen an effective Art. 3 investigation. The Grand Chamber
    REJECTED restoration of the struck-out application under Art. 37 § 2 / Rule 43 § 5
    (absence of exceptional circumstances overriding the strike-out decision), while
    holding that the unilateral-declaration decision engaged no Art. 46 § 2 CM supervision
    and that the applicant could bring a new, independent Art. 3 procedural complaint. -/
def jeronovicsRestorationCase : Art37RestorationInput := {
  previouslyStruckOut               := .yes
  stateBreachedStrikeOutUndertaking := .yes
  exceptionalCircumstancesJustify   := .no
}

/-- *Jeronovičs v. Latvia* [GC] (5 July 2016), §§ 116–118: new/independent Art. 3 procedural
    complaint remains open where domestic reopening failed after a unilateral declaration. -/
def jeronovicsNewComplaintCase : JeronovicsNewComplaintInput := {
  priorStrikeOutByUnilateralDecl := .yes
  domesticReopeningRefused       := .yes
  ongoingProceduralObligation    := .yes
}

/-- *Ilgar Mammadov v. Azerbaijan* [GC], no. 15172/13 (Art. 46 § 4 infringement, 29 May 2019):
    First-ever Art. 46 § 4 infringement judgment; Committee of Ministers served formal notice
    and adopted Interim Resolution CM/ResDH(2017)429 by the required ≥2/3 majority.
    NOTE: `cmVotesFor := 35` out of `47` is an illustrative valid ≥2/3 tally (since CoE CM
    interim resolutions publish adoption by two-thirds majority rather than individual roll-call
    tallies). -/
def ilgarMammadovCmReferral : Art46CmReferralInput := {
  judgmentFinal            := .yes
  isInfringementProceeding := true
  cmSubstantiveTrigger     := .yes
  formalNoticeServed       := .yes
  cmVotesFor               := 35
  cmEntitledTotal          := 47
}

def ilgarMammadovExecution : Art46ExecutionInput := {
  judgmentFinal                    := .yes
  justSatisfactionPaid             := .yes
  individualMeasuresComplied       := .no
  generalMeasuresComplied          := .no
  generalMeasuresProlongedBadFaith := true
}

/-- *Kavala v. Türkiye* [GC], no. 28749/18 (Art. 46 § 4 infringement, 11 July 2022):
    Second Art. 46 § 4 infringement judgment; Committee of Ministers served formal notice and
    adopted Interim Resolution CM/ResDH(2022)21 by the required ≥2/3 majority.
    NOTE: `cmVotesFor := 34` out of `47` is an illustrative valid ≥2/3 tally (CoE CM interim
    resolutions publish adoption by two-thirds majority rather than individual roll-call tallies). -/
def kavalaCmReferral : Art46CmReferralInput := {
  judgmentFinal            := .yes
  isInfringementProceeding := true
  cmSubstantiveTrigger     := .yes
  formalNoticeServed       := .yes
  cmVotesFor               := 34
  cmEntitledTotal          := 47
}

/-- *Kavala v. Türkiye* [GC] (11 July 2022) execution facts:
    - No Art. 41 monetary compensation was awarded in the 2019 judgment (so no unpaid sum existed,
      modeled as `justSatisfactionPaid := .yes`);
    - Core individual measure (immediate release from unlawful Art. 5 + Art. 18 detention) was
      NOT complied with (`individualMeasuresComplied := .no`);
    - General measures remained under ongoing CM supervision rather than established as completed
      (`generalMeasuresComplied := .unknown`). -/
def kavalaExecution : Art46ExecutionInput := {
  judgmentFinal                    := .yes
  justSatisfactionPaid             := .yes
  individualMeasuresComplied       := .no
  generalMeasuresComplied          := .unknown
  generalMeasuresProlongedBadFaith := false
}

/-- *Broniowski v. Poland* [GC], no. 31443/96 (22 June 2004):
    Landmark inaugural pilot-judgment precursor (predating and later codified in Rule 61
    of the Rules of Court in 2011) identifying a systemic Bug River property-compensation
    dysfunction affecting ~80,000 claimants and directing domestic remedial measures. -/
def broniowskiPilotCase : Rule61PilotJudgmentInput := {
  structuralOrSystemicProblem := .yes
  partiesViewsSought          := .yes
  operativeMeasuresIdentified := .yes
  cloneApplicationsAdjourned  := true
  stateCompliedWithPilot      := .yes
  courtDecidedOtherwise       := .no
}

/-! ### 9b. Internal Algebraic Helpers for Conflict-Free Verdict Composition -/

private theorem statusTag_and_ne_conf {a b : StatusTag}
    (ha : a ≠ .conf) (hb : b ≠ .conf) : StatusTag.and a b ≠ .conf := by
  cases a <;> cases b <;> simp_all [StatusTag.and]

private theorem statusTag_or_ne_conf {a b : StatusTag}
    (ha : a ≠ .conf) (hb : b ≠ .conf) : StatusTag.or a b ≠ .conf := by
  cases a <;> cases b <;> simp_all [StatusTag.or]

private theorem statusTag_and_eq_viol_left {a b : StatusTag}
    (ha : a = .viol) (hb : b ≠ .conf) : StatusTag.and a b = .viol := by
  subst ha
  cases b <;> simp_all [StatusTag.and]

private theorem statusTag_and_eq_viol_right {a b : StatusTag}
    (ha : a ≠ .conf) (hb : b = .viol) : StatusTag.and a b = .viol := by
  subst hb
  cases a <;> simp_all [StatusTag.and]

private theorem requireFact_ne_conf (tb : TriBool) (c m : String) :
    (Verdict.requireFact tb c m).status ≠ .conf := by
  cases tb <;> simp [Verdict.requireFact, Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]

private theorem requireEvaluative_ne_conf (tb : TriBool) (c : String) (r : OpenTextureReason) :
    (Verdict.requireEvaluative tb c r).status ≠ .conf := by
  cases tb <;> simp [Verdict.requireEvaluative, Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]

private theorem verdict_and_ne_conf {v1 v2 : Verdict}
    (h1 : v1.status ≠ .conf) (h2 : v2.status ≠ .conf) : (v1.and v2).status ≠ .conf := by
  rw [verdict_and_status]
  exact statusTag_and_ne_conf h1 h2

private theorem verdict_or_ne_conf {v1 v2 : Verdict}
    (h1 : v1.status ≠ .conf) (h2 : v2.status ≠ .conf) : (v1.or v2).status ≠ .conf := by
  rw [verdict_or_status]
  exact statusTag_or_ne_conf h1 h2

private theorem verdict_allOf_ne_conf :
    ∀ {vs : List Verdict}, (∀ v ∈ vs, v.status ≠ .conf) → (Verdict.allOf vs).status ≠ .conf
  | [], _ => by simp [Verdict.allOf, Verdict.mkSat]
  | [v], h => h v (by simp)
  | v :: v' :: rest, h => by
    simp only [Verdict.allOf]
    exact verdict_and_ne_conf (h v (by simp))
      (verdict_allOf_ne_conf fun x hx => h x (by simp [hx]))

private theorem verdict_allOf_eq_viol_of_mem :
    ∀ {vs : List Verdict},
      (∀ v ∈ vs, v.status ≠ .conf) →
      (∃ v ∈ vs, v.status = .viol) →
      (Verdict.allOf vs).status = .viol
  | [], _, ⟨_, hmem, _⟩ => nomatch hmem
  | [v], _, ⟨w, hmem, hw⟩ => by
    simp only [List.mem_singleton] at hmem
    subst hmem
    simpa [Verdict.allOf] using hw
  | v :: v' :: rest, hne, ⟨w, hmem, hw⟩ => by
    simp only [Verdict.allOf, verdict_and_status]
    cases hmem with
    | head =>
      exact statusTag_and_eq_viol_left hw
        (verdict_allOf_ne_conf fun x hx => hne x (by simp [hx]))
    | tail _ htail =>
      exact statusTag_and_eq_viol_right (hne v (by simp))
        (verdict_allOf_eq_viol_of_mem
          (fun x hx => hne x (by simp [hx]))
          ⟨w, htail, hw⟩)

private theorem evalArt37HumanRightsSafeguard_ne_conf (tb : TriBool) :
    (evalArt37HumanRightsSafeguard tb).status ≠ .conf := by
  cases tb <;> simp [evalArt37HumanRightsSafeguard, Verdict.mkSat, Verdict.mkViol,
    Verdict.mkOpenTexture, Verdict.mkUndet]

private theorem evalUnilateralDeclarationCore_ne_conf
    (r : RemediesReading) (ud : UnilateralDeclarationInput) :
    (evalUnilateralDeclarationCore r ud).status ≠ .conf := by
  unfold evalUnilateralDeclarationCore
  apply verdict_allOf_ne_conf
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact verdict_or_ne_conf (requireFact_ne_conf _ _ _) (requireEvaluative_ne_conf _ _ _)
  · exact requireFact_ne_conf _ _ _
  · exact requireEvaluative_ne_conf _ _ _
  · cases ud.remedialMeasuresAppropriate with
    | no => simp [Verdict.mkSat]
    | yes => exact requireEvaluative_ne_conf _ _ _
    | unknown =>
      cases ud.remedialMeasuresUndertaking <;>
        simp [Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet]
  · cases ud.redressComparableToArt41 <;> cases r.strictUnilateralDeclRedressParity <;>
      simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]
  · exact requireFact_ne_conf _ _ _

private theorem evalUnilateralDeclaration_ne_conf
    (r : RemediesReading) (ud : UnilateralDeclarationInput) :
    (evalUnilateralDeclaration r ud).status ≠ .conf := by
  unfold evalUnilateralDeclaration
  apply verdict_allOf_ne_conf
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact evalUnilateralDeclarationCore_ne_conf r ud
  · exact evalArt37HumanRightsSafeguard_ne_conf _

private theorem evalArt41Rule60_ne_conf
    (r : RemediesReading) (inp : Art41JustSatisfactionInput) :
    (evalArt41Rule60 r inp).status ≠ .conf := by
  unfold evalArt41Rule60
  cases inp.timelyItemizedRule60Claim with
  | yes =>
    cases inp.supportingDocumentsSubmitted with
    | yes => simp [Verdict.mkSat]
    | unknown => simp [Verdict.mkMissing, Verdict.mkUndet]
    | no =>
      cases inp.presidentDirectedOtherwiseOrExtended <;>
        simp [Verdict.mkOpenTexture, Verdict.mkMissing, Verdict.mkUndet]
  | unknown => simp [Verdict.mkMissing, Verdict.mkUndet]
  | no =>
    cases inp.presidentDirectedOtherwiseOrExtended with
    | yes => simp [Verdict.mkOpenTexture, Verdict.mkUndet]
    | unknown => simp [Verdict.mkMissing, Verdict.mkUndet]
    | no =>
      by_cases hpart : inp.partialRule60NonCompliance = true
      · simp [hpart, Verdict.mkOpenTexture, Verdict.mkUndet]
      · simp only [hpart, Bool.false_eq_true, ↓reduceIte]
        cases r.allowExOfficioArt41NonPecuniary with
        | false => simp [Verdict.mkViol]
        | true =>
          simp only [↓reduceIte]
          apply verdict_allOf_ne_conf
          intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact requireFact_ne_conf _ _ _
          · cases inp.applicantWaivedJs <;>
              simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]
          · exact requireEvaluative_ne_conf _ _ _

private theorem evalArt46CmReferral_vMajority_ne_conf (inp : Art46CmReferralInput) :
    (if inp.cmEntitledTotal == 0 || inp.cmVotesFor > inp.cmEntitledTotal then
      Verdict.mkMissing "Art46:invalid_cm_vote_count"
    else if cmTwoThirdsMajority inp.cmVotesFor inp.cmEntitledTotal then
      Verdict.mkSat
    else
      Verdict.mkViol
        (if inp.isInfringementProceeding then "Art.46_4:cm_two_thirds_majority_not_met"
         else "Art.46_3:cm_two_thirds_majority_not_met")).status ≠ .conf := by
  by_cases hinv : (inp.cmEntitledTotal == 0 || inp.cmVotesFor > inp.cmEntitledTotal) = true
  · simp [hinv, Verdict.mkMissing, Verdict.mkUndet]
  · simp only [hinv, Bool.false_eq_true, ↓reduceIte]
    by_cases hmaj : cmTwoThirdsMajority inp.cmVotesFor inp.cmEntitledTotal = true
    · simp [hmaj, Verdict.mkSat]
    · simp [hmaj, Verdict.mkViol]

/-! ### 10. Verified Structural, Temporal & Landmark Theorems -/

-- (1) 16-reading space cardinality and deduplication
theorem remedies_reading_space_has_16_points :
    allReadings.length = 16 ∧ allReadings.eraseDups.length = 16 := by
  decide

-- (2) Exhaustiveness of `allReadings`
theorem every_reading_in_allReadings (r : RemediesReading) :
    r ∈ allReadings := by
  rcases r with ⟨b1, b2, b3, b4⟩
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

-- (3) Rule 39: outright non-compliance without objective impossibility violates Art. 34 across ALL 16 readings
theorem rule39_noncompliance_without_impossibility_breaches_art34_all_readings
    (r : RemediesReading) (inp : Rule39ComplianceInput)
    (hInd : inp.measureIndicated = .yes)
    (hNot : inp.timelyNotifiedToState = .yes)
    (hComp : inp.fullTimelyCompliance = .no)
    (hImp : inp.objectiveImpossibility = .no) :
    (evalRule39Compliance r inp).status = .viol := by
  simp only [evalRule39Compliance, evalRule39ActionableBody, hInd, hNot, hComp, hImp]
  have hFalse : ((TriBool.no == TriBool.yes) && (inp.delayedOrPartialCompliance == TriBool.yes)) = false := by
    rfl
  rw [hFalse]
  simp only [Bool.false_eq_true, ↓reduceIte, verdict_and_status]
  exact statusTag_and_eq_viol_left rfl (requireFact_ne_conf _ _ _)

-- (4) Rule 39 (*Paladi*): even if impossibility is claimed, failure to take all reasonable steps violates Art. 34 across ALL 16 readings
theorem rule39_impossibility_without_reasonable_steps_breaches_art34_all_readings
    (r : RemediesReading) (inp : Rule39ComplianceInput)
    (hInd : inp.measureIndicated = .yes)
    (hNot : inp.timelyNotifiedToState = .yes)
    (hComp : inp.fullTimelyCompliance = .no)
    (hSteps : inp.allReasonableStepsTaken = .no) :
    (evalRule39Compliance r inp).status = .viol := by
  simp only [evalRule39Compliance, evalRule39ActionableBody, hInd, hNot, hComp, hSteps]
  have hFalse : ((TriBool.no == TriBool.yes) && (inp.delayedOrPartialCompliance == TriBool.yes)) = false := by
    rfl
  rw [hFalse]
  simp only [Bool.false_eq_true, ↓reduceIte, verdict_and_status]
  apply statusTag_and_eq_viol_right _ rfl
  cases inp.objectiveImpossibility with
  | yes => simp [Verdict.mkSat]
  | no => simp [Verdict.mkViol]
  | unknown =>
    cases inp.delayedOrPartialCompliance <;> cases r.strictRule39ImpossibilityStandard <;>
      simp [Verdict.mkOpenTexture, Verdict.mkMissing, Verdict.mkUndet, verdict_and_status, StatusTag.and]

-- (5) Rule 39 (*Paladi*): proving BOTH objective impossibility AND all reasonable steps defeats Art. 34 breach
theorem rule39_objective_impossibility_plus_all_steps_defeats_art34_breach
    (r : RemediesReading) (inp : Rule39ComplianceInput)
    (hInd : inp.measureIndicated = .yes)
    (hNot : inp.timelyNotifiedToState = .yes)
    (hComp : inp.fullTimelyCompliance = .no)
    (hImp : inp.objectiveImpossibility = .yes)
    (hSteps : inp.allReasonableStepsTaken = .yes) :
    (evalRule39Compliance r inp).status = .sat := by
  simp [evalRule39Compliance, evalRule39ActionableBody, hInd, hNot, hComp, hImp, hSteps,
    Verdict.requireFact, Verdict.mkSat, Verdict.and, StatusTag.and]

-- (6) Rule 39 (*Mamatkulov*): absence of a substantive merits violation NEVER excuses Rule 39 non-compliance
theorem rule39_no_substantive_violation_does_not_excuse_noncompliance
    (r : RemediesReading) (inp : Rule39ComplianceInput)
    (hInd : inp.measureIndicated = .yes)
    (hNot : inp.timelyNotifiedToState = .yes)
    (hComp : inp.fullTimelyCompliance = .no)
    (hImp : inp.objectiveImpossibility = .no)
    (_hNoSubst : inp.substantiveViolationFound = .no) :
    (evalRule39Compliance r inp).status = .viol :=
  rule39_noncompliance_without_impossibility_breaches_art34_all_readings r inp hInd hNot hComp hImp

-- (7) Rule 39: simultaneous violation reasons, missingFact preservation under r_deferential,
--     safe `.unknown` default for `stillExecutableAfterLateNotice`, and mutex checked before late notice
theorem rule39_simultaneous_reasons_missingFact_lateNotice_and_mutex :
    let bothNo := mamatkulovCase
    let bothUnknownDelayed : Rule39ComplianceInput := {
      measureIndicated := .yes
      timelyNotifiedToState := .yes
      fullTimelyCompliance := .no
      delayedOrPartialCompliance := .yes
      objectiveImpossibility := .unknown
      allReasonableStepsTaken := .unknown
    }
    let lateButExec : Rule39ComplianceInput := {
      measureIndicated := .yes
      timelyNotifiedToState := .no
      stillExecutableAfterLateNotice := .yes
      fullTimelyCompliance := .no
      delayedOrPartialCompliance := .no
      objectiveImpossibility := .no
      allReasonableStepsTaken := .no
    }
    let lateDefaultUnknown : Rule39ComplianceInput := {
      measureIndicated := .yes
      timelyNotifiedToState := .no
      fullTimelyCompliance := .no
      delayedOrPartialCompliance := .no
      objectiveImpossibility := .no
      allReasonableStepsTaken := .no
    }
    let inconsistentLate : Rule39ComplianceInput := {
      measureIndicated := .yes
      timelyNotifiedToState := .no
      stillExecutableAfterLateNotice := .no
      fullTimelyCompliance := .yes
      delayedOrPartialCompliance := .yes
      objectiveImpossibility := .unknown
      allReasonableStepsTaken := .unknown
    }
    (evalRule39Compliance r_orthodox bothNo).violations.length = 2 ∧
    (evalRule39Compliance r_deferential bothUnknownDelayed).status = .undet ∧
    (evalRule39Compliance r_deferential bothUnknownDelayed).hasMissingFact = true ∧
    (evalRule39Compliance r_deferential bothUnknownDelayed).hasOpenTexture = true ∧
    (evalRule39Compliance r_orthodox lateButExec).status = .viol ∧
    (evalRule39Compliance r_orthodox lateDefaultUnknown).status = .undet ∧
    (evalRule39Compliance r_orthodox lateDefaultUnknown).hasMissingFact = true ∧
    (evalRule39Compliance r_orthodox inconsistentLate).status = .undet ∧
    (evalRule39Compliance r_orthodox inconsistentLate).hasMissingFact = true := by
  decide

-- (7b) Rule 39 universal mutex guard: contradictory full + partial compliance flags ALWAYS return
--      `missingFact` BEFORE late-notice or indication short-circuits
theorem rule39_mutex_checked_before_late_notice
    (r : RemediesReading) (inp : Rule39ComplianceInput)
    (hFull : inp.fullTimelyCompliance = .yes)
    (hPart : inp.delayedOrPartialCompliance = .yes) :
    (evalRule39Compliance r inp).status = .undet ∧
    (evalRule39Compliance r inp).hasMissingFact = true := by
  simp [evalRule39Compliance, hFull, hPart, Verdict.mkMissing, Verdict.mkUndet, Verdict.hasMissingFact]

-- (8) Rule 39 indication: unknown imminent risk yields evaluative open texture
theorem rule39_unknown_imminent_risk_yields_openTexture :
    let v := evalRule39Indication ⟨.unknown, .yes, .yes⟩
    v.status = .undet ∧ v.hasOpenTexture = true := by
  decide

-- (9) Rule 39 coordinate 1 genuinely separates borderline delayed compliance readings while
--     ALWAYS preserving `missingFact` for unknown objective impossibility even under `r_deferential`
theorem rule39_strict_impossibility_axis_separates_readings :
    let borderline : Rule39ComplianceInput := {
      measureIndicated := .yes
      timelyNotifiedToState := .yes
      fullTimelyCompliance := .no
      delayedOrPartialCompliance := .yes
      objectiveImpossibility := .unknown
      allReasonableStepsTaken := .yes
    }
    (evalRule39Compliance r_orthodox borderline).status = .undet ∧
    (evalRule39Compliance r_orthodox borderline).hasMissingFact = true ∧
    (evalRule39Compliance r_orthodox borderline).hasOpenTexture = false ∧
    (evalRule39Compliance r_deferential borderline).status = .undet ∧
    (evalRule39Compliance r_deferential borderline).hasMissingFact = true ∧
    (evalRule39Compliance r_deferential borderline).hasOpenTexture = true := by
  decide

-- (10) Landmark: *Mamatkulov and Askarov v. Turkey* [GC] violates Art. 34 across ALL 16 readings
theorem landmark_mamatkulov_and_askarov_v_turkey_gc (r : RemediesReading) :
    (evalRule39Compliance r mamatkulovCase).status = .viol := by
  rfl

-- (11) Landmark: *Paladi v. Moldova* [GC] violates Art. 34 across ALL 16 readings
theorem landmark_paladi_v_moldova_gc (r : RemediesReading) :
    (evalRule39Compliance r paladiCase).status = .viol := by
  rfl

-- (12) Art. 37 § 1 in fine: respect for human rights ALWAYS blocks strike-out across ALL 16 readings and ALL grounds
theorem art37_human_rights_safeguard_always_blocks_strikeout
    (r : RemediesReading) (inp : Art37StrikeOutInput)
    (hHr : inp.respectForHumanRightsRequiresContinuation = .yes) :
    (evalArt37StrikeOut r inp).status = .viol := by
  unfold evalArt37StrikeOut
  apply verdict_allOf_eq_viol_of_mem
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · cases inp.ground with
      | noGroundEstablished => simp [Verdict.mkViol]
      | doesNotIntendToPursue_a => exact requireFact_ne_conf _ _ _
      | matterResolved_b => exact requireEvaluative_ne_conf _ _ _
      | noLongerJustifiedGeneral_c => exact requireEvaluative_ne_conf _ _ _
      | unilateralDeclaration_Rule62A ud =>
        apply verdict_allOf_ne_conf
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact requireEvaluative_ne_conf _ _ _
        · exact evalUnilateralDeclarationCore_ne_conf r ud
    · exact evalArt37HumanRightsSafeguard_ne_conf _
  · refine ⟨evalArt37HumanRightsSafeguard
      (match inp.ground with
       | .unilateralDeclaration_Rule62A ud =>
         inp.respectForHumanRightsRequiresContinuation.or ud.respectForHumanRightsRequiresContinuation
       | _ => inp.respectForHumanRightsRequiresContinuation), by simp, ?_⟩
    cases inp.ground with
    | unilateralDeclaration_Rule62A ud =>
      simp [hHr, TriBool.or, evalArt37HumanRightsSafeguard, Verdict.mkViol]
    | _ =>
      simp [hHr, evalArt37HumanRightsSafeguard, Verdict.mkViol]

-- (13) Art. 37 § 1: absence of any ground (a), (b), or (c) blocks strike-out across ALL 16 readings
theorem art37_no_ground_present_blocks_strikeout
    (r : RemediesReading) (inp : Art37StrikeOutInput)
    (hNone : inp.ground = .noGroundEstablished) :
    (evalArt37StrikeOut r inp).status = .viol := by
  simp only [evalArt37StrikeOut, hNone]
  cases inp.respectForHumanRightsRequiresContinuation <;> rfl

-- (14) Art. 37 § 1: `groundEstablished = .no` ALWAYS blocks strike-out across ALL grounds
--      (including `.unilateralDeclaration_Rule62A` even when UD sub-fields are positive)
theorem art37_ground_not_established_blocks_strikeout
    (r : RemediesReading) (inp : Art37StrikeOutInput)
    (hNoGround : inp.groundEstablished = .no) :
    (evalArt37StrikeOut r inp).status = .viol := by
  unfold evalArt37StrikeOut
  apply verdict_allOf_eq_viol_of_mem
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · cases inp.ground with
      | noGroundEstablished => simp [Verdict.mkViol]
      | doesNotIntendToPursue_a => exact requireFact_ne_conf _ _ _
      | matterResolved_b => exact requireEvaluative_ne_conf _ _ _
      | noLongerJustifiedGeneral_c => exact requireEvaluative_ne_conf _ _ _
      | unilateralDeclaration_Rule62A ud =>
        apply verdict_allOf_ne_conf
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact requireEvaluative_ne_conf _ _ _
        · exact evalUnilateralDeclarationCore_ne_conf r ud
    · exact evalArt37HumanRightsSafeguard_ne_conf _
  · refine ⟨match inp.ground with
      | .noGroundEstablished =>
        Verdict.mkViol "Art.37_1:no_strikeout_ground_a_b_c_established"
      | .doesNotIntendToPursue_a =>
        Verdict.requireFact inp.groundEstablished
          "Art.37_1a:applicant_still_intends_to_pursue"
          "Art.37_1a:intent_to_pursue_fact"
      | .matterResolved_b =>
        Verdict.requireEvaluative inp.groundEstablished
          "Art.37_1b:matter_not_resolved"
          (.custom "Art.37_1b:matter_resolved_assessment")
      | .noLongerJustifiedGeneral_c =>
        Verdict.requireEvaluative inp.groundEstablished
          "Art.37_1c:continuation_still_justified"
          (.custom "Art.37_1c:no_longer_justified_assessment")
      | .unilateralDeclaration_Rule62A ud =>
        let vGroundEst :=
          Verdict.requireEvaluative inp.groundEstablished
            "Art.37_1c:unilateral_declaration_ground_not_established"
            (.custom "Art.37_1c:unilateral_declaration_ground_assessment")
        Verdict.allOf [vGroundEst, evalUnilateralDeclarationCore r ud], by simp, ?_⟩
    cases inp.ground with
    | noGroundEstablished => rfl
    | doesNotIntendToPursue_a => simp [hNoGround, Verdict.requireFact, Verdict.mkViol]
    | matterResolved_b => simp [hNoGround, Verdict.requireEvaluative, Verdict.mkViol]
    | noLongerJustifiedGeneral_c => simp [hNoGround, Verdict.requireEvaluative, Verdict.mkViol]
    | unilateralDeclaration_Rule62A ud =>
      apply verdict_allOf_eq_viol_of_mem
      · intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact requireEvaluative_ne_conf _ _ _
        · exact evalUnilateralDeclarationCore_ne_conf r ud
      · refine ⟨Verdict.requireEvaluative inp.groundEstablished
            "Art.37_1c:unilateral_declaration_ground_not_established"
            (.custom "Art.37_1c:unilateral_declaration_ground_assessment"), by simp, ?_⟩
        simp [hNoGround, Verdict.requireEvaluative, Verdict.mkViol]

-- (15) Rule 62A § 1(b): unilateral declaration without clear acknowledgment of violation is invalid across ALL 16 readings
theorem rule62A_unilateral_decl_without_acknowledgment_invalid
    (r : RemediesReading) (ud : UnilateralDeclarationInput)
    (hNoAck : ud.clearAcknowledgmentOfViolation = .no) :
    (evalUnilateralDeclaration r ud).status = .viol := by
  unfold evalUnilateralDeclaration
  apply verdict_allOf_eq_viol_of_mem
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact evalUnilateralDeclarationCore_ne_conf r ud
    · exact evalArt37HumanRightsSafeguard_ne_conf _
  · refine ⟨evalUnilateralDeclarationCore r ud, by simp, ?_⟩
    unfold evalUnilateralDeclarationCore
    apply verdict_allOf_eq_viol_of_mem
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact verdict_or_ne_conf (requireFact_ne_conf _ _ _) (requireEvaluative_ne_conf _ _ _)
      · exact requireFact_ne_conf _ _ _
      · exact requireEvaluative_ne_conf _ _ _
      · cases ud.remedialMeasuresAppropriate with
        | no => simp [Verdict.mkSat]
        | yes => exact requireEvaluative_ne_conf _ _ _
        | unknown =>
          cases ud.remedialMeasuresUndertaking <;>
            simp [Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet]
      · cases ud.redressComparableToArt41 <;> cases r.strictUnilateralDeclRedressParity <;>
          simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]
      · exact requireFact_ne_conf _ _ _
    · refine ⟨Verdict.requireFact ud.clearAcknowledgmentOfViolation
          "Rule62A_1b:missing_clear_acknowledgment_of_violation"
          "Rule62A_1b:acknowledgment_fact", by simp, ?_⟩
      simp [hNoAck, Verdict.requireFact, Verdict.mkViol]

-- (16) Rule 62A § 1(b): unilateral declaration without adequate redress undertaking is invalid across ALL 16 readings
theorem rule62A_unilateral_decl_without_redress_invalid
    (r : RemediesReading) (ud : UnilateralDeclarationInput)
    (hNoRed : ud.adequateRedressUndertaking = .no) :
    (evalUnilateralDeclaration r ud).status = .viol := by
  unfold evalUnilateralDeclaration
  apply verdict_allOf_eq_viol_of_mem
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact evalUnilateralDeclarationCore_ne_conf r ud
    · exact evalArt37HumanRightsSafeguard_ne_conf _
  · refine ⟨evalUnilateralDeclarationCore r ud, by simp, ?_⟩
    unfold evalUnilateralDeclarationCore
    apply verdict_allOf_eq_viol_of_mem
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact verdict_or_ne_conf (requireFact_ne_conf _ _ _) (requireEvaluative_ne_conf _ _ _)
      · exact requireFact_ne_conf _ _ _
      · exact requireEvaluative_ne_conf _ _ _
      · cases ud.remedialMeasuresAppropriate with
        | no => simp [Verdict.mkSat]
        | yes => exact requireEvaluative_ne_conf _ _ _
        | unknown =>
          cases ud.remedialMeasuresUndertaking <;>
            simp [Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet]
      · cases ud.redressComparableToArt41 <;> cases r.strictUnilateralDeclRedressParity <;>
          simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]
      · exact requireFact_ne_conf _ _ _
    · refine ⟨Verdict.requireEvaluative ud.adequateRedressUndertaking
          "Rule62A_1b:inadequate_redress_undertaking"
          (.custom "Rule62A_1b:adequate_redress_assessment"), by simp, ?_⟩
      simp [hNoRed, Verdict.requireEvaluative, Verdict.mkViol]

-- (17) Rule 62A § 1(c): unilateral declaration breaching public/adversarial or Art. 39 § 2 confidentiality is invalid
theorem rule62A_unilateral_decl_breaching_confidentiality_invalid
    (r : RemediesReading) (ud : UnilateralDeclarationInput)
    (hNoConf : ud.publicAdversarialRespectingConfidentiality = .no) :
    (evalUnilateralDeclaration r ud).status = .viol := by
  unfold evalUnilateralDeclaration
  apply verdict_allOf_eq_viol_of_mem
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact evalUnilateralDeclarationCore_ne_conf r ud
    · exact evalArt37HumanRightsSafeguard_ne_conf _
  · refine ⟨evalUnilateralDeclarationCore r ud, by simp, ?_⟩
    unfold evalUnilateralDeclarationCore
    apply verdict_allOf_eq_viol_of_mem
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact verdict_or_ne_conf (requireFact_ne_conf _ _ _) (requireEvaluative_ne_conf _ _ _)
      · exact requireFact_ne_conf _ _ _
      · exact requireEvaluative_ne_conf _ _ _
      · cases ud.remedialMeasuresAppropriate with
        | no => simp [Verdict.mkSat]
        | yes => exact requireEvaluative_ne_conf _ _ _
        | unknown =>
          cases ud.remedialMeasuresUndertaking <;>
            simp [Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet]
      · cases ud.redressComparableToArt41 <;> cases r.strictUnilateralDeclRedressParity <;>
          simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]
      · exact requireFact_ne_conf _ _ _
    · refine ⟨Verdict.requireFact ud.publicAdversarialRespectingConfidentiality
          "Rule62A_1c:breach_of_public_adversarial_or_art39_confidentiality"
          "Rule62A_1c:public_adversarial_confidentiality_fact", by simp, ?_⟩
      simp [hNoConf, Verdict.requireFact, Verdict.mkViol]

-- (18) Rule 62A § 1(b): remedial measures are conditional on `remedialMeasuresAppropriate` ("where appropriate"),
--      and Art. 37 § 1 in fine safeguard code is never duplicated
theorem rule62A_conditional_remedial_measures_and_deduplicated_safeguard :
    let udNoRemedialNeeded : UnilateralDeclarationInput := {
      priorFriendlySettlementRefused             := .yes
      exceptionalNoPriorFs                       := .no
      clearAcknowledgmentOfViolation             := .yes
      adequateRedressUndertaking                 := .yes
      remedialMeasuresAppropriate                := .no
      remedialMeasuresUndertaking                := .no
      redressComparableToArt41                   := .yes
      publicAdversarialRespectingConfidentiality := .yes
      respectForHumanRightsRequiresContinuation  := .no
    }
    let udDefaultParity : UnilateralDeclarationInput := {
      priorFriendlySettlementRefused             := .yes
      exceptionalNoPriorFs                       := .no
      clearAcknowledgmentOfViolation             := .yes
      adequateRedressUndertaking                 := .yes
      remedialMeasuresAppropriate                := .no
      remedialMeasuresUndertaking                := .no
      publicAdversarialRespectingConfidentiality := .yes
      respectForHumanRightsRequiresContinuation  := .no
    }
    (evalUnilateralDeclaration r_orthodox udNoRemedialNeeded).status = .sat ∧
    (evalUnilateralDeclaration r_orthodox udDefaultParity).status = .undet ∧
    (evalArt37StrikeOut r_orthodox tahsinAcarCase).violations.count
      "Art.37_1_in_fine:respect_for_human_rights_requires_continuation" = 1 := by
  decide

-- (19) Rule 62A + Art. 37 § 1 in fine: human-rights safeguard overrides even an otherwise complete unilateral declaration
theorem rule62A_human_rights_safeguard_overrides_complete_unilateral_decl
    (r : RemediesReading) :
    let completeUdWithHrFlag : UnilateralDeclarationInput := {
      priorFriendlySettlementRefused             := .yes
      exceptionalNoPriorFs                       := .no
      clearAcknowledgmentOfViolation             := .yes
      adequateRedressUndertaking                 := .yes
      remedialMeasuresAppropriate                := .yes
      remedialMeasuresUndertaking                := .yes
      redressComparableToArt41                   := .yes
      publicAdversarialRespectingConfidentiality := .yes
      respectForHumanRightsRequiresContinuation  := .yes
    }
    (evalUnilateralDeclaration r completeUdWithHrFlag).status = .viol := by
  cases r with
  | mk b1 b2 b3 b4 => cases b2 <;> rfl

-- (20) Coordinate 2 sensitivity: discounted unilateral-declaration redress separates strict vs. deferential readings
theorem unilateral_decl_redress_parity_axis_separates_readings :
    let discountedUd : UnilateralDeclarationInput := {
      priorFriendlySettlementRefused             := .yes
      exceptionalNoPriorFs                       := .no
      clearAcknowledgmentOfViolation             := .yes
      adequateRedressUndertaking                 := .yes
      remedialMeasuresAppropriate                := .yes
      remedialMeasuresUndertaking                := .yes
      redressComparableToArt41                   := .no
      publicAdversarialRespectingConfidentiality := .yes
      respectForHumanRightsRequiresContinuation  := .no
    }
    (evalUnilateralDeclaration r_orthodox discountedUd).status = .viol ∧
    (evalUnilateralDeclaration r_deferential discountedUd).status = .sat := by
  decide

-- (21) Art. 37 § 2 / Rule 43 § 5: absence of exceptional circumstances ALWAYS blocks restoration,
--      EVEN IF the State breached a unilateral-declaration undertaking (*Jeronovičs* [GC] §§ 69, 116)
theorem art37_2_rule43_5_no_exceptional_circumstances_blocks_restoration
    (inp : Art37RestorationInput)
    (hNoExc : inp.exceptionalCircumstancesJustify = .no) :
    (evalArt37Restoration inp).status = .viol := by
  simp only [evalArt37Restoration, hNoExc]
  cases inp.previouslyStruckOut <;> rfl

-- (22) Art. 37 § 2 / Rule 43 § 5: restoration succeeds when previously struck out AND exceptional circumstances hold
theorem art37_2_rule43_5_restoration_justified_when_exceptional_circumstances
    (inp : Art37RestorationInput)
    (hPrev : inp.previouslyStruckOut = .yes)
    (hExc : inp.exceptionalCircumstancesJustify = .yes) :
    (evalArt37Restoration inp).status = .sat := by
  simp [evalArt37Restoration, hPrev, hExc, Verdict.allOf, Verdict.requireFact,
    Verdict.requireEvaluative, Verdict.mkSat, Verdict.and, StatusTag.and]

-- (23) Landmark: *Tahsin Acar v. Turkey* [GC] rejects strike-out across ALL 16 readings
theorem landmark_tahsin_acar_v_turkey_gc (r : RemediesReading) :
    (evalArt37StrikeOut r tahsinAcarCase).status = .viol := by
  cases r with
  | mk b1 b2 b3 b4 => cases b2 <;> rfl

-- (24) Landmark: *Jeronovičs v. Latvia* [GC] §§ 69, 116–118:
--      restoration refused under Rule 43 § 5, new/separate Art. 3 procedural complaint open,
--      and no Art. 46 § 2 CM supervision on Rule 62A UD strike-out decision
theorem landmark_jeronovics_v_latvia_gc :
    (evalArt37Restoration jeronovicsRestorationCase).status = .viol ∧
    (evalJeronovicsNewComplaintOpen jeronovicsNewComplaintCase).status = .sat ∧
    strikeOutSupervisionRoute false false = .courtRestorationOnlyArt37_2 := by
  decide

-- (25) Art. 39 § 2 + Art. 35 § 3(a): intentional/bad-faith breach by the APPLICANT triggers abuse violation
theorem art39_applicant_intentional_confidentiality_breach_triggers_abuse
    (inp : Art39FriendlySettlementInput)
    (hBreach : inp.confidentialityBreached = .yes)
    (hApp : inp.breachAttributedToApplicant = .yes)
    (hIntent : inp.intentionalOrBadFaithBreach = .yes) :
    (evalArt39FriendlySettlement inp).status = .viol := by
  simp only [evalArt39FriendlySettlement, evalArt39ApplicantAbuse, hBreach, hApp, hIntent]
  cases inp.partiesAgreed <;> cases inp.respectForHumanRightsVerified <;> rfl

-- (26) Art. 39 § 2 (*Kalandia v. Georgia*): confidentiality breach by the STATE (not attributed to applicant)
--      NEVER constitutes applicant abuse under Art. 35 § 3(a)
theorem art39_state_confidentiality_breach_never_applicant_abuse
    (inp : Art39FriendlySettlementInput)
    (hBreach : inp.confidentialityBreached = .yes)
    (hNotApp : inp.breachAttributedToApplicant = .no) :
    (evalArt39ApplicantAbuse inp).status = .sat := by
  simp [evalArt39ApplicantAbuse, hBreach, hNotApp, Verdict.mkSat]

-- (27) Art. 39 § 1: disrespect for human rights blocks friendly settlement
theorem art39_human_rights_disrespect_blocks_settlement
    (inp : Art39FriendlySettlementInput)
    (hNoHr : inp.respectForHumanRightsVerified = .no) :
    (evalArt39FriendlySettlement inp).status = .viol := by
  unfold evalArt39FriendlySettlement
  apply verdict_allOf_eq_viol_of_mem
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact requireFact_ne_conf _ _ _
    · exact requireEvaluative_ne_conf _ _ _
    · unfold evalArt39ApplicantAbuse
      cases inp.confidentialityBreached with
      | no => simp [Verdict.mkSat]
      | unknown => simp [Verdict.mkMissing, Verdict.mkUndet]
      | yes =>
        cases inp.breachAttributedToApplicant with
        | no => simp [Verdict.mkSat]
        | unknown => simp [Verdict.mkMissing, Verdict.mkUndet]
        | yes =>
          cases inp.intentionalOrBadFaithBreach <;>
            simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]
  · refine ⟨Verdict.requireEvaluative inp.respectForHumanRightsVerified
        "Art.39_1:settlement_contrary_to_respect_for_human_rights"
        (.custom "Art.39_1:friendly_settlement_human_rights_check"), by simp, ?_⟩
    simp [hNoHr, Verdict.requireEvaluative, Verdict.mkViol]

-- (28) Art. 39 § 4: adopted friendly-settlement strike-out decision ALWAYS triggers CM supervision,
--      even when pre-settlement confidentiality status is unknown
theorem art39_4_adopted_decision_triggers_cm_supervision_even_if_conf_unknown
    (inp : Art39FriendlySettlementInput)
    (hAdopted : inp.strikeOutDecisionAdopted = .yes) :
    art39TriggersCmSupervision inp = true ∧
    (evalArt39CmSupervision inp).status = .sat := by
  simp [art39TriggersCmSupervision, evalArt39CmSupervision, hAdopted, Verdict.requireFact, Verdict.mkSat]

-- (29) Art. 41: finding of a Convention violation is strictly required across ALL 16 readings
theorem art41_requires_violation_finding_all_readings
    (r : RemediesReading) (inp : Art41JustSatisfactionInput)
    (hNoViol : inp.violationFound = .no) :
    (evalArt41JustSatisfaction r inp).status = .viol := by
  unfold evalArt41JustSatisfaction
  apply verdict_allOf_eq_viol_of_mem
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact requireFact_ne_conf _ _ _
    · cases inp.internalLawAllowsFullReparation <;>
        simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]
    · exact requireFact_ne_conf _ _ _
    · exact evalArt41Rule60_ne_conf r inp
    · exact requireEvaluative_ne_conf _ _ _
  · refine ⟨Verdict.requireFact inp.violationFound
        "Art.41:no_convention_violation_found"
        "Art.41:violation_finding_fact", by simp, ?_⟩
    simp [hNoViol, Verdict.requireFact, Verdict.mkViol]

-- (30) Art. 41: inapplicable if internal law already allows full reparation
theorem art41_inapplicable_when_domestic_law_allows_full_reparation
    (r : RemediesReading) (inp : Art41JustSatisfactionInput)
    (hFull : inp.internalLawAllowsFullReparation = .yes) :
    (evalArt41JustSatisfaction r inp).status = .viol := by
  unfold evalArt41JustSatisfaction
  rw [hFull]
  apply verdict_allOf_eq_viol_of_mem
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact requireFact_ne_conf _ _ _
    · simp [Verdict.mkViol]
    · exact requireFact_ne_conf _ _ _
    · exact evalArt41Rule60_ne_conf r inp
    · exact requireEvaluative_ne_conf _ _ _
  · refine ⟨Verdict.mkViol "Art.41:internal_law_allows_full_reparation", by simp, rfl⟩

-- (31) Art. 41: causal link between violation and damage is required across ALL 16 readings
theorem art41_requires_causal_link_all_readings
    (r : RemediesReading) (inp : Art41JustSatisfactionInput)
    (hNoCausal : inp.causalLink = .no) :
    (evalArt41JustSatisfaction r inp).status = .viol := by
  unfold evalArt41JustSatisfaction
  apply verdict_allOf_eq_viol_of_mem
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact requireFact_ne_conf _ _ _
    · cases inp.internalLawAllowsFullReparation <;>
        simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]
    · exact requireFact_ne_conf _ _ _
    · exact evalArt41Rule60_ne_conf r inp
    · exact requireEvaluative_ne_conf _ _ _
  · refine ⟨Verdict.requireFact inp.causalLink
        "Art.41:no_causal_link_between_violation_and_damage"
        "Art.41:causal_link_fact", by simp, ?_⟩
    simp [hNoCausal, Verdict.requireFact, Verdict.mkViol]

-- (32) Art. 41: unknown equitable quantum/necessity yields evaluative open texture
theorem art41_unknown_equitable_quantum_yields_openTexture (r : RemediesReading) :
    let inp : Art41JustSatisfactionInput := {
      violationFound                  := .yes
      internalLawAllowsFullReparation := .no
      causalLink                      := .yes
      timelyItemizedRule60Claim       := .yes
      supportingDocumentsSubmitted    := .yes
      necessityAndEquitableQuantum    := .unknown
    }
    (evalArt41JustSatisfaction r inp).status = .undet ∧
    (evalArt41JustSatisfaction r inp).hasOpenTexture = true := by
  exact ⟨rfl, rfl⟩

-- (33) Coordinate 3 sensitivity (*Nagmetov* [GC] cumulative criteria & Rule 60 §§ 2–3 discretion):
--      full cumulative *Nagmetov* separates readings; waiver blocks even orthodox; Rule 60 § 3
--      whole-or-part Chamber discretion applies when timely itemized claim lacks supporting documents
--      (even when `partialRule60NonCompliance = false`); unknown President extension preserves `missingFact`
theorem art41_nagmetov_cumulative_criteria_and_rule60_discretion :
    let nagmetovFull : Art41JustSatisfactionInput := {
      violationFound                     := .yes
      internalLawAllowsFullReparation    := .no
      causalLink                         := .yes
      timelyItemizedRule60Claim          := .no
      applicantExpressedWishForJs        := .yes
      applicantWaivedJs                  := .no
      compellingReasonsForExOfficioAward := .yes
      necessityAndEquitableQuantum       := .yes
    }
    let nagmetovWaived : Art41JustSatisfactionInput := {
      nagmetovFull with applicantWaivedJs := .yes
    }
    let nagmetovEvaluative : Art41JustSatisfactionInput := {
      nagmetovFull with compellingReasonsForExOfficioAward := .unknown
    }
    let rule60Partial : Art41JustSatisfactionInput := {
      violationFound                  := .yes
      internalLawAllowsFullReparation := .no
      causalLink                      := .yes
      timelyItemizedRule60Claim       := .no
      partialRule60NonCompliance      := true
      necessityAndEquitableQuantum    := .yes
    }
    let rule60PresExtended : Art41JustSatisfactionInput := {
      violationFound                       := .yes
      internalLawAllowsFullReparation      := .no
      causalLink                           := .yes
      timelyItemizedRule60Claim            := .no
      presidentDirectedOtherwiseOrExtended := .yes
      necessityAndEquitableQuantum         := .yes
    }
    let rule60MissingDocs : Art41JustSatisfactionInput := {
      violationFound                  := .yes
      internalLawAllowsFullReparation := .no
      causalLink                      := .yes
      timelyItemizedRule60Claim       := .yes
      supportingDocumentsSubmitted    := .no
      partialRule60NonCompliance      := false
      necessityAndEquitableQuantum    := .yes
    }
    let rule60PresUnknownNoClaim : Art41JustSatisfactionInput := {
      violationFound                       := .yes
      internalLawAllowsFullReparation      := .no
      causalLink                           := .yes
      timelyItemizedRule60Claim            := .no
      presidentDirectedOtherwiseOrExtended := .unknown
      necessityAndEquitableQuantum         := .yes
    }
    let rule60PresUnknownMissingDocs : Art41JustSatisfactionInput := {
      rule60MissingDocs with presidentDirectedOtherwiseOrExtended := .unknown
    }
    (evalArt41JustSatisfaction r_orthodox nagmetovFull).status = .sat ∧
    (evalArt41JustSatisfaction r_strict nagmetovFull).status = .viol ∧
    (evalArt41JustSatisfaction r_orthodox nagmetovWaived).status = .viol ∧
    (evalArt41JustSatisfaction r_orthodox nagmetovEvaluative).status = .undet ∧
    (evalArt41JustSatisfaction r_orthodox nagmetovEvaluative).hasOpenTexture = true ∧
    (evalArt41JustSatisfaction r_strict rule60Partial).status = .undet ∧
    (evalArt41JustSatisfaction r_strict rule60Partial).hasOpenTexture = true ∧
    (evalArt41JustSatisfaction r_strict rule60PresExtended).status = .undet ∧
    (evalArt41JustSatisfaction r_strict rule60PresExtended).hasOpenTexture = true ∧
    (evalArt41JustSatisfaction r_orthodox rule60MissingDocs).status = .undet ∧
    (evalArt41JustSatisfaction r_orthodox rule60MissingDocs).hasOpenTexture = true ∧
    (evalArt41JustSatisfaction r_strict rule60MissingDocs).status = .undet ∧
    (evalArt41JustSatisfaction r_strict rule60MissingDocs).hasOpenTexture = true ∧
    (evalArt41JustSatisfaction r_strict rule60PresUnknownNoClaim).status = .undet ∧
    (evalArt41JustSatisfaction r_strict rule60PresUnknownNoClaim).hasMissingFact = true ∧
    (evalArt41JustSatisfaction r_orthodox rule60PresUnknownMissingDocs).status = .undet ∧
    (evalArt41JustSatisfaction r_orthodox rule60PresUnknownMissingDocs).hasMissingFact = true := by
  decide

-- (33b) Rule 60 §§ 2–3 universal missingFact guard: unknown President direction/extension on
--       Rule 60 non-compliance ALWAYS preserves `missingFact` across ALL 16 readings (never silent `.viol`)
theorem art41_rule60_president_extension_unknown_preserves_missingFact
    (r : RemediesReading) (inp : Art41JustSatisfactionInput)
    (hViol : inp.violationFound = .yes)
    (hDom : inp.internalLawAllowsFullReparation = .no)
    (hCausal : inp.causalLink = .yes)
    (hEq : inp.necessityAndEquitableQuantum = .yes)
    (hPresUnk : inp.presidentDirectedOtherwiseOrExtended = .unknown)
    (hNonComp : inp.timelyItemizedRule60Claim = .no ∨
      (inp.timelyItemizedRule60Claim = .yes ∧ inp.supportingDocumentsSubmitted = .no)) :
    (evalArt41JustSatisfaction r inp).status = .undet ∧
    (evalArt41JustSatisfaction r inp).hasMissingFact = true := by
  rcases hNonComp with hNoClaim | ⟨hYesClaim, hNoDocs⟩
  · simp [evalArt41JustSatisfaction, evalArt41Rule60, hViol, hDom, hCausal, hEq, hNoClaim,
      hPresUnk, Verdict.allOf, Verdict.requireFact, Verdict.requireEvaluative,
      Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet, Verdict.and, StatusTag.and,
      Verdict.hasMissingFact]
  · simp [evalArt41JustSatisfaction, evalArt41Rule60, hViol, hDom, hCausal, hEq, hYesClaim,
      hNoDocs, hPresUnk, Verdict.allOf, Verdict.requireFact, Verdict.requireEvaluative,
      Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet, Verdict.and, StatusTag.and,
      Verdict.hasMissingFact]

-- (34) Art. 43 § 1 timeliness date guard: invalid Gregorian date or inverted date NEVER produces `.sat` or `.viol`
theorem art43_timeliness_invalid_or_inverted_dates_never_sat_or_viol
    (dJudg dReq : SimpleDate)
    (hBad : !(dJudg.isValid && dReq.isValid) || dReq.lt dJudg) :
    (evalArt43Timeliness dJudg dReq).status = .undet ∧
    (evalArt43Timeliness dJudg dReq).hasMissingFact = true := by
  unfold evalArt43Timeliness
  cases hv : (dJudg.isValid && dReq.isValid) with
  | false =>
    simp [Verdict.mkMissing, Verdict.mkUndet, Verdict.hasMissingFact]
  | true =>
    simp only [hv, Bool.not_true, Bool.false_or] at hBad
    simp [hBad, Verdict.mkMissing, Verdict.mkUndet, Verdict.hasMissingFact]

-- (35) Art. 43 § 1 universal timeliness theorem: any valid date within `[dJudg, dJudg + 3 months]` is timely
theorem art43_timeliness_within_three_month_window_is_sat
    (dJudg dReq : SimpleDate)
    (hValid : dJudg.isValid = true ∧ dReq.isValid = true)
    (hNotBefore : dReq.lt dJudg = false)
    (hWithin : dReq.le (art43ReferralDeadline dJudg) = true) :
    (evalArt43Timeliness dJudg dReq).status = .sat := by
  simp [evalArt43Timeliness, hValid.1, hValid.2, hNotBefore, hWithin, Verdict.mkSat]

-- (36) Art. 43 § 1 universal untimeliness theorem: any valid non-inverted date past `dJudg + 3 months` is `.viol`
theorem art43_timeliness_after_three_month_deadline_is_viol
    (dJudg dReq : SimpleDate)
    (hValid : dJudg.isValid = true ∧ dReq.isValid = true)
    (hNotBefore : dReq.lt dJudg = false)
    (hLate : dReq.le (art43ReferralDeadline dJudg) = false) :
    (evalArt43Timeliness dJudg dReq).status = .viol := by
  simp [evalArt43Timeliness, hValid.1, hValid.2, hNotBefore, hLate, Verdict.mkViol]

-- (37) Art. 43 § 1 sample calendar boundaries (including leap-year Feb 29 clamping & *Sarac* last-day filing)
theorem art43_timeliness_sample_three_month_boundaries_timely :
    (evalArt43Timeliness ⟨2024, 1, 15⟩ ⟨2024, 4, 15⟩).status = .sat ∧
    (evalArt43Timeliness ⟨2024, 4, 9⟩ ⟨2024, 7, 9⟩).status = .sat ∧
    (evalArt43Timeliness ⟨2023, 11, 30⟩ ⟨2024, 2, 29⟩).status = .sat ∧
    (evalArt43Timeliness ⟨2022, 11, 30⟩ ⟨2023, 2, 28⟩).status = .sat := by
  decide

-- (38) Art. 43 § 1 sample one-day-late boundaries are strictly untimely (`.viol`)
theorem art43_timeliness_sample_one_day_late_untimely :
    (evalArt43Timeliness ⟨2024, 1, 15⟩ ⟨2024, 4, 16⟩).status = .viol ∧
    (evalArt43Timeliness ⟨2024, 4, 9⟩ ⟨2024, 7, 10⟩).status = .viol ∧
    (evalArt43Timeliness ⟨2023, 11, 30⟩ ⟨2024, 3, 1⟩).status = .viol ∧
    (evalArt43Timeliness ⟨2022, 11, 30⟩ ⟨2023, 3, 1⟩).status = .viol := by
  decide

-- (39) Rule 73 § 1: missing written request specifying the serious question rejects full Art. 43 referral
theorem art43_rule73_1_missing_written_statement_rejected
    (inp : Art43ReferralInput)
    (hNoWritten : inp.writtenRequestSpecifyingSeriousQuestion = .no) :
    (evalArt43Referral inp).status = .viol := by
  unfold evalArt43Referral
  apply verdict_allOf_eq_viol_of_mem
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · unfold evalArt43Timeliness
      split
      · simp [Verdict.mkMissing, Verdict.mkUndet]
      · split
        · simp [Verdict.mkMissing, Verdict.mkUndet]
        · split
          · simp [Verdict.mkSat]
          · simp [Verdict.mkViol]
    · exact requireFact_ne_conf _ _ _
    · exact requireFact_ne_conf _ _ _
    · exact verdict_or_ne_conf (requireEvaluative_ne_conf _ _ _) (requireEvaluative_ne_conf _ _ _)
  · refine ⟨Verdict.requireFact inp.writtenRequestSpecifyingSeriousQuestion
        "Rule73_1:missing_written_request_specifying_serious_question"
        "Rule73_1:written_request_statement_fact", by simp, ?_⟩
    simp [hNoWritten, Verdict.requireFact, Verdict.mkViol]

-- (40) Art. 43 § 2: timely written request by a party with evaluative serious question yields `openTexture`
theorem art43_unknown_serious_question_yields_openTexture :
    let req : Art43ReferralInput := {
      chamberJudgmentDate                     := ⟨2024, 1, 15⟩
      referralRequestDate                     := ⟨2024, 4, 10⟩
      requestedByParty                        := .yes
      writtenRequestSpecifyingSeriousQuestion := .yes
      seriousQuestionInterp                   := .unknown
      seriousIssueGeneralImp                  := .unknown
    }
    (evalArt43Referral req).status = .undet ∧
    (evalArt43Referral req).hasOpenTexture = true := by
  decide

-- (41) Art. 43 § 1: untimely referral fails full Art. 43 evaluation even if a serious question exists
theorem art43_untimely_referral_rejected_despite_serious_question :
    let lateReq : Art43ReferralInput := {
      chamberJudgmentDate                     := ⟨2024, 1, 15⟩
      referralRequestDate                     := ⟨2024, 4, 16⟩
      requestedByParty                        := .yes
      writtenRequestSpecifyingSeriousQuestion := .yes
      seriousQuestionInterp                   := .yes
      seriousIssueGeneralImp                  := .yes
    }
    (evalArt43Referral lateReq).status = .viol := by
  decide

-- (42) Art. 44 § 1: Grand Chamber judgment is immediately final ONLY when dates are valid & chronologically ordered
theorem art44_grand_chamber_judgment_immediately_final_valid_dates (inp : Art44FinalityInput)
    (hValid : validOrderedDates inp.judgmentDate inp.evaluationDate = true)
    (hGC : inp.formation = .grandChamber) :
    evalArt44Finality inp = .finalImmediateGrandChamber_Art44_1 ∧
    (evalArt44Finality inp).isFinal = true := by
  simp [evalArt44Finality, hValid, hGC, FinalityStatus.isFinal]

-- (43) Art. 44: invalid or inverted dates NEVER produce finality (for EITHER Grand Chamber OR Chamber)
theorem art44_invalid_or_inverted_dates_never_final (inp : Art44FinalityInput)
    (hBad : validOrderedDates inp.judgmentDate inp.evaluationDate = false) :
    evalArt44Finality inp = .undeterminedInvalidDates ∧
    (evalArt44Finality inp).isFinal = false := by
  simp [evalArt44Finality, hBad, FinalityStatus.isFinal]

-- (44) Art. 44 § 2(a)-(c): all three Chamber finality triggers, *Sarac v. Denmark* exact 3-month finality
--      date (`2024-04-09` -> `2024-07-09`), intra-day last-day openness, and inconsistent-boolean guards
theorem art44_chamber_finality_sarac_and_inconsistent_guards :
    let waiver : Art44FinalityInput :=
      ⟨.chamber, ⟨2024, 1, 15⟩, ⟨2024, 2, 1⟩, true, false, false, true⟩
    let saracFinal : Art44FinalityInput :=
      ⟨.chamber, ⟨2024, 4, 9⟩, ⟨2024, 7, 9⟩, false, false, false, true⟩
    let saracIntraDay : Art44FinalityInput :=
      ⟨.chamber, ⟨2024, 4, 9⟩, ⟨2024, 7, 9⟩, false, false, false, false⟩
    let rej : Art44FinalityInput :=
      ⟨.chamber, ⟨2024, 1, 15⟩, ⟨2024, 5, 10⟩, false, true, true, true⟩
    let pending : Art44FinalityInput :=
      ⟨.chamber, ⟨2024, 1, 15⟩, ⟨2024, 6, 1⟩, false, true, false, true⟩
    let badWaiverAndRef : Art44FinalityInput :=
      ⟨.chamber, ⟨2024, 1, 15⟩, ⟨2024, 3, 1⟩, true, true, false, true⟩
    let badRejWithoutRef : Art44FinalityInput :=
      ⟨.chamber, ⟨2024, 1, 15⟩, ⟨2024, 3, 1⟩, false, false, true, true⟩
    evalArt44Finality waiver = .finalByPartiesWaiver_Art44_2a ∧
    evalArt44Finality saracFinal = .finalByThreeMonthExpiry_Art44_2b ∧
    evalArt44Finality saracIntraDay = .notYetFinal ∧
    evalArt44Finality rej = .finalByPanelRejection_Art44_2c ∧
    evalArt44Finality pending = .notYetFinal ∧
    evalArt44Finality badWaiverAndRef = .inconsistentReferralFacts ∧
    (evalArt44Finality badWaiverAndRef).isFinal = false ∧
    evalArt44Finality badRejWithoutRef = .inconsistentReferralFacts ∧
    (evalArt44Finality badRejWithoutRef).isFinal = false := by
  decide

-- (45) Art. 30 pre-Protocol 15 (before 2021-08-01): a party's objection vetoed Chamber relinquishment
theorem art30_pre_protocol15_party_objection_vetoes_relinquishment :
    let preP15 : Art30RelinquishmentInput := {
      relinquishmentDate               := ⟨2021, 7, 31⟩
      beforeChamberJudgment            := .yes
      seriousQuestionInterp            := .yes
      inconsistentWithCaseLaw          := .yes
      rule72_3NoticeAndTwoWeekPeriod   := .yes
      partyObjected                    := .yes
      partyObjectedBeforeProtocol15Eif := false
    }
    (evalArt30Relinquishment preP15).status = .viol := by
  decide

-- (46) Protocol 15 Art. 8 § 2 transitional exception: a party objection lodged BEFORE 2021-08-01
--      STILL vetoes relinquishment EVEN IF the relinquishment decision occurs on/after 2021-08-01
theorem art30_protocol15_art8_2_pre_eif_objection_preserves_veto
    (inp : Art30RelinquishmentInput)
    (hValid : inp.relinquishmentDate.isValid = true)
    (hPreEifObj : inp.partyObjectedBeforeProtocol15Eif = true) :
    (evalArt30Relinquishment inp).status = .viol := by
  unfold evalArt30Relinquishment
  simp only [hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hPreEifObj]
  apply verdict_allOf_eq_viol_of_mem
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact requireFact_ne_conf _ _ _
    · exact requireFact_ne_conf _ _ _
    · exact verdict_or_ne_conf (requireEvaluative_ne_conf _ _ _) (requireEvaluative_ne_conf _ _ _)
    · simp [Verdict.mkViol]
  · refine ⟨Verdict.mkViol "Art.30+P15_Art8_2:pre_eif_party_objection_preserves_veto", by simp, rfl⟩

-- (47) Art. 30 post-Protocol 15 Art. 3 (on/after 2021-08-01, without a pre-EIF objection under
--      Art. 8 § 2): a party objection CANNOT veto relinquishment
theorem art30_post_protocol15_party_objection_cannot_veto_relinquishment
    (inp : Art30RelinquishmentInput)
    (hValid : inp.relinquishmentDate.isValid = true)
    (hAfter : protocol15EntryIntoForce.le inp.relinquishmentDate = true)
    (hNoPreEifObj : inp.partyObjectedBeforeProtocol15Eif = false)
    (hBef : inp.beforeChamberJudgment = .yes)
    (hNotice : inp.rule72_3NoticeAndTwoWeekPeriod = .yes)
    (hTrig : inp.seriousQuestionInterp = .yes) :
    (evalArt30Relinquishment inp).status = .sat := by
  have hNotLt : inp.relinquishmentDate.lt protocol15EntryIntoForce = false := by
    unfold SimpleDate.lt
    by_cases hle : inp.relinquishmentDate.le protocol15EntryIntoForce = true
    · have heq : inp.relinquishmentDate = protocol15EntryIntoForce :=
        simpleDate_le_antisymm _ _ hle hAfter
      simp [heq]
    · simp [hle]
  simp only [evalArt30Relinquishment, hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hNoPreEifObj, hBef, hNotice, hTrig, hNotLt]
  cases inp.inconsistentWithCaseLaw <;> rfl

-- (48) Rule 72 § 2 universal rule: potential case-law inconsistency ALWAYS triggers
--      mandatory relinquishment (`.mandatory_Rule72_2`), unconditionally with no override
theorem rule72_2_case_law_inconsistency_always_mandatory
    (inp : Art30RelinquishmentInput)
    (hInc : inp.inconsistentWithCaseLaw = .yes) :
    rule72RelinquishmentModality inp = .mandatory_Rule72_2 := by
  simp [rule72RelinquishmentModality, hInc]

-- (48b) Rule 72 §§ 1–3: distinguishes discretionary Rule 72 § 1 from mandatory Rule 72 § 2,
--       rejects neither trigger, and enforces Rule 72 § 3 notice/two-week observation period
theorem art30_rule72_modalities_and_notice_period :
    let mandatory : Art30RelinquishmentInput := {
      relinquishmentDate               := ⟨2024, 5, 1⟩
      beforeChamberJudgment            := .yes
      seriousQuestionInterp            := .no
      inconsistentWithCaseLaw          := .yes
      rule72_3NoticeAndTwoWeekPeriod   := .yes
      partyObjected                    := .yes
      partyObjectedBeforeProtocol15Eif := false
    }
    let discretionary : Art30RelinquishmentInput := {
      mandatory with seriousQuestionInterp := .yes, inconsistentWithCaseLaw := .no
    }
    let noTrigger : Art30RelinquishmentInput := {
      mandatory with seriousQuestionInterp := .no, inconsistentWithCaseLaw := .no
    }
    let missingNotice : Art30RelinquishmentInput := {
      mandatory with rule72_3NoticeAndTwoWeekPeriod := .no
    }
    rule72RelinquishmentModality mandatory = .mandatory_Rule72_2 ∧
    rule72RelinquishmentModality discretionary = .discretionary_Rule72_1 ∧
    rule72RelinquishmentModality noTrigger = .notTriggered ∧
    (evalArt30Relinquishment mandatory).status = .sat ∧
    (evalArt30Relinquishment noTrigger).status = .viol ∧
    (evalArt30Relinquishment missingNotice).status = .viol := by
  decide

-- (49) Art. 46 §§ 3–4 universal exact two-thirds majority equivalence
theorem cmTwoThirdsMajority_iff (v e : Nat) :
    cmTwoThirdsMajority v e = true ↔ e > 0 ∧ v ≤ e ∧ 3 * v ≥ 2 * e := by
  simp only [cmTwoThirdsMajority, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

-- (50) Art. 46 §§ 3–4 universal necessity: non-final judgment blocks CM referral
theorem art46_cm_referral_requires_final_judgment
    (inp : Art46CmReferralInput)
    (hNotFinal : inp.judgmentFinal = .no) :
    (evalArt46CmReferral inp).status = .viol := by
  unfold evalArt46CmReferral
  apply verdict_allOf_eq_viol_of_mem
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact requireFact_ne_conf _ _ _
    · exact requireEvaluative_ne_conf _ _ _
    · cases inp.isInfringementProceeding
      · simp [Verdict.mkSat]
      · exact requireFact_ne_conf _ _ _
    · exact evalArt46CmReferral_vMajority_ne_conf inp
  · refine ⟨Verdict.requireFact inp.judgmentFinal
        "Art.46:judgment_not_final"
        "Art.46:judgment_finality_fact", by simp, ?_⟩
    simp [hNotFinal, Verdict.requireFact, Verdict.mkViol]

-- (51) Art. 46 § 4 universal necessity: infringement referral strictly requires formal notice
theorem art46_4_infringement_referral_requires_formal_notice_universal
    (inp : Art46CmReferralInput)
    (hInf : inp.isInfringementProceeding = true)
    (hNoNotice : inp.formalNoticeServed = .no) :
    (evalArt46CmReferral inp).status = .viol := by
  unfold evalArt46CmReferral
  apply verdict_allOf_eq_viol_of_mem
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact requireFact_ne_conf _ _ _
    · exact requireEvaluative_ne_conf _ _ _
    · simp only [hInf, ↓reduceIte]
      exact requireFact_ne_conf _ _ _
    · exact evalArt46CmReferral_vMajority_ne_conf inp
  · refine ⟨if inp.isInfringementProceeding then
        Verdict.requireFact inp.formalNoticeServed
          "Art.46_4:missing_formal_notice_to_respondent_party"
          "Art.46_4:formal_notice_fact"
      else Verdict.mkSat, by simp, ?_⟩
    simp [hInf, hNoNotice, Verdict.requireFact, Verdict.mkViol]

-- (52) Art. 46 §§ 3–4 universal necessity: valid tally below 2/3 strictly fails referral
theorem art46_cm_referral_requires_two_thirds_majority_universal
    (inp : Art46CmReferralInput)
    (hPos : inp.cmEntitledTotal > 0)
    (hLe : inp.cmVotesFor ≤ inp.cmEntitledTotal)
    (hShort : 3 * inp.cmVotesFor < 2 * inp.cmEntitledTotal) :
    (evalArt46CmReferral inp).status = .viol := by
  have hNotZero : (inp.cmEntitledTotal == 0) = false := by
    simp; omega
  have hNotGt : (inp.cmVotesFor > inp.cmEntitledTotal) = false := by
    simp; omega
  have hMajFalse : cmTwoThirdsMajority inp.cmVotesFor inp.cmEntitledTotal = false := by
    simp only [cmTwoThirdsMajority, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    right
    omega
  unfold evalArt46CmReferral
  apply verdict_allOf_eq_viol_of_mem
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact requireFact_ne_conf _ _ _
    · exact requireEvaluative_ne_conf _ _ _
    · cases inp.isInfringementProceeding
      · simp [Verdict.mkSat]
      · exact requireFact_ne_conf _ _ _
    · exact evalArt46CmReferral_vMajority_ne_conf inp
  · refine ⟨if inp.cmEntitledTotal == 0 || inp.cmVotesFor > inp.cmEntitledTotal then
        Verdict.mkMissing "Art46:invalid_cm_vote_count"
      else if cmTwoThirdsMajority inp.cmVotesFor inp.cmEntitledTotal then
        Verdict.mkSat
      else
        Verdict.mkViol
          (if inp.isInfringementProceeding then "Art.46_4:cm_two_thirds_majority_not_met"
           else "Art.46_3:cm_two_thirds_majority_not_met"), by simp, ?_⟩
    simp [hNotZero, hNotGt, hMajFalse, Verdict.mkViol]

-- (53) Art. 46 §§ 3–4 invalid CM vote count (`entitled = 0` or `votes > entitled`) returns
--      `.undet (.missingFact "Art46:invalid_cm_vote_count")`, NOT `cm_two_thirds_majority_not_met`
theorem art46_cm_referral_invalid_vote_count_yields_missingFact
    (inp : Art46CmReferralInput)
    (hFin : inp.judgmentFinal = .yes)
    (hTrig : inp.cmSubstantiveTrigger = .yes)
    (hNot : inp.isInfringementProceeding = false ∨ inp.formalNoticeServed = .yes)
    (hBadVote : inp.cmEntitledTotal = 0 ∨ inp.cmVotesFor > inp.cmEntitledTotal) :
    (evalArt46CmReferral inp).status = .undet ∧
    (evalArt46CmReferral inp).hasMissingFact = true := by
  have hInv : (inp.cmEntitledTotal == 0 || inp.cmVotesFor > inp.cmEntitledTotal) = true := by
    rcases hBadVote with h0 | hgt
    · simp [h0]
    · simp [hgt]
  rcases hNot with hInterp | hNotice
  · simp [evalArt46CmReferral, hFin, hTrig, hInterp, hInv,
      Verdict.requireFact, Verdict.requireEvaluative, Verdict.allOf,
      Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet, Verdict.and, StatusTag.and,
      Verdict.hasMissingFact]
  · cases hInf : inp.isInfringementProceeding <;>
    simp [evalArt46CmReferral, hFin, hTrig, hInf, hNotice, hInv,
      Verdict.requireFact, Verdict.requireEvaluative, Verdict.allOf,
      Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet, Verdict.and, StatusTag.and,
      Verdict.hasMissingFact]

-- (54) Art. 46 § 3 vs § 4 contrast: interpretation referral needs 2/3 majority without § 4 formal notice
theorem art46_3_interpretation_referral_no_formal_notice_required :
    let validInterp : Art46CmReferralInput := {
      judgmentFinal := .yes
      isInfringementProceeding := false
      cmSubstantiveTrigger := .yes
      formalNoticeServed := .no
      cmVotesFor := 31
      cmEntitledTotal := 46
    }
    (evalArt46CmReferral validInterp).status = .sat := by
  decide

-- (55) Art. 46 § 1 compliance: failure to adopt general measures ALWAYS violates Art. 46 § 1
--      (prolonged bad faith NEVER downgrades `.viol` to `.undet`)
theorem art46_1_general_measures_noncompliance_always_viol
    (inp : Art46ExecutionInput)
    (hFin : inp.judgmentFinal = .yes)
    (hNoGen : inp.generalMeasuresComplied = .no) :
    (evalArt46_1Compliance inp).status = .viol := by
  unfold evalArt46_1Compliance
  rw [hFin]
  apply verdict_allOf_eq_viol_of_mem
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact requireFact_ne_conf _ _ _
    · exact requireFact_ne_conf _ _ _
    · simp only [hNoGen]
      cases inp.generalMeasuresProlongedBadFaith <;> simp [Verdict.mkViol]
  · refine ⟨match inp.generalMeasuresComplied with
      | .yes => Verdict.mkSat
      | .no =>
        if inp.generalMeasuresProlongedBadFaith then
          Verdict.mkViol "Art.46_1:prolonged_bad_faith_failure_to_adopt_general_measures"
        else
          Verdict.mkViol "Art.46_1:failure_to_adopt_general_measures"
      | .unknown => Verdict.mkOpenTexture (.custom "Art.46_1:general_measures_adequacy"), by simp, ?_⟩
    simp only [hNoGen]
    cases inp.generalMeasuresProlongedBadFaith <;> simp [Verdict.mkViol]

-- (56) Art. 46 § 1 & § 4: defiance of individual measures (`restitutio`) violates BOTH Art. 46 § 1
--      and Art. 46 § 4 infringement threshold across ALL 16 readings
theorem art46_defiance_of_individual_measures_violates_all_readings
    (r : RemediesReading) (inp : Art46ExecutionInput)
    (hFin : inp.judgmentFinal = .yes)
    (hNoInd : inp.individualMeasuresComplied = .no) :
    (evalArt46_1Compliance inp).status = .viol ∧
    (evalArt46_4Infringement r inp).status = .viol := by
  constructor
  · unfold evalArt46_1Compliance
    rw [hFin]
    apply verdict_allOf_eq_viol_of_mem
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact requireFact_ne_conf _ _ _
      · exact requireFact_ne_conf _ _ _
      · cases inp.generalMeasuresComplied with
        | yes => simp [Verdict.mkSat]
        | unknown => simp [Verdict.mkOpenTexture, Verdict.mkUndet]
        | no => cases inp.generalMeasuresProlongedBadFaith <;> simp [Verdict.mkViol]
    · refine ⟨Verdict.requireFact inp.individualMeasuresComplied
          "Art.46_1:failure_to_adopt_individual_measures_restitutio"
          "Art.46_1:individual_measures_compliance_fact", by simp, ?_⟩
      simp [hNoInd, Verdict.requireFact, Verdict.mkViol]
  · unfold evalArt46_4Infringement
    rw [hFin]
    apply verdict_allOf_eq_viol_of_mem
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact requireFact_ne_conf _ _ _
      · exact requireFact_ne_conf _ _ _
      · cases inp.generalMeasuresComplied with
        | yes => simp [Verdict.mkSat]
        | unknown => simp [Verdict.mkOpenTexture, Verdict.mkUndet]
        | no =>
          cases inp.generalMeasuresProlongedBadFaith <;>
            cases r.treatSystemicFailureAsInfringementTrigger <;>
            simp [Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]
    · refine ⟨Verdict.requireFact inp.individualMeasuresComplied
          "Art.46_4:failure_to_adopt_individual_measures_restitutio"
          "Art.46_4:individual_measures_compliance_fact", by simp, ?_⟩
      simp [hNoInd, Verdict.requireFact, Verdict.mkViol]

-- (57) Coordinate 4 independent effect & Art. 46 § 1 vs § 4 separation:
--      For ALL settings of coordinates 1–3, flipping coordinate 4 (`treatSystemicFailureAsInfringementTrigger`)
--      independently shifts Art. 46 § 4 infringement from `openTexture` (`false`) to `.viol` (`true`)
--      on prolonged bad-faith systemic failure, while Art. 46 § 1 compliance is `.viol` unconditionally
theorem art46_4_systemic_failure_axis_independent_effect (b1 b2 b3 : Bool) :
    let rOff : RemediesReading := ⟨b1, b2, b3, false⟩
    let rOn  : RemediesReading := ⟨b1, b2, b3, true⟩
    let systemicCase : Art46ExecutionInput := {
      judgmentFinal                    := .yes
      justSatisfactionPaid             := .yes
      individualMeasuresComplied       := .yes
      generalMeasuresComplied          := .no
      generalMeasuresProlongedBadFaith := true
    }
    (evalArt46_1Compliance systemicCase).status = .viol ∧
    (evalArt46_4Infringement rOn systemicCase).status = .viol ∧
    (evalArt46_4Infringement rOff systemicCase).status = .undet ∧
    (evalArt46_4Infringement rOff systemicCase).hasOpenTexture = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- (58) Art. 46 § 5 typed consequence & non-final guard:
--      a non-final judgment can NEVER be routed to `.referToCmForClosure`
theorem art46_5_non_final_judgment_never_routes_to_closure
    (r : RemediesReading) (ref : Art46CmReferralInput) (exec : Art46ExecutionInput)
    (hNotFinal : exec.judgmentFinal = .no) :
    evalArt46_4InfringementJudgment r ref exec = .referralInadmissibleOrNonFinal ∧
    art46_5Consequence (evalArt46_4InfringementJudgment r ref exec) = .noArt46_5ReferralInadmissible := by
  unfold evalArt46_4InfringementJudgment
  cases ref.isInfringementProceeding
  · simp [art46_5Consequence]
  · simp [hNotFinal, art46_5Consequence]

-- (59) Art. 46 § 5 typed routing on valid Art. 46 § 4 judgment outcomes
theorem art46_5_court_finding_routes_to_cm_measures_or_closure :
    art46_5Consequence .violationOfArt46_1Found = .referToCmForMeasures ∧
    art46_5Consequence .noViolationOfArt46_1Found = .referToCmForClosure ∧
    art46_5Consequence .referralInadmissibleOrNonFinal = .noArt46_5ReferralInadmissible ∧
    art46_5Consequence .undetermined = .pendingFurtherDetermination := by
  decide

-- (60) Rule 61 § 8: failure to comply with pilot judgment resumes adjourned clone applications
--      UNLESS the Court decides otherwise (`courtDecidedOtherwise = .no`)
theorem rule61_pilot_judgment_noncompliance_resumes_adjourned_clones
    (inp : Rule61PilotJudgmentInput)
    (hAdj : inp.cloneApplicationsAdjourned = true)
    (hFail : inp.stateCompliedWithPilot = .no)
    (hNoOther : inp.courtDecidedOtherwise = .no) :
    (evalRule61CloneResumption inp).status = .sat := by
  simp [evalRule61CloneResumption, hAdj, hFail, hNoOther, Verdict.allOf, Verdict.mkSat,
    Verdict.and, StatusTag.and]

-- (61) Rule 61 § 8 exception ("subject to any decision to the contrary"):
--      `courtDecidedOtherwise = .yes` defeats mandatory resumption; `.unknown` yields a factual
--      gap (`missingFact`), NOT evaluative `openTexture`
theorem rule61_8_court_decision_otherwise_defeats_or_undetermines_resumption
    (inp : Rule61PilotJudgmentInput)
    (hAdj : inp.cloneApplicationsAdjourned = true) :
    (inp.courtDecidedOtherwise = .yes → (evalRule61CloneResumption inp).status = .viol) ∧
    (inp.stateCompliedWithPilot = .no → inp.courtDecidedOtherwise = .unknown →
      (evalRule61CloneResumption inp).status = .undet ∧
      (evalRule61CloneResumption inp).hasMissingFact = true ∧
      (evalRule61CloneResumption inp).hasOpenTexture = false) := by
  constructor
  · intro hYes
    simp only [evalRule61CloneResumption, hAdj, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hYes]
    cases inp.stateCompliedWithPilot <;> rfl
  · intro hFail hUnk
    simp [evalRule61CloneResumption, hAdj, hFail, hUnk, Verdict.allOf, Verdict.mkSat,
      Verdict.mkMissing, Verdict.mkUndet, Verdict.and, StatusTag.and,
      Verdict.hasMissingFact, Verdict.hasOpenTexture]

-- (62) Landmark: *Ilgar Mammadov v. Azerbaijan* [GC] & *Kavala v. Türkiye* [GC] Art. 46 §§ 4–5
theorem landmark_ilgar_mammadov_and_kavala_gc (r : RemediesReading) :
    (evalArt46CmReferral ilgarMammadovCmReferral).status = .sat ∧
    (evalArt46_1Compliance ilgarMammadovExecution).status = .viol ∧
    evalArt46_4InfringementJudgment r ilgarMammadovCmReferral ilgarMammadovExecution =
      .violationOfArt46_1Found ∧
    art46_5Consequence (evalArt46_4InfringementJudgment r ilgarMammadovCmReferral ilgarMammadovExecution) =
      .referToCmForMeasures ∧
    (evalArt46CmReferral kavalaCmReferral).status = .sat ∧
    (evalArt46_1Compliance kavalaExecution).status = .viol ∧
    evalArt46_4InfringementJudgment r kavalaCmReferral kavalaExecution =
      .violationOfArt46_1Found ∧
    art46_5Consequence (evalArt46_4InfringementJudgment r kavalaCmReferral kavalaExecution) =
      .referToCmForMeasures := by
  cases r with
  | mk b1 b2 b3 b4 =>
    cases b4 <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- (63) Landmark: *Broniowski v. Poland* [GC] (2004 precursor codified in Rule 61 in 2011)
theorem landmark_broniowski_v_poland_gc :
    (evalRule61PilotJudgment broniowskiPilotCase).status = .sat ∧
    (evalRule61CloneResumption broniowskiPilotCase).status = .viol := by
  decide

-- (64) Protocol No. 16 Art. 5: advisory opinions are NEVER binding across ALL 16 readings
--      and ALL proceeding outcomes derived from `evalProtocol16Request`
theorem protocol16_advisory_opinions_never_binding
    (r : RemediesReading) (inp : Protocol16RequestInput) :
    protocol16OpinionIsBinding r inp = false := by
  unfold protocol16OpinionIsBinding
  cases evalProtocol16ProceedingOutcome inp <;> rfl

-- (64b) Protocol No. 16 Art. 5 + Rules 92–94 staged linkage:
--       An admissible request (`(evalProtocol16Request inp).status = .sat`) implies non-withdrawal;
--       it yields `.admissiblePendingPanelDecision_Rule93` while Panel review is pending,
--       `.refusedByPanelWithReasons_Rule93_4` on Panel refusal, and
--       `.advisoryOpinionNonBinding_Rule94` ONLY after Panel acceptance AND Grand Chamber delivery,
--       remaining strictly non-binding across ALL 16 readings.
theorem protocol16_admissible_request_yields_nonbinding_opinion
    (r : RemediesReading) (inp : Protocol16RequestInput)
    (hSat : (evalProtocol16Request inp).status = .sat)
    (hPanel : inp.panelAcceptedRequest = .yes)
    (hDelivered : inp.grandChamberDeliveredOpinion = .yes) :
    inp.requestWithdrawnByRequestingCourt = .no ∧
    evalProtocol16ProceedingOutcome inp = .advisoryOpinionNonBinding_Rule94 ∧
    protocol16OpinionIsBinding r inp = false := by
  have hNotWithdrawn : inp.requestWithdrawnByRequestingCourt = .no := by
    cases hw : inp.requestWithdrawnByRequestingCourt with
    | no => rfl
    | yes =>
      simp [evalProtocol16Request, hw, Verdict.mkViol] at hSat
    | unknown =>
      exfalso
      simp only [evalProtocol16Request, hw, Verdict.allOf, verdict_and_status] at hSat
      have hTailNeSat :
          (Verdict.mkMissing "Rule92_2_3:withdrawal_notification_fact").status ≠ .sat := by
        simp [Verdict.mkMissing, Verdict.mkUndet]
      have hAndNotSat : ∀ (a b : StatusTag), b ≠ .sat → StatusTag.and a b ≠ .sat := by
        intro a b hb
        cases a <;> cases b <;> simp_all [StatusTag.and]
      exact hAndNotSat _ _ (hAndNotSat _ _ (hAndNotSat _ _ (hAndNotSat _ _
        (hAndNotSat _ _ (hAndNotSat _ _ (hAndNotSat _ _ hTailNeSat)))))) hSat
  refine ⟨hNotWithdrawn, ?_, ?_⟩
  · simp [evalProtocol16ProceedingOutcome, hNotWithdrawn, hSat, hPanel, hDelivered]
  · simp [protocol16OpinionIsBinding, evalProtocol16ProceedingOutcome, hNotWithdrawn, hSat,
      hPanel, hDelivered, protocol16OutcomeIsBinding]

-- (64b2) Rule 93 §§ 3–5 & Rule 94 § 1 separation: satisfying request prerequisites alone
--        does NOT emit an issued advisory opinion; pending Panel review yields
--        `.admissiblePendingPanelDecision_Rule93` and Panel refusal yields `.refusedByPanelWithReasons_Rule93_4`.
theorem protocol16_admissible_request_pending_or_refused_by_panel
    (inp : Protocol16RequestInput)
    (hSat : (evalProtocol16Request inp).status = .sat)
    (hNotWithdrawn : inp.requestWithdrawnByRequestingCourt = .no) :
    evalProtocol16ProceedingOutcome { inp with panelAcceptedRequest := .unknown } =
      .admissiblePendingPanelDecision_Rule93 ∧
    evalProtocol16ProceedingOutcome { inp with panelAcceptedRequest := .no } =
      .refusedByPanelWithReasons_Rule93_4 := by
  have hEqU : evalProtocol16Request { inp with panelAcceptedRequest := .unknown } = evalProtocol16Request inp := rfl
  have hEqN : evalProtocol16Request { inp with panelAcceptedRequest := .no } = evalProtocol16Request inp := rfl
  constructor
  · unfold evalProtocol16ProceedingOutcome
    rw [hEqU, hSat]
    simp [hNotWithdrawn]
  · unfold evalProtocol16ProceedingOutcome
    rw [hEqN, hSat]
    simp [hNotWithdrawn]

-- (64c) Protocol No. 16 Rule 92 § 2.3: withdrawal by the requesting court ALWAYS terminates
--       and discontinues the advisory-opinion proceedings cleanly
theorem protocol16_withdrawal_discontinues_proceedings
    (r : RemediesReading) (inp : Protocol16RequestInput)
    (hWithdrawn : inp.requestWithdrawnByRequestingCourt = .yes) :
    (evalProtocol16Request inp).status = .viol ∧
    evalProtocol16ProceedingOutcome inp = .discontinuedByWithdrawal_Rule92_2_3 ∧
    protocol16OpinionIsBinding r inp = false := by
  simp [evalProtocol16Request, evalProtocol16ProceedingOutcome, protocol16OpinionIsBinding,
    protocol16OutcomeIsBinding, hWithdrawn, Verdict.mkViol]

-- (65) Protocol No. 16 universal necessity: non-designated court, Protocol not in force (Arts. 7–8),
--      missing Rule 92 § 2.1 supporting material, missing Rule 92 § 2.2 additional documents,
--      or Rule 92 § 2.3 withdrawal strictly terminates/rejects the request
theorem protocol16_universal_competence_and_rule92_necessity
    (inp : Protocol16RequestInput) :
    (inp.protocol16InForceForState = .no → (evalProtocol16Request inp).status = .viol) ∧
    (inp.designatedHighestCourt = .no → (evalProtocol16Request inp).status = .viol) ∧
    (inp.rule92_2_1SupportingMaterial = .no → (evalProtocol16Request inp).status = .viol) ∧
    (inp.additionalRelevantDocumentsProvided = .no → (evalProtocol16Request inp).status = .viol) ∧
    (inp.requestWithdrawnByRequestingCourt = .yes → (evalProtocol16Request inp).status = .viol) := by
  have hNe : ∀ v ∈ [
      Verdict.requireFact inp.protocol16InForceForState
        "P16_Arts7_8:protocol16_not_in_force_for_state"
        "P16_Arts7_8:entry_into_force_fact",
      Verdict.requireFact inp.designatedHighestCourt
        "P16_Art1_10:court_not_designated_highest_tribunal"
        "P16_Art1_10:designation_fact",
      Verdict.requireFact inp.pendingDomesticCase
        "P16_Art1_2:no_pending_domestic_case"
        "P16_Art1_2:pending_case_fact",
      Verdict.requireEvaluative inp.questionOfPrinciple
        "P16_Art1_1:not_a_question_of_principle"
        (.custom "P16_Art1_1:question_of_principle_threshold"),
      Verdict.requireFact inp.reasonedWithLegalFactualBackground
        "P16_Art1_3:unreasoned_request_or_missing_background"
        "P16_Art1_3:reasons_and_background_fact",
      Verdict.requireFact inp.rule92_2_1SupportingMaterial
        "Rule92_2_1:missing_supporting_legal_factual_material"
        "Rule92_2_1:supporting_material_fact",
      Verdict.requireFact inp.additionalRelevantDocumentsProvided
        "Rule92_2_2:missing_additional_relevant_documents"
        "Rule92_2_2:additional_relevant_documents_fact",
      match inp.requestWithdrawnByRequestingCourt with
      | .no => Verdict.mkSat
      | .yes => Verdict.mkViol "Rule92_2_3:request_withdrawn_proceedings_discontinued"
      | .unknown => Verdict.mkMissing "Rule92_2_3:withdrawal_notification_fact"
    ], v.status ≠ .conf := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact requireFact_ne_conf _ _ _
    · exact requireFact_ne_conf _ _ _
    · exact requireFact_ne_conf _ _ _
    · exact requireEvaluative_ne_conf _ _ _
    · exact requireFact_ne_conf _ _ _
    · exact requireFact_ne_conf _ _ _
    · exact requireFact_ne_conf _ _ _
    · cases inp.requestWithdrawnByRequestingCourt <;>
        simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hNotInForce
    unfold evalProtocol16Request
    cases hw : inp.requestWithdrawnByRequestingCourt
    · simp [Verdict.mkViol]
    · simp only [hw] at hNe
      exact verdict_allOf_eq_viol_of_mem hNe
        ⟨Verdict.requireFact inp.protocol16InForceForState
          "P16_Arts7_8:protocol16_not_in_force_for_state"
          "P16_Arts7_8:entry_into_force_fact", by simp,
          by simp [hNotInForce, Verdict.requireFact, Verdict.mkViol]⟩
    · simp only [hw] at hNe
      exact verdict_allOf_eq_viol_of_mem hNe
        ⟨Verdict.requireFact inp.protocol16InForceForState
          "P16_Arts7_8:protocol16_not_in_force_for_state"
          "P16_Arts7_8:entry_into_force_fact", by simp,
          by simp [hNotInForce, Verdict.requireFact, Verdict.mkViol]⟩
  · intro hNotDesig
    unfold evalProtocol16Request
    cases hw : inp.requestWithdrawnByRequestingCourt
    · simp [Verdict.mkViol]
    · simp only [hw] at hNe
      exact verdict_allOf_eq_viol_of_mem hNe
        ⟨Verdict.requireFact inp.designatedHighestCourt
          "P16_Art1_10:court_not_designated_highest_tribunal"
          "P16_Art1_10:designation_fact", by simp,
          by simp [hNotDesig, Verdict.requireFact, Verdict.mkViol]⟩
    · simp only [hw] at hNe
      exact verdict_allOf_eq_viol_of_mem hNe
        ⟨Verdict.requireFact inp.designatedHighestCourt
          "P16_Art1_10:court_not_designated_highest_tribunal"
          "P16_Art1_10:designation_fact", by simp,
          by simp [hNotDesig, Verdict.requireFact, Verdict.mkViol]⟩
  · intro hNoSupp
    unfold evalProtocol16Request
    cases hw : inp.requestWithdrawnByRequestingCourt
    · simp [Verdict.mkViol]
    · simp only [hw] at hNe
      exact verdict_allOf_eq_viol_of_mem hNe
        ⟨Verdict.requireFact inp.rule92_2_1SupportingMaterial
          "Rule92_2_1:missing_supporting_legal_factual_material"
          "Rule92_2_1:supporting_material_fact", by simp,
          by simp [hNoSupp, Verdict.requireFact, Verdict.mkViol]⟩
    · simp only [hw] at hNe
      exact verdict_allOf_eq_viol_of_mem hNe
        ⟨Verdict.requireFact inp.rule92_2_1SupportingMaterial
          "Rule92_2_1:missing_supporting_legal_factual_material"
          "Rule92_2_1:supporting_material_fact", by simp,
          by simp [hNoSupp, Verdict.requireFact, Verdict.mkViol]⟩
  · intro hNoAddDocs
    unfold evalProtocol16Request
    cases hw : inp.requestWithdrawnByRequestingCourt
    · simp [Verdict.mkViol]
    · simp only [hw] at hNe
      exact verdict_allOf_eq_viol_of_mem hNe
        ⟨Verdict.requireFact inp.additionalRelevantDocumentsProvided
          "Rule92_2_2:missing_additional_relevant_documents"
          "Rule92_2_2:additional_relevant_documents_fact", by simp,
          by simp [hNoAddDocs, Verdict.requireFact, Verdict.mkViol]⟩
    · simp only [hw] at hNe
      exact verdict_allOf_eq_viol_of_mem hNe
        ⟨Verdict.requireFact inp.additionalRelevantDocumentsProvided
          "Rule92_2_2:missing_additional_relevant_documents"
          "Rule92_2_2:additional_relevant_documents_fact", by simp,
          by simp [hNoAddDocs, Verdict.requireFact, Verdict.mkViol]⟩
  · intro hWithdrawn
    simp [evalProtocol16Request, hWithdrawn, Verdict.mkViol]

-- (66) Protocol No. 16 Arts. 1–2, 7–8, 10 & Rule 92 §§ 2.1–2.3: valid request vs. not-in-force,
--      non-designated court, no pending case, missing supporting material, missing additional docs,
--      withdrawn request discontinuance, unknown withdrawal fact, and panel reasons contrast
theorem protocol16_requirements_and_panel_reasons_contrast :
    let validPending   : Protocol16RequestInput := ⟨.yes, .yes, .yes, .yes, .yes, .yes, .yes, .no, .unknown, .unknown⟩
    let validDelivered : Protocol16RequestInput := ⟨.yes, .yes, .yes, .yes, .yes, .yes, .yes, .no, .yes, .yes⟩
    let validRefused   : Protocol16RequestInput := ⟨.yes, .yes, .yes, .yes, .yes, .yes, .yes, .no, .no, .no⟩
    let notInForce     : Protocol16RequestInput := ⟨.no,  .yes, .yes, .yes, .yes, .yes, .yes, .no, .unknown, .unknown⟩
    let nonDesignated  : Protocol16RequestInput := ⟨.yes, .no,  .yes, .yes, .yes, .yes, .yes, .no, .unknown, .unknown⟩
    let noPending      : Protocol16RequestInput := ⟨.yes, .yes, .no,  .yes, .yes, .yes, .yes, .no, .unknown, .unknown⟩
    let noSupportMat   : Protocol16RequestInput := ⟨.yes, .yes, .yes, .yes, .yes, .no,  .yes, .no, .unknown, .unknown⟩
    let noAddDocs      : Protocol16RequestInput := ⟨.yes, .yes, .yes, .yes, .yes, .yes, .no,  .no, .unknown, .unknown⟩
    let withdrawnReq   : Protocol16RequestInput := ⟨.yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .unknown, .unknown⟩
    let unkWithdrawn   : Protocol16RequestInput := ⟨.yes, .yes, .yes, .yes, .yes, .yes, .yes, .unknown, .unknown, .unknown⟩
    (evalProtocol16Request validPending).status = .sat ∧
    evalProtocol16ProceedingOutcome validPending = .admissiblePendingPanelDecision_Rule93 ∧
    evalProtocol16ProceedingOutcome validRefused = .refusedByPanelWithReasons_Rule93_4 ∧
    evalProtocol16ProceedingOutcome validDelivered = .advisoryOpinionNonBinding_Rule94 ∧
    protocol16OpinionIsBinding r_orthodox validDelivered = false ∧
    (evalProtocol16Request notInForce).status = .viol ∧
    (evalProtocol16Request nonDesignated).status = .viol ∧
    (evalProtocol16Request noPending).status = .viol ∧
    (evalProtocol16Request noSupportMat).status = .viol ∧
    (evalProtocol16Request noAddDocs).status = .viol ∧
    (evalProtocol16Request withdrawnReq).status = .viol ∧
    evalProtocol16ProceedingOutcome withdrawnReq = .discontinuedByWithdrawal_Rule92_2_3 ∧
    (evalProtocol16Request unkWithdrawn).status = .undet ∧
    (evalProtocol16Request unkWithdrawn).hasMissingFact = true ∧
    panelMustGiveReasonsForRefusal .protocol16AdvisoryOpinion = true ∧
    panelMustGiveReasonsForRefusal .art43GrandChamberReferral = false := by
  decide

end Echr.Reasoning.RemediesExecutionDefeasible

/-
  Echr/Reasoning/Articles13_14_ProtocolsDefeasible.lean
  Module M9 of `lean-echr`: Defeasible formalization of ECHR Articles 12, 13, 14
  and Substantive Protocols Nos. 1 (Arts. 1–3), 4 (Arts. 1–4), 7 (Arts. 1–5),
  and 12 (Art. 1) (Lean 4).

  Design principles:
    - Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
    - Uniform ratification and entry-into-force gate (`ProtocolBindingStatus`) across
      Protocols Nos. 1, 4, 7, and 12 prior to merits evaluation.
    - Faithful to the consolidated Council of Europe ECHR + Protocols text
      (`convention_eng.txt`) and Grand Chamber jurisprudence:
        * Art. 12: Right to marry (national-law regulation subject to very-essence
          open-texture guard)
        * Art. 13: Right to an effective remedy (*Boyle and Rice*, *Kudla v. Poland* [GC],
          *M.S.S. v. Belgium and Greece* [GC], *De Souza Ribeiro v. France* [GC],
          *Khlaifia and Others v. Italy* [GC]) with typed `Art13RiskProfile`
        * Art. 14 vs Protocol 12 Art. 1: Ancillary ambit requirement vs general
          non-discrimination for bound States; active `DiscriminationForm` dispatch
          (*Carson* [GC], *D.H. and Others* [GC], *Thlimmenos* [GC]); *Sejdić and Finci*
          [GC] § 44 bar on exclusive/decisive ethnic or racial basis and §§ 50–51
          House of Peoples (Art. 14 + P1 Art. 3) vs Presidency (P12 Art. 1) split
        * Protocol 1 Art. 1: Protection of property — distinct 3-rule architecture
          (*Sporrong and Lonnroth*, *James and Others* §§ 58–66 aliens-only general
          principles of international law, *Jahn and Others* [GC])
        * Protocol 1 Art. 2: Right to education (*Leyla Sahin* [GC], *Catan* [GC])
        * Protocol 1 Art. 3: Right to free elections at reasonable intervals by secret
          ballot ensuring free expression of the opinion of the people (*Hirst (no. 2)* [GC])
        * Protocol 4 Arts. 1–4: Debt imprisonment (Art. 1), freedom of movement with
          distinct § 3 three-stage `pressingSocialNeed` vs § 4 *Garib* [GC] public-interest
          in particular areas (Art. 2), absolute ban on expulsion/refusal of nationals
          (Art. 3), absolute ban on collective expulsion of aliens with group-nexus scope
          and *N.D. and N.T. v. Spain* [GC] two-prong state-attributable-obstacles check
          (*Hirsi Jamaa* [GC], *Khlaifia* [GC], *N.D. and N.T.* [GC])
        * Protocol 7 Arts. 1–5: Alien expulsion safeguards where § 2 prior expulsion
          (public-order necessity vs national-security grounds) only defers and never
          extinguishes post-expulsion exercise of § 1(a)–(c) (Art. 1); criminal appeal
          with § 2 exhaustive exceptions short-circuiting unknown review (Art. 2);
          wrongful conviction compensation requiring conclusive miscarriage of justice
          with compensation short-circuit (Art. 3); non-derogable *ne bis in idem*
          preserving simultaneous uncertainties (*Sergey Zolotukhin v. Russia* [GC],
          *A and B v. Norway* [GC], P7 Art. 4 § 2–3) (Art. 4); spousal equality (Art. 5)
    - 16-reading interpretive coordinate space (`Articles13_14_ProtocolsReading`)
      separating universal treaty invariants from Grand Chamber interpretive axes.
-/

import Echr.Core.Date
import Echr.Core.Verdict
import Echr.Core.Defeasible
import Echr.Core.Corpus

namespace Echr.Reasoning.Articles13_14_ProtocolsDefeasible

open Echr.Core.Date
open Echr.Core.Verdict
open Echr.Core.Defeasible
open Echr.Core.Corpus

/-! ### 0. Uniform Protocol Bindingness Gate (Protocols Nos. 1, 4, 7, and 12) -/

/-- Ratification and entry-into-force status of an optional ECHR Protocol
    (Nos. 1, 4, 7, or 12) with respect to the Respondent State at the relevant date. -/
inductive ProtocolBindingStatus where
  | boundAtRelevantDate
  | notRatifiedOrNotYetInForce
  | bindingUnknown
  deriving DecidableEq, Repr

/-- Derive `ProtocolBindingStatus` deterministically from calendar dates rather than
    manual boolean assertions: checks `SimpleDate.isValid` on all supplied dates, verifies
    `entryIntoForce ≤ eventDate`, and excludes events occurring on or after an effective
    denunciation date (`denunciationEffective ≤ eventDate`). Any invalid calendar date
    yields `.bindingUnknown` (fail-closed). -/
def deriveProtocolBinding
    (ratificationEntryIntoForce : Option SimpleDate)
    (denunciationEffective : Option SimpleDate)
    (eventDate : SimpleDate) : ProtocolBindingStatus :=
  let denInvalid :=
    match denunciationEffective with
    | some den => !den.isValid
    | none => false
  if !eventDate.isValid || denInvalid then
    .bindingUnknown
  else
    match ratificationEntryIntoForce with
    | none => .notRatifiedOrNotYetInForce
    | some eif =>
      if !eif.isValid then
        .bindingUnknown
      else if eventDate.lt eif then
        .notRatifiedOrNotYetInForce
      else
        match denunciationEffective with
        | none => .boundAtRelevantDate
        | some den =>
          if den.le eventDate then
            .notRatifiedOrNotYetInForce
          else
            .boundAtRelevantDate

/-- Uniform Protocol applicability gate checked before merits across P1, P4, P7, and P12. -/
def evalWithProtocolBinding (protoCode : String) (binding : ProtocolBindingStatus)
    (merits : Verdict) : Verdict :=
  match binding with
  | .notRatifiedOrNotYetInForce => Verdict.mkSat
  | .bindingUnknown => Verdict.mkMissing s!"{protoCode}:protocol_binding_status_fact"
  | .boundAtRelevantDate => merits

/-- Uniform `RuleApplicability` check for optional Protocol bindingness. -/
def protocolBindingApplicability (protoCode : String) (binding : ProtocolBindingStatus) :
    RuleApplicability :=
  match binding with
  | .boundAtRelevantDate => .applicable
  | .notRatifiedOrNotYetInForce =>
    .inapplicablePrereq s!"{protoCode}:protocol_not_ratified_or_not_yet_in_force"
  | .bindingUnknown =>
    .undetermined (.missingFact s!"{protoCode}:protocol_binding_status_fact") []

/-! ### 1. 16-Reading Interpretive Coordinate Space -/

/-- Axis 1: Scrutiny applied to suspect discrimination grounds and exclusive/decisive
    ethnic or racial criteria under Art. 14 / P12 Art. 1. -/
inductive Art14ScrutinyReading where
  | veryWeightyReasonsRequired  -- Canonical GC doctrine (*Burden*, *Konstantin Markin*, *D.H.*, *Sejdić and Finci* § 44)
  | deferentialMarginAllowed    -- Wider margin allowing ordinary evaluative justification
  deriving DecidableEq, Repr

/-- Axis 2: Compensation standard for formal deprivation of property under P1 Art. 1 Rule 2.
    Under `strictReasonableCompensation` (canonical *James* / *Jahn* [GC]), uncompensated
    non-exceptional deprivation is an immediate `.viol`. Under `exceptionalCircumstancesPermitted`,
    it is NEVER unconditionally `.sat`; it remains subject to open-texture exceptional
    fair-balance scrutiny (and still yields `.viol` if fair balance fails). -/
inductive P1Art1CompensationReading where
  | strictReasonableCompensation       -- Canonical *James* / *Jahn* [GC]
  | exceptionalCircumstancesPermitted  -- Defers non-exceptional uncompensated deprivation to open-texture review (never `.sat`)
  deriving DecidableEq, Repr

/-- Axis 3: Own-culpable-conduct exception to P4 Art. 4 collective expulsion. -/
inductive P4Art4OwnConductReading where
  | ndNtExceptionRecognised           -- Canonical *N.D. and N.T. v. Spain* [GC] (2020)
  | strictIndividualExaminationAlways -- Strict *Hirsi Jamaa* [GC] reading without own-conduct defeat
  deriving DecidableEq, Repr

/-- Axis 4: Dual administrative/criminal proceedings under P7 Art. 4 *ne bis in idem*. -/
inductive P7Art4DualProceedingsReading where
  | aAndBCloseConnectionRecognised  -- Canonical *A and B v. Norway* [GC] (2016)
  | strictZolotukhinBar             -- Strict *Sergey Zolotukhin v. Russia* [GC] (2009) bar
  deriving DecidableEq, Repr

/-- 16-reading interpretive coordinate space (2 x 2 x 2 x 2) for Arts. 13–14 and Protocols. -/
structure Articles13_14_ProtocolsReading where
  art14SuspectScrutiny      : Art14ScrutinyReading
  p1Art1CompensationAxis    : P1Art1CompensationReading
  p4Art4OwnConductAxis      : P4Art4OwnConductReading
  p7Art4DualProceedingsAxis : P7Art4DualProceedingsReading
  deriving DecidableEq, Repr

/-- Canonical Strasbourg Grand Chamber reading across all 4 axes. -/
def canonicalReading : Articles13_14_ProtocolsReading :=
  { art14SuspectScrutiny      := .veryWeightyReasonsRequired
    p1Art1CompensationAxis    := .strictReasonableCompensation
    p4Art4OwnConductAxis      := .ndNtExceptionRecognised
    p7Art4DualProceedingsAxis := .aAndBCloseConnectionRecognised }

/-- Complete enumeration of all 16 interpretive readings. -/
def allReadings : List Articles13_14_ProtocolsReading :=
  let a1 : List Art14ScrutinyReading := [.veryWeightyReasonsRequired, .deferentialMarginAllowed]
  let a2 : List P1Art1CompensationReading := [.strictReasonableCompensation, .exceptionalCircumstancesPermitted]
  let a3 : List P4Art4OwnConductReading := [.ndNtExceptionRecognised, .strictIndividualExaminationAlways]
  let a4 : List P7Art4DualProceedingsReading := [.aAndBCloseConnectionRecognised, .strictZolotukhinBar]
  a1.flatMap fun x1 =>
    a2.flatMap fun x2 =>
      a3.flatMap fun x3 =>
        a4.map fun x4 => ⟨x1, x2, x3, x4⟩

/-! ### 2. Article 12 — Right to Marry -/

/-- Input for ECHR Article 12 (Right to marry and found a family). -/
structure Art12Input where
  marriageableAgeAndScope     : TriBool
  restrictionImposed          : TriBool
  prescribedByNationalLaw     : TriBool
  impairsVeryEssence          : TriBool
  arbitraryOrDisproportionate : TriBool
  deriving DecidableEq, Repr

/-- Evaluate ECHR Article 12: national laws may regulate the exercise of the right
    to marry, provided the restriction is lawful, non-arbitrary, proportionate,
    and does not impair the very essence of the right (evaluative open texture if unknown). -/
def evalArt12 (inp : Art12Input) : Verdict :=
  match inp.marriageableAgeAndScope with
  | .no => Verdict.mkSat
  | .unknown => Verdict.mkMissing "Art12:scope_fact"
  | .yes =>
    match inp.restrictionImposed with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "Art12:restriction_fact"
    | .yes =>
      let vLaw := Verdict.requireFact inp.prescribedByNationalLaw
        "Art12:restriction_without_national_law"
        "Art12:national_law_fact"
      let vEssence :=
        match inp.impairsVeryEssence with
        | .no => Verdict.mkSat
        | .yes => Verdict.mkViol "Art12:impairs_very_essence_of_right_to_marry"
        | .unknown => Verdict.mkOpenTexture (.custom "Art12:very_essence_impairment")
      let vProp :=
        match inp.arbitraryOrDisproportionate with
        | .no => Verdict.mkSat
        | .yes => Verdict.mkViol "Art12:arbitrary_or_disproportionate_restriction"
        | .unknown => Verdict.mkOpenTexture .proportionalityStrictoSensu
      Verdict.allOf [vLaw, vEssence, vProp]

/-! ### 3. Article 13 — Right to an Effective Remedy -/

/-- Typed risk profile determining when Article 13 strictly mandates automatic
    suspensive effect (*M.S.S. v. Belgium and Greece* [GC] § 293 vs
    *De Souza Ribeiro v. France* [GC] §§ 82–83 and *Khlaifia* [GC] § 281). -/
inductive Art13RiskProfile where
  /-- Arguable Art. 2 or Art. 3 risk (including refoulement / P4 Art. 4 with Art. 2/3 risk):
      automatic suspensive effect is strictly required (*M.S.S.* [GC]). -/
  | art2Or3IrreversibleRefoulement
  /-- Art. 8 removal or standalone P4 Art. 4 complaint without Art. 2/3 risk:
      automatic suspensive effect is NOT strictly mandatory (*De Souza Ribeiro* §§ 82–83,
      *Khlaifia* § 281), but the remedy must remain practically accessible and must not
      be rendered illusory by rushed removal (*De Souza Ribeiro* §§ 94–96). -/
  | art8RemovalOrP4Art4WithoutArt2Or3Risk
  /-- Standard non-removal Convention claim (e.g., *Kudla* length of proceedings). -/
  | standardNonRemoval
  deriving DecidableEq, Repr

/-- Input for ECHR Article 13 (*Boyle and Rice*, *Kudla v. Poland* [GC],
    *M.S.S. v. Belgium and Greece* [GC], *De Souza Ribeiro v. France* [GC],
    *Khlaifia and Others v. Italy* [GC]). -/
structure Art13Input where
  /-- Arguable claim of a violation of another substantive Convention/Protocol right.
      Does NOT require an established violation of that substantive right! -/
  arguableConventionClaim               : TriBool
  /-- Recorded to prove Art. 13 independence from actual substantive breach and guard
      contradictory inputs (`substantiveViolationEstablished = .yes` with `arguableConventionClaim = .no`). -/
  substantiveViolationEstablished       : TriBool := .no
  /-- Domestic remedy available and effective in law. -/
  remedyEffectiveInLaw                  : TriBool
  /-- Domestic remedy effective and accessible in practice (not illusory). -/
  remedyEffectiveInPractice             : TriBool
  /-- Capable of providing appropriate redress (preventive or compensatory). -/
  capableOfProvidingRedress             : TriBool
  /-- Art. 13 explicitly bars immunity merely because perpetrators acted in official capacity. -/
  blockedByOfficialCapacityImmunity     : TriBool := .no
  /-- Risk profile distinguishing Art. 2/3 refoulement from Art. 8 / standalone P4 Art. 4 removal. -/
  riskProfile                           : Art13RiskProfile := .standardNonRemoval
  /-- Whether domestic remedy has automatic suspensive effect (explicit / `.unknown`, no optimistic `.yes` default). -/
  automaticSuspensiveEffect             : TriBool := .unknown
  /-- For `art8RemovalOrP4Art4WithoutArt2Or3Risk`: whether rushed removal rendered the
      remedy practically illusory (*De Souza Ribeiro* [GC] §§ 94–96). -/
  remedyRenderedIllusoryByRushedRemoval : TriBool := .no
  deriving DecidableEq, Repr

/-- Applicability gate for Article 13 (requires an arguable substantive claim and guards
    inconsistent substantive-breach-without-arguable-claim inputs). -/
def art13Applicability (inp : Art13Input) : RuleApplicability :=
  match inp.arguableConventionClaim, inp.substantiveViolationEstablished with
  | .no, .yes =>
    .undetermined (.missingFact "Art13:inconsistent_substantive_violation_without_arguable_claim") []
  | .no, _ => .inapplicablePrereq "Art13:no_arguable_convention_claim"
  | .unknown, _ => .undetermined (.missingFact "Art13:arguable_claim_fact") []
  | .yes, _ => .applicable

/-- Evaluate ECHR Article 13 (independent of whether substantive violation is established). -/
def evalArt13 (inp : Art13Input) : Verdict :=
  match inp.arguableConventionClaim, inp.substantiveViolationEstablished with
  | .no, .yes =>
    Verdict.mkMissing "Art13:inconsistent_substantive_violation_without_arguable_claim"
  | .no, _ => Verdict.mkSat
  | .unknown, _ => Verdict.mkMissing "Art13:arguable_claim_fact"
  | .yes, _ =>
    let vLaw := Verdict.requireFact inp.remedyEffectiveInLaw
      "Art13:no_effective_remedy_in_law"
      "Art13:remedy_in_law_fact"
    let vPractice := Verdict.requireFact inp.remedyEffectiveInPractice
      "Art13:no_effective_remedy_in_practice"
      "Art13:remedy_in_practice_fact"
    let vRedress := Verdict.requireFact inp.capableOfProvidingRedress
      "Art13:remedy_incapable_of_redress"
      "Art13:remedy_redress_fact"
    let vOfficial :=
      match inp.blockedByOfficialCapacityImmunity with
      | .no => Verdict.mkSat
      | .yes => Verdict.mkViol "Art13:remedy_blocked_by_official_capacity"
      | .unknown => Verdict.mkMissing "Art13:official_capacity_block_fact"
    let vSuspensive :=
      match inp.riskProfile with
      | .art2Or3IrreversibleRefoulement =>
        Verdict.requireFact inp.automaticSuspensiveEffect
          "Art13:missing_automatic_suspensive_effect_for_art2_or_3_refoulement"
          "Art13:automatic_suspensive_effect_fact"
      | .art8RemovalOrP4Art4WithoutArt2Or3Risk =>
        match inp.remedyRenderedIllusoryByRushedRemoval with
        | .no => Verdict.mkSat
        | .yes => Verdict.mkViol "Art13:art8_or_p4_art4_removal_remedy_rendered_illusory_by_rushed_removal"
        | .unknown => Verdict.mkMissing "Art13:rushed_removal_illusory_remedy_fact"
      | .standardNonRemoval =>
        Verdict.mkSat
    Verdict.allOf [vLaw, vPractice, vRedress, vOfficial, vSuspensive]

/-! ### 4. Article 14 (Ancillary Non-Discrimination) vs Protocol 12 Art. 1 (General) -/

/-- Non-exhaustive protected grounds listed in Art. 14 and Protocol 12 Art. 1,
    plus ECtHR Grand Chamber recognised suspect statuses. -/
inductive DiscriminationGround where
  | sex
  | race
  | colour
  | language
  | religion
  | politicalOrOtherOpinion
  | nationalOrSocialOrigin
  | nationalMinority
  | property
  | birth
  | sexualOrientation
  | disability
  | nationality
  | otherStatus
  deriving DecidableEq, Repr

/-- Suspect grounds triggering the ECtHR "very weighty reasons" scrutiny
    (*D.H. and Others* [GC], *Burden* [GC], *Konstantin Markin* [GC], *Andrejeva* [GC]). -/
def DiscriminationGround.isSuspect : DiscriminationGround → Bool
  | .race | .colour | .sex | .sexualOrientation | .birth
  | .nationality | .disability | .religion | .nationalMinority => true
  | .language | .politicalOrOtherOpinion | .nationalOrSocialOrigin
  | .property | .otherStatus => false

/-- Modes of discrimination actively dispatched by Art. 14 and P12 Art. 1 evaluators. -/
inductive DiscriminationForm where
  | directAnalogous                  -- *Carson* [GC]: unequal treatment of analogous/relevantly similar situations
  | indirectDisproportionateImpact   -- *D.H. and Others* [GC]: facially neutral rule disproportionately prejudicing a group
  | thlimmenosSignificantlyDifferent -- *Thlimmenos* [GC]: identical treatment of significantly different situations
  deriving DecidableEq, Repr

/-- Shared substantive discrimination facts (used by both Art. 14 and P12 Art. 1). -/
structure DiscriminationFacts where
  ground                                   : DiscriminationGround
  form                                     : DiscriminationForm
  /-- Comparative trigger for `directAnalogous` (*Carson* [GC]):
      persons in analogous / relevantly similar situations treated differently. -/
  analogousSituationsTreatedDifferently    : TriBool := .no
  /-- Comparative trigger for `indirectDisproportionateImpact` (*D.H. and Others* [GC]):
      facially neutral rule or practice has disproportionate prejudicial impact on a group. -/
  neutralRuleDisproportionateGroupImpact   : TriBool := .no
  /-- Comparative trigger for `thlimmenosSignificantlyDifferent` (*Thlimmenos* [GC]):
      persons in significantly different situations treated identically without differentiation. -/
  significantlyDifferentTreatedIdentically : TriBool := .no
  /-- *Sejdić and Finci* [GC] § 44 / *Timishev* § 58: differential treatment based
      exclusively or to a decisive extent on ethnic origin or race is not capable of
      being objectively justified in a contemporary democratic society. -/
  exclusiveOrDecisiveEthnicRacialBasis     : TriBool := .no
  /-- Does the measure pursue a legitimate aim? -/
  legitimateAim                            : TriBool
  /-- Reasonable relationship of proportionality between means and aim
      (open texture: `reasonableAndObjectiveJustificationArt14`). -/
  reasonableRelationshipOfProportionality  : TriBool
  /-- Whether "very weighty reasons" justify differential treatment on a suspect ground. -/
  veryWeightyReasons                       : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Evaluate objective and reasonable justification under Art. 14 / P12 Art. 1,
    actively dispatching on `DiscriminationForm` and enforcing the *Sejdić and Finci*
    [GC] § 44 bar against exclusive/decisive ethnic or racial criteria. -/
def evalDiscriminationJustification (codePrefix : String)
    (r : Articles13_14_ProtocolsReading) (f : DiscriminationFacts) : Verdict :=
  let (engaged, formTag, missingTriggerLabel) :=
    match f.form with
    | .directAnalogous =>
      (f.analogousSituationsTreatedDifferently,
       "direct_analogous",
       s!"{codePrefix}:direct_analogous_differential_treatment_fact")
    | .indirectDisproportionateImpact =>
      (f.neutralRuleDisproportionateGroupImpact,
       "indirect_disproportionate_impact",
       s!"{codePrefix}:indirect_disproportionate_impact_fact")
    | .thlimmenosSignificantlyDifferent =>
      (f.significantlyDifferentTreatedIdentically,
       "thlimmenos_failure_to_differentiate",
       s!"{codePrefix}:thlimmenos_significantly_different_fact")
  match engaged with
  | .no => Verdict.mkSat
  | .unknown => Verdict.mkMissing missingTriggerLabel
  | .yes =>
    let vEthnicBar :=
      match r.art14SuspectScrutiny with
      | .veryWeightyReasonsRequired =>
        match f.exclusiveOrDecisiveEthnicRacialBasis with
        | .yes =>
          Verdict.mkViol s!"{codePrefix}:{formTag}:exclusive_or_decisive_ethnic_racial_basis_incapable_of_justification"
        | .no => Verdict.mkSat
        | .unknown =>
          Verdict.mkMissing s!"{codePrefix}:{formTag}:exclusive_or_decisive_ethnic_racial_basis_fact"
      | .deferentialMarginAllowed =>
        Verdict.mkSat
    let vAim := Verdict.requireFact f.legitimateAim
      s!"{codePrefix}:{formTag}:no_legitimate_aim"
      s!"{codePrefix}:{formTag}:legitimate_aim_fact"
    let vProp := Verdict.requireEvaluative f.reasonableRelationshipOfProportionality
      s!"{codePrefix}:{formTag}:no_objective_and_reasonable_justification"
      .reasonableAndObjectiveJustificationArt14
    let vSuspect :=
      if f.ground.isSuspect then
        match r.art14SuspectScrutiny with
        | .veryWeightyReasonsRequired =>
          Verdict.requireEvaluative f.veryWeightyReasons
            s!"{codePrefix}:{formTag}:missing_very_weighty_reasons_for_suspect_ground"
            .reasonableAndObjectiveJustificationArt14
        | .deferentialMarginAllowed =>
          Verdict.mkSat
      else
        Verdict.mkSat
    Verdict.allOf [vEthnicBar, vAim, vProp, vSuspect]

/-- Input for ECHR Article 14 (ancillary prohibition of discrimination). -/
structure Art14Input where
  /-- Facts MUST fall within the ambit of another Convention or ratified Protocol right.
      No violation of the substantive right is required, only ambit! -/
  withinConventionAmbit           : TriBool
  /-- Recorded to verify Art. 14 autonomy from actual substantive breach and guard
      contradictory inputs (`substantiveViolationEstablished = .yes` with `withinConventionAmbit = .no`). -/
  substantiveViolationEstablished : TriBool := .no
  facts                           : DiscriminationFacts
  deriving DecidableEq, Repr

/-- Applicability gate for Article 14: strictly ancillary to Convention/Protocol ambit,
    guarding contradictory substantive-violation-outside-ambit inputs. -/
def art14Applicability (inp : Art14Input) : RuleApplicability :=
  match inp.withinConventionAmbit, inp.substantiveViolationEstablished with
  | .no, .yes =>
    .undetermined (.missingFact "Art14:inconsistent_substantive_violation_outside_ambit") []
  | .no, _ => .inapplicablePrereq "Art14:outside_convention_ambit"
  | .unknown, _ => .undetermined (.missingFact "Art14:convention_ambit_fact") []
  | .yes, _ => .applicable

/-- Evaluate ECHR Article 14. Outside the ambit of any Convention/Protocol right,
    Art. 14 has no independent existence and cannot be violated. -/
def evalArt14 (r : Articles13_14_ProtocolsReading) (inp : Art14Input) : Verdict :=
  match inp.withinConventionAmbit, inp.substantiveViolationEstablished with
  | .no, .yes =>
    Verdict.mkMissing "Art14:inconsistent_substantive_violation_outside_ambit"
  | .no, _ => Verdict.mkSat
  | .unknown, _ => Verdict.mkMissing "Art14:convention_ambit_fact"
  | .yes, _ => evalDiscriminationJustification "Art14" r inp.facts

/-- Input for Protocol No. 12 Article 1 (general prohibition of discrimination). -/
structure Protocol12Art1Input where
  /-- Protocol No. 12 binds ONLY High Contracting Parties for which it is ratified and in force. -/
  protocolBinding                              : ProtocolBindingStatus
  /-- Covers ANY right set forth by domestic law (P12 Art. 1 § 1) or ANY act of a
      public authority (P12 Art. 1 § 2), regardless of Convention ambit! -/
  rightSetForthByDomesticLawOrPublicAuthority  : TriBool
  /-- Recorded purely to prove P12 Art. 1 applies even when outside Convention ambit. -/
  withinConventionAmbit                        : TriBool := .no
  facts                                        : DiscriminationFacts
  deriving DecidableEq, Repr

/-- Applicability gate for Protocol 12 Art. 1. -/
def protocol12Art1Applicability (inp : Protocol12Art1Input) : RuleApplicability :=
  match inp.protocolBinding with
  | .notRatifiedOrNotYetInForce =>
    .inapplicablePrereq "P12-Art1:protocol_not_ratified_or_not_yet_in_force"
  | .bindingUnknown =>
    .undetermined (.missingFact "P12-Art1:protocol_binding_status_fact") []
  | .boundAtRelevantDate =>
    match inp.rightSetForthByDomesticLawOrPublicAuthority with
    | .yes => .applicable
    | .no => .inapplicablePrereq "P12-Art1:no_domestic_law_right_or_public_authority_act"
    | .unknown => .undetermined (.missingFact "P12-Art1:domestic_law_or_public_authority_fact") []

/-- Evaluate Protocol No. 12 Article 1 (no Convention ambit required for bound States). -/
def evalProtocol12Art1 (r : Articles13_14_ProtocolsReading) (inp : Protocol12Art1Input) : Verdict :=
  evalWithProtocolBinding "P12-Art1" inp.protocolBinding <|
    match inp.rightSetForthByDomesticLawOrPublicAuthority with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "P12-Art1:domestic_law_or_public_authority_fact"
    | .yes => evalDiscriminationJustification "P12-Art1" r inp.facts

/-! ### 5. Protocol No. 1 — Property (Art. 1), Education (Art. 2), Free Elections (Art. 3) -/

/-- The three distinct rules of Protocol 1 Article 1 (*Sporrong and Lonnroth v. Sweden*). -/
inductive P1Art1Rule where
  | firstRulePeacefulEnjoyment   -- General principle of peaceful enjoyment (para. 1, 1st sentence)
  | secondRuleDeprivation        -- Formal or de facto deprivation of possessions (para. 1, 2nd sentence)
  | thirdRuleControlOfUse        -- Control of use in the general interest or securing taxes/contributions/penalties (para. 2)
  deriving DecidableEq, Repr

/-- Input for Protocol 1 Article 1 (Protection of property). -/
structure P1Art1Input where
  protocolBinding                            : ProtocolBindingStatus
  possessionExists                           : TriBool
  interference                               : TriBool
  rule                                       : P1Art1Rule
  providedForByLaw                           : TriBool
  lawAccessibleAndForeseeable                : TriBool
  inPublicOrGeneralInterest                  : TriBool
  /-- Rule 3 (para. 2) explicit alternative basis: enforcing laws to secure the payment
      of taxes or other contributions or penalties. -/
  securingTaxesContributionsOrPenalties      : TriBool := .no
  /-- Rule 2 (*James and Others* §§ 58–66): whether the affected owner is a foreign
      national / alien; "the general principles of international law" in Rule 2 apply
      specifically to non-nationals, not to a State's own nationals. -/
  ownerIsForeignNational                     : TriBool := .no
  /-- Rule 2 (*James and Others*): compliance with general principles of international law
      (evaluated when `ownerIsForeignNational` is `.yes`, or guards missing nationality fact). -/
  consistentWithGeneralPrinciplesIntlLaw     : TriBool := .yes
  /-- Rule 2 deprivation: compensation reasonably related to value of property. -/
  compensationReasonablyRelated              : TriBool := .yes
  /-- Rule 2 (*Jahn and Others* [GC]): exceptional circumstances justifying no compensation. -/
  exceptionalCircumstancesNoCompensation     : TriBool := .no
  /-- Fair balance between general interest and individual fundamental right (open texture). -/
  fairBalanceAchieved                        : TriBool
  deriving DecidableEq, Repr

/-- Evaluate Protocol 1 Article 1 across all three distinct *Sporrong and Lonnroth* rules. -/
def evalP1Art1 (r : Articles13_14_ProtocolsReading) (inp : P1Art1Input) : Verdict :=
  evalWithProtocolBinding "P1-Art1" inp.protocolBinding <|
    match inp.possessionExists with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "P1-Art1:possession_existence_fact"
    | .yes =>
      match inp.interference with
      | .no => Verdict.mkSat
      | .unknown => Verdict.mkMissing "P1-Art1:interference_fact"
      | .yes =>
        match inp.rule with
        | .firstRulePeacefulEnjoyment =>
          let vLawBasis := Verdict.requireFact inp.providedForByLaw
            "P1-Art1_Rule1:interference_not_provided_for_by_law"
            "P1-Art1_Rule1:legal_basis_fact"
          let vLawQuality := Verdict.requireEvaluative inp.lawAccessibleAndForeseeable
            "P1-Art1_Rule1:law_lacks_accessibility_or_foreseeability"
            .qualityOfLawForeseeability
          let vInterest := Verdict.requireFact inp.inPublicOrGeneralInterest
            "P1-Art1_Rule1:no_public_or_general_interest"
            "P1-Art1_Rule1:public_or_general_interest_fact"
          let vFairBalance := Verdict.requireEvaluative inp.fairBalanceAchieved
            "P1-Art1_Rule1:individual_and_excessive_burden_no_fair_balance"
            .fairBalanceP1Art1
          Verdict.allOf [vLawBasis, vLawQuality, vInterest, vFairBalance]
        | .thirdRuleControlOfUse =>
          let vLawBasis := Verdict.requireFact inp.providedForByLaw
            "P1-Art1_Rule3:control_of_use_not_provided_for_by_law"
            "P1-Art1_Rule3:legal_basis_fact"
          let vLawQuality := Verdict.requireEvaluative inp.lawAccessibleAndForeseeable
            "P1-Art1_Rule3:law_lacks_accessibility_or_foreseeability"
            .qualityOfLawForeseeability
          -- Rule 3 permits control of use in the general interest OR securing taxes/contributions/penalties
          let vGeneralInterest := Verdict.requireFact inp.inPublicOrGeneralInterest
            "P1-Art1_Rule3:no_general_interest_for_control_of_use"
            "P1-Art1_Rule3:general_interest_fact"
          let vFiscalBasis := Verdict.requireFact inp.securingTaxesContributionsOrPenalties
            "P1-Art1_Rule3:not_securing_taxes_contributions_or_penalties"
            "P1-Art1_Rule3:fiscal_enforcement_fact"
          let vRule3Aim := vGeneralInterest.or vFiscalBasis
          let vFairBalance := Verdict.requireEvaluative inp.fairBalanceAchieved
            "P1-Art1_Rule3:disproportionate_control_of_use_no_fair_balance"
            .fairBalanceP1Art1
          Verdict.allOf [vLawBasis, vLawQuality, vRule3Aim, vFairBalance]
        | .secondRuleDeprivation =>
          let vLawBasis := Verdict.requireFact inp.providedForByLaw
            "P1-Art1_Rule2:deprivation_not_provided_for_by_law"
            "P1-Art1_Rule2:legal_basis_fact"
          let vLawQuality := Verdict.requireEvaluative inp.lawAccessibleAndForeseeable
            "P1-Art1_Rule2:law_lacks_accessibility_or_foreseeability"
            .qualityOfLawForeseeability
          let vInterest := Verdict.requireFact inp.inPublicOrGeneralInterest
            "P1-Art1_Rule2:deprivation_not_in_public_interest"
            "P1-Art1_Rule2:public_interest_fact"
          -- Per *James and Others* §§ 58–66, "general principles of international law" apply to aliens only
          let vIntlLaw :=
            match inp.ownerIsForeignNational with
            | .no => Verdict.mkSat
            | .yes =>
              Verdict.requireFact inp.consistentWithGeneralPrinciplesIntlLaw
                "P1-Art1_Rule2:contrary_to_general_principles_of_international_law"
                "P1-Art1_Rule2:general_principles_intl_law_fact"
            | .unknown =>
              match inp.consistentWithGeneralPrinciplesIntlLaw with
              | .yes => Verdict.mkSat
              | _ => Verdict.mkMissing "P1-Art1_Rule2:owner_nationality_for_intl_law_fact"
          let vComp :=
            match inp.compensationReasonablyRelated, inp.exceptionalCircumstancesNoCompensation with
            | .yes, _ => Verdict.mkSat
            | _, .yes => Verdict.mkSat
            | .no, .no =>
              match r.p1Art1CompensationAxis with
              | .strictReasonableCompensation =>
                Verdict.mkViol "P1-Art1_Rule2:deprivation_without_reasonable_compensation"
              | .exceptionalCircumstancesPermitted =>
                -- Never unconditionally `.sat`: non-exceptional uncompensated taking
                -- requires open-texture fair-balance scrutiny (and violates if fair balance fails).
                Verdict.mkOpenTexture (.custom "P1-Art1_Rule2:uncompensated_deprivation_fair_balance_scrutiny")
            | _, _ => Verdict.mkOpenTexture .fairBalanceP1Art1
          let vFairBalance := Verdict.requireEvaluative inp.fairBalanceAchieved
            "P1-Art1_Rule2:deprivation_individual_and_excessive_burden_no_fair_balance"
            .fairBalanceP1Art1
          Verdict.allOf [vLawBasis, vLawQuality, vInterest, vIntlLaw, vComp, vFairBalance]

/-- Input for Protocol 1 Article 2 (Right to education — *Leyla Sahin* [GC], *Catan* [GC]). -/
structure P1Art2Input where
  protocolBinding                         : ProtocolBindingStatus
  restrictionOrDenialOfAccess             : TriBool
  impairsVeryEssenceOfEducation           : TriBool := .no
  foreseeableLegalBasis                   : TriBool := .yes
  legitimateAim                           : TriBool := .yes
  proportionateToAim                      : TriBool := .yes
  /-- Second sentence: parents' religious and philosophical convictions. -/
  parentalConvictionsEngaged              : Bool := false
  convictionsAttainCogencySeriousness     : TriBool := .yes
  stateRespectedPluralismNoIndoctrination : TriBool := .yes
  deriving DecidableEq, Repr

/-- Evaluate Protocol 1 Article 2 (access to education + parental convictions). -/
def evalP1Art2 (inp : P1Art2Input) : Verdict :=
  evalWithProtocolBinding "P1-Art2" inp.protocolBinding <|
    let vAccess :=
      match inp.restrictionOrDenialOfAccess with
      | .no => Verdict.mkSat
      | .unknown => Verdict.mkMissing "P1-Art2:access_restriction_fact"
      | .yes =>
        let vEssence :=
          match inp.impairsVeryEssenceOfEducation with
          | .no => Verdict.mkSat
          | .yes => Verdict.mkViol "P1-Art2:impairs_very_essence_of_right_to_education"
          | .unknown => Verdict.mkOpenTexture (.custom "P1-Art2:very_essence_impairment")
        let vLaw := Verdict.requireEvaluative inp.foreseeableLegalBasis
          "P1-Art2:restriction_not_foreseeable_by_law"
          .qualityOfLawForeseeability
        let vAim := Verdict.requireFact inp.legitimateAim
          "P1-Art2:no_legitimate_aim"
          "P1-Art2:legitimate_aim_fact"
        let vProp := Verdict.requireEvaluative inp.proportionateToAim
          "P1-Art2:disproportionate_education_restriction"
          .proportionalityStrictoSensu
        Verdict.allOf [vEssence, vLaw, vAim, vProp]
    let vParents :=
      if !inp.parentalConvictionsEngaged then
        Verdict.mkSat
      else
        match inp.convictionsAttainCogencySeriousness with
        | .no => Verdict.mkSat
        | .unknown => Verdict.mkMissing "P1-Art2:parental_convictions_cogency_fact"
        | .yes =>
          Verdict.requireFact inp.stateRespectedPluralismNoIndoctrination
            "P1-Art2:disrespect_for_parents_religious_or_philosophical_convictions"
            "P1-Art2:pluralism_no_indoctrination_fact"
    vAccess.and vParents

/-- Input for Protocol 1 Article 3 (Right to free elections — *Hirst (no. 2)* [GC]). -/
structure P1Art3Input where
  protocolBinding                        : ProtocolBindingStatus
  /-- Applies specifically to the choice of the legislature (not purely executive elections). -/
  concernsLegislature                    : TriBool
  /-- Treaty institutional prong 1: free elections held at reasonable intervals. -/
  electionsHeldAtReasonableIntervals     : TriBool := .yes
  /-- Treaty institutional prong 2: elections conducted by secret ballot. -/
  electionsBySecretBallot                : TriBool := .yes
  /-- Treaty institutional prong 3: conditions ensuring free expression of the opinion of the people. -/
  conditionsEnsureFreeExpressionOfPeople : TriBool := .yes
  /-- Individual restriction on active (voting) or passive (candidacy) electoral rights. -/
  restrictionOnVotingOrCandidacy         : TriBool
  /-- Blanket, automatic, indiscriminate restriction (e.g., *Hirst (no. 2)* [GC] prisoner ban). -/
  blanketAutomaticDisenfranchisement     : TriBool := .no
  impairsVeryEssenceOrFreeExpression     : TriBool := .no
  lawfulAndNonArbitrary                  : TriBool := .yes
  legitimateAim                          : TriBool := .yes
  proportionate                          : TriBool := .yes
  deriving DecidableEq, Repr

/-- Evaluate Protocol 1 Article 3 (institutional prongs: reasonable intervals, secret ballot,
    free expression of the opinion of the people; plus individual restriction guards). -/
def evalP1Art3 (inp : P1Art3Input) : Verdict :=
  evalWithProtocolBinding "P1-Art3" inp.protocolBinding <|
    match inp.concernsLegislature with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "P1-Art3:legislature_scope_fact"
    | .yes =>
      let vIntervals := Verdict.requireEvaluative inp.electionsHeldAtReasonableIntervals
        "P1-Art3:elections_not_at_reasonable_intervals"
        (.custom "P1-Art3:reasonable_intervals")
      let vSecretBallot := Verdict.requireFact inp.electionsBySecretBallot
        "P1-Art3:elections_not_by_secret_ballot"
        "P1-Art3:secret_ballot_fact"
      let vFreeExpr := Verdict.requireEvaluative inp.conditionsEnsureFreeExpressionOfPeople
        "P1-Art3:conditions_fail_free_expression_of_people"
        (.custom "P1-Art3:free_expression_of_opinion_of_people")
      let vRestriction :=
        match inp.restrictionOnVotingOrCandidacy, inp.blanketAutomaticDisenfranchisement with
        | .no, .yes =>
          Verdict.mkMissing "P1-Art3:inconsistent_blanket_disenfranchisement_without_restriction"
        | .no, _ => Verdict.mkSat
        | .unknown, _ => Verdict.mkMissing "P1-Art3:electoral_restriction_fact"
        | .yes, _ =>
          let vBlanket :=
            match inp.blanketAutomaticDisenfranchisement with
            | .no => Verdict.mkSat
            | .yes => Verdict.mkViol "P1-Art3:blanket_automatic_disenfranchisement_hirst"
            | .unknown => Verdict.mkMissing "P1-Art3:blanket_disenfranchisement_fact"
          let vEssence :=
            match inp.impairsVeryEssenceOrFreeExpression with
            | .no => Verdict.mkSat
            | .yes => Verdict.mkViol "P1-Art3:impairs_very_essence_of_free_elections"
            | .unknown => Verdict.mkOpenTexture (.custom "P1-Art3:very_essence_impairment")
          let vLaw := Verdict.requireFact inp.lawfulAndNonArbitrary
            "P1-Art3:arbitrary_or_unlawful_electoral_restriction"
            "P1-Art3:lawfulness_fact"
          let vAim := Verdict.requireFact inp.legitimateAim
            "P1-Art3:no_legitimate_aim"
            "P1-Art3:legitimate_aim_fact"
          let vProp := Verdict.requireEvaluative inp.proportionate
            "P1-Art3:disproportionate_electoral_restriction"
            .proportionalityStrictoSensu
          Verdict.allOf [vBlanket, vEssence, vLaw, vAim, vProp]
      Verdict.allOf [vIntervals, vSecretBallot, vFreeExpr, vRestriction]

/-! ### 6. Protocol No. 4 — Debt Imprisonment (Art. 1), Movement (Art. 2),
          Nationals (Art. 3), Collective Expulsion of Aliens (Art. 4) -/

/-- Input for Protocol 4 Article 1 (Prohibition of imprisonment for debt). -/
structure P4Art1Input where
  protocolBinding                 : ProtocolBindingStatus
  deprivedOfLiberty               : TriBool
  /-- Must be *merely* on the ground of inability to fulfil a contractual obligation
      (not fraud, criminal fine, or deliberate refusal despite means). -/
  solelyInabilityToFulfilContract : TriBool
  deriving DecidableEq, Repr

/-- Evaluate Protocol 4 Article 1 (absolute prohibition). -/
def evalP4Art1 (inp : P4Art1Input) : Verdict :=
  evalWithProtocolBinding "P4-Art1" inp.protocolBinding <|
    match inp.deprivedOfLiberty with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "P4-Art1:deprivation_of_liberty_fact"
    | .yes =>
      match inp.solelyInabilityToFulfilContract with
      | .no => Verdict.mkSat
      | .yes => Verdict.mkViol "P4-Art1:imprisonment_solely_for_inability_to_fulfil_contract"
      | .unknown => Verdict.mkMissing "P4-Art1:contractual_inability_sole_ground_fact"

/-- Which limb of Protocol 4 Article 2 is engaged (§ 1 internal movement/residence vs § 2 leaving). -/
inductive P4Art2Right where
  | movementAndResidenceP4Art2_1
  | leaveAnyCountryP4Art2_2
  deriving DecidableEq, Repr

/-- Exhaustive legitimate aims under Protocol 4 Article 2 § 3 and § 4, plus unlisted sentinel. -/
inductive P4Art2Aim where
  | nationalSecurity
  | publicSafety
  | maintenanceOfOrdrePublic
  | preventionOfCrime
  | protectionOfHealthOrMorals
  | protectionOfRightsAndFreedomsOfOthers
  | publicInterestInParticularArea  -- Distinct § 4 treaty test (*Garib* [GC]): ONLY for § 1 in particular areas
  | unlistedAim (label : String)
  deriving DecidableEq, Repr

/-- Closed-list validity check for Protocol 4 Article 2 § 3 aims (note: § 4
    `publicInterestInParticularArea` is evaluated directly under its own § 4 test,
    NOT under § 3 `pressingSocialNeed`). -/
def P4Art2Aim.isValidSec3Aim : P4Art2Aim → Bool
  | .nationalSecurity
  | .publicSafety
  | .maintenanceOfOrdrePublic
  | .preventionOfCrime
  | .protectionOfHealthOrMorals
  | .protectionOfRightsAndFreedomsOfOthers => true
  | .publicInterestInParticularArea => false
  | .unlistedAim _ => false

/-- Input for Protocol 4 Article 2 (Freedom of movement).
    § 3 restrictions are evaluated via `evalThreeStageInterference` (`pressingSocialNeed`),
    whereas § 4 particular-area restrictions on § 1 movement/residence are evaluated directly
    under the distinct *Garib v. the Netherlands* [GC] test (law + public interest in a
    democratic society / fair balance, without requiring § 3 `pressingSocialNeed`). -/
structure P4Art2Input where
  protocolBinding             : ProtocolBindingStatus
  right                       : P4Art2Right
  /-- Required for § 1 (everyone *lawfully* within the territory); not required for § 2. -/
  lawfullyWithinTerritory     : TriBool := .yes
  interference                : TriBool
  domesticLegalBasis          : TriBool
  lawAccessibleAndForeseeable : TriBool
  invokedAim                  : P4Art2Aim
  restrictedToParticularArea  : Bool := false
  aimFactuallyGenuine         : TriBool
  /-- Used ONLY under § 3 ("necessary in a democratic society"); NOT required for § 4 (*Garib* [GC]). -/
  pressingSocialNeed          : TriBool
  /-- Proportionality / fair balance (for § 3 proportionality and § 4 public-interest justification). -/
  proportionateMeasure        : TriBool
  ulteriorPurposeArt18        : TriBool := .no
  deriving DecidableEq, Repr

/-- Convert `P4Art2Input` into canonical `ThreeStageInput` for § 3 evaluation. -/
def P4Art2Input.toThreeStageSec3 (inp : P4Art2Input) : ThreeStageInput :=
  { articleCode                 := "P4-Art2"
    interference                := inp.interference
    domesticLegalBasis          := inp.domesticLegalBasis
    lawAccessibleAndForeseeable := inp.lawAccessibleAndForeseeable
    aimInArticleClosedList      := inp.invokedAim.isValidSec3Aim
    aimFactuallyGenuine         := inp.aimFactuallyGenuine
    pressingSocialNeed          := inp.pressingSocialNeed
    proportionateMeasure        := inp.proportionateMeasure
    ulteriorPurposeArt18        := inp.ulteriorPurposeArt18 }

/-- Evaluate Protocol 4 Article 2 § 4 directly (*Garib v. the Netherlands* [GC]):
    in particular areas, § 1 restrictions must be in accordance with law and justified
    by the public interest in a democratic society (fair balance / proportionality
    open texture), without routing through § 3 `pressingSocialNeed`. -/
private def evalP4Art2Sec4 (inp : P4Art2Input) : Verdict :=
  match inp.interference with
  | .no => Verdict.mkSat
  | .unknown => Verdict.mkMissing "P4-Art2_4:interference_fact"
  | .yes =>
    if !inp.restrictedToParticularArea then
      Verdict.mkViol "P4-Art2_4:public_interest_ground_requires_particular_area"
    else
      let vLawBasis := Verdict.requireFact inp.domesticLegalBasis
        "P4-Art2_4:no_domestic_legal_basis"
        "P4-Art2_4:domestic_legal_basis_fact"
      let vLawQuality := Verdict.requireEvaluative inp.lawAccessibleAndForeseeable
        "P4-Art2_4:law_lacks_quality_foreseeability"
        .qualityOfLawForeseeability
      let vPublicInterest := Verdict.requireFact inp.aimFactuallyGenuine
        "P4-Art2_4:no_genuine_public_interest"
        "P4-Art2_4:public_interest_fact"
      let vJustifiedInDemSoc := Verdict.requireEvaluative inp.proportionateMeasure
        "P4-Art2_4:not_justified_by_public_interest_in_democratic_society"
        (.custom "P4-Art2_4:garib_public_interest_fair_balance")
      let vArt18 :=
        match inp.ulteriorPurposeArt18 with
        | .no => Verdict.mkSat
        | .yes => Verdict.mkViol "P4-Art2_4+Art18:ulterior_purpose_restriction"
        | .unknown => Verdict.mkOpenTexture .ulteriorPurposeProofArt18
      Verdict.allOf [vLawBasis, vLawQuality, vPublicInterest, vJustifiedInDemSoc, vArt18]

/-- Evaluate Protocol 4 Article 2, dispatching § 4 (*Garib* [GC]) separately from § 3. -/
def evalP4Art2 (inp : P4Art2Input) : Verdict :=
  evalWithProtocolBinding "P4-Art2" inp.protocolBinding <|
    match inp.right with
    | .movementAndResidenceP4Art2_1 =>
      match inp.lawfullyWithinTerritory with
      | .no => Verdict.mkSat
      | .unknown => Verdict.mkMissing "P4-Art2:lawful_presence_fact"
      | .yes =>
        match inp.invokedAim with
        | .publicInterestInParticularArea => evalP4Art2Sec4 inp
        | _ => evalThreeStageInterference inp.toThreeStageSec3
    | .leaveAnyCountryP4Art2_2 =>
      evalThreeStageInterference inp.toThreeStageSec3

/-- Input for Protocol 4 Article 3 (Prohibition of expulsion or refusal of entry of nationals). -/
structure P4Art3Input where
  protocolBinding                : ProtocolBindingStatus
  isNationalOfRespondentState    : TriBool
  expelledIndividualOrCollective : TriBool
  deprivedOfRightToEnter         : TriBool
  /-- Explicitly ignored: P4 Art. 3 is ABSOLUTE; public order/proportionality cannot defeat it. -/
  invokedPublicOrderOrSecurity   : Bool := false
  claimedProportionality         : TriBool := .yes
  deriving DecidableEq, Repr

/-- Evaluate Protocol 4 Article 3 (ABSOLUTE prohibition — no limitation clause). -/
def evalP4Art3 (inp : P4Art3Input) : Verdict :=
  evalWithProtocolBinding "P4-Art3" inp.protocolBinding <|
    match inp.isNationalOfRespondentState with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "P4-Art3:nationality_fact"
    | .yes =>
      let vExpel :=
        match inp.expelledIndividualOrCollective with
        | .no => Verdict.mkSat
        | .yes => Verdict.mkViol "P4-Art3_1:expulsion_of_national_prohibited"
        | .unknown => Verdict.mkMissing "P4-Art3_1:expulsion_fact"
      let vEntry :=
        match inp.deprivedOfRightToEnter with
        | .no => Verdict.mkSat
        | .yes => Verdict.mkViol "P4-Art3_2:refusal_of_entry_of_national_prohibited"
        | .unknown => Verdict.mkMissing "P4-Art3_2:refusal_of_entry_fact"
      vExpel.and vEntry

/-- Input for Protocol 4 Article 4 (Prohibition of collective expulsion of aliens —
    *Hirsi Jamaa* [GC], *Khlaifia* [GC], *N.D. and N.T. v. Spain* [GC]). -/
structure P4Art4Input where
  protocolBinding                                     : ProtocolBindingStatus
  isAlien                                             : TriBool
  /-- Includes extraterritorial maritime interceptions under Art. 1 jurisdiction (*Hirsi Jamaa* [GC]). -/
  stateJurisdictionExercised                          : TriBool
  expulsionOrPushbackOccurred                         : TriBool
  /-- Explicit scope prerequisite: link to a measure targeting a group of aliens
      (an individual standalone expulsion without group nexus falls outside P4 Art. 4 scope). -/
  collectiveMeasureOrGroupNexus                       : TriBool
  /-- Genuine, objective, individualised examination of each person's circumstances
      with effective opportunity to submit arguments against expulsion (*Khlaifia* [GC]). -/
  genuineIndividualisedExamination                    : TriBool
  /-- *N.D. and N.T.* [GC] prong (a): State provided genuine and effective legal entry procedures. -/
  genuineEffectiveAccessToLawfulEntry                 : TriBool := .no
  /-- *N.D. and N.T.* [GC] prong (b): absence of cogent reasons based on objective facts
      attributable to the Respondent State preventing use of those legal entry procedures. -/
  noCogentReasonsAttributableToStatePreventingLegalEntry : TriBool := .no
  /-- *N.D. and N.T.* [GC] prong (c): lack of individual decision solely due to own culpable conduct. -/
  lackOfIndividualDecisionDueToOwnCulpableConduct     : TriBool := .no
  /-- Explicitly ignored: P4 Art. 4 is ABSOLUTE; public order/migration pressure cannot justify it. -/
  invokedPublicOrderOrMigrationPressure               : Bool := false
  /-- Explicitly ignored: proportionality balancing is inapplicable to P4 Art. 4. -/
  claimedProportionality                              : TriBool := .yes
  deriving DecidableEq, Repr

/-- Evaluate Protocol 4 Article 4 (ABSOLUTE prohibition of collective expulsion of aliens). -/
def evalP4Art4 (r : Articles13_14_ProtocolsReading) (inp : P4Art4Input) : Verdict :=
  evalWithProtocolBinding "P4-Art4" inp.protocolBinding <|
    let scope :=
      inp.isAlien.and
        (inp.stateJurisdictionExercised.and
          (inp.expulsionOrPushbackOccurred.and inp.collectiveMeasureOrGroupNexus))
    match scope with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "P4-Art4:alien_jurisdiction_expulsion_group_nexus_scope_fact"
    | .yes =>
      match inp.genuineIndividualisedExamination with
      | .yes => Verdict.mkSat
      | .unknown => Verdict.mkMissing "P4-Art4:genuine_individualised_examination_fact"
      | .no =>
        match r.p4Art4OwnConductAxis with
        | .strictIndividualExaminationAlways =>
          Verdict.mkViol "P4-Art4:collective_expulsion_without_individual_examination"
        | .ndNtExceptionRecognised =>
          let ownConductDefeat :=
            inp.genuineEffectiveAccessToLawfulEntry.and
              (inp.noCogentReasonsAttributableToStatePreventingLegalEntry.and
                inp.lackOfIndividualDecisionDueToOwnCulpableConduct)
          match ownConductDefeat with
          | .yes => Verdict.mkSat
          | .no => Verdict.mkViol "P4-Art4:collective_expulsion_without_individual_examination"
          | .unknown => Verdict.mkMissing "P4-Art4:nd_nt_own_conduct_facts"

/-! ### 7. Protocol No. 7 — Expulsion Safeguards (Art. 1), Criminal Appeal (Art. 2),
          Wrongful Conviction (Art. 3), Ne Bis in Idem (Art. 4), Spousal Equality (Art. 5) -/

/-- Input for Protocol 7 Article 1 (Procedural safeguards relating to expulsion of lawfully
    resident aliens — *Guide Art. 1 P7* §§ 87–89).
    Under § 2, prior expulsion ONLY defers the timing of the § 1(a)–(c) safeguards and NEVER
    extinguishes them: all three safeguards must still be exercisable post-expulsion. -/
structure P7Art1Input where
  protocolBinding                     : ProtocolBindingStatus
  lawfullyResidentAlien               : TriBool
  expulsionMeasure                    : TriBool
  decisionInAccordanceWithLaw         : TriBool
  /-- Exercisable prior to expulsion (when `expelledBeforeSafeguards = false`) OR
      post-expulsion (when `expelledBeforeSafeguards = true`, *Guide Art. 1 P7* §§ 87–89). -/
  allowedToSubmitReasons              : TriBool
  /-- Exercisable prior to expulsion OR post-expulsion. -/
  allowedCaseReview                   : TriBool
  /-- Exercisable prior to expulsion OR post-expulsion. -/
  allowedRepresentation               : TriBool
  /-- Whether expulsion was executed prior to the exercise of § 1(a)–(c). -/
  expelledBeforeSafeguards            : Bool := false
  /-- § 2 ground 1: prior expulsion is *necessary in the interests of public order*. -/
  necessaryInInterestsOfPublicOrder   : TriBool := .no
  /-- § 2 ground 2: prior expulsion is *grounded on reasons of national security*. -/
  groundedOnReasonsOfNationalSecurity : TriBool := .no
  deriving DecidableEq, Repr

/-- Evaluate Protocol 7 Article 1. § 2 prior expulsion requires EITHER necessity in the
    interests of public order OR national security grounds, AND NEVER extinguishes the
    post-expulsion exercise of the three § 1(a)–(c) safeguards. -/
def evalP7Art1 (inp : P7Art1Input) : Verdict :=
  evalWithProtocolBinding "P7-Art1" inp.protocolBinding <|
    match inp.lawfullyResidentAlien.and inp.expulsionMeasure with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "P7-Art1:lawful_residence_or_expulsion_fact"
    | .yes =>
      let vLaw := Verdict.requireFact inp.decisionInAccordanceWithLaw
        "P7-Art1:expulsion_not_in_accordance_with_law"
        "P7-Art1:legal_basis_fact"
      let vPriorTiming :=
        if inp.expelledBeforeSafeguards then
          let vPublicOrder := Verdict.requireEvaluative inp.necessaryInInterestsOfPublicOrder
            "P7-Art1_2:prior_expulsion_not_necessary_for_public_order"
            (.custom "P7-Art1_2:public_order_necessity")
          let vNatSec := Verdict.requireFact inp.groundedOnReasonsOfNationalSecurity
            "P7-Art1_2:prior_expulsion_not_grounded_on_national_security"
            "P7-Art1_2:national_security_ground_fact"
          vPublicOrder.or vNatSec
        else
          Verdict.mkSat
      let timingTag := if inp.expelledBeforeSafeguards then "_post_expulsion" else ""
      let vSafeguards :=
        Verdict.allOf [
          Verdict.requireFact inp.allowedToSubmitReasons
            s!"P7-Art1_1a{timingTag}:denied_right_to_submit_reasons"
            s!"P7-Art1_1a{timingTag}:submit_reasons_fact",
          Verdict.requireFact inp.allowedCaseReview
            s!"P7-Art1_1b{timingTag}:denied_case_review"
            s!"P7-Art1_1b{timingTag}:case_review_fact",
          Verdict.requireFact inp.allowedRepresentation
            s!"P7-Art1_1c{timingTag}:denied_representation"
            s!"P7-Art1_1c{timingTag}:representation_fact"
        ]
      Verdict.allOf [vLaw, vPriorTiming, vSafeguards]

/-- Exhaustive exceptions under Protocol 7 Article 2 § 2. -/
inductive P7Art2Exception where
  | none
  | minorOffencePrescribedByLaw
  | triedFirstInstanceByHighestTribunal
  | convictedFollowingAppealAgainstAcquittal
  deriving DecidableEq, Repr

/-- Input for Protocol 7 Article 2 (Right of appeal in criminal matters). -/
structure P7Art2Input where
  protocolBinding                 : ProtocolBindingStatus
  convictedOfCriminalOffence      : TriBool
  reviewByHigherTribunalAvailable : TriBool
  invokedException                : P7Art2Exception := .none
  exceptionConditionsMet          : TriBool := .no
  deriving DecidableEq, Repr

/-- Evaluate Protocol 7 Article 2 with its three exhaustive § 2 exceptions.
    A valid § 2 exception short-circuits to `.sat` even if `reviewByHigherTribunalAvailable`
    is `.unknown`. -/
def evalP7Art2 (inp : P7Art2Input) : Verdict :=
  evalWithProtocolBinding "P7-Art2" inp.protocolBinding <|
    match inp.convictedOfCriminalOffence with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "P7-Art2:criminal_conviction_fact"
    | .yes =>
      let vReview := Verdict.requireFact inp.reviewByHigherTribunalAvailable
        "P7-Art2:denial_of_criminal_appeal"
        "P7-Art2:higher_tribunal_review_fact"
      let vException :=
        match inp.invokedException with
        | .none => Verdict.mkViol "P7-Art2:denial_of_criminal_appeal_without_p7_2_2_exception"
        | .minorOffencePrescribedByLaw
        | .triedFirstInstanceByHighestTribunal
        | .convictedFollowingAppealAgainstAcquittal =>
          Verdict.requireFact inp.exceptionConditionsMet
            "P7-Art2_2:invoked_exception_conditions_not_met"
            "P7-Art2_2:exception_conditions_fact"
      vReview.or vException

/-- Input for Protocol 7 Article 3 (Compensation for wrongful conviction). -/
structure P7Art3Input where
  protocolBinding                                 : ProtocolBindingStatus
  finalConvictionReversedOrPardonedOnNewFact      : TriBool
  /-- Exact treaty threshold (`convention_eng.txt` P7 Art. 3): the new or newly discovered
      fact shows *conclusively* that there has been a miscarriage of justice. -/
  conclusivelyShowsMiscarriageOfJustice           : TriBool
  sufferedPunishment                              : TriBool
  /-- Unless it is proved that non-disclosure of the unknown fact in time is wholly or
      partly attributable to the person concerned. -/
  nonDisclosureWhollyOrPartlyAttributableToPerson : TriBool
  compensationGranted                             : TriBool
  deriving DecidableEq, Repr

/-- Evaluate Protocol 7 Article 3. When adequate compensation has already been granted
    (`compensationGranted = .yes`), returns `.sat` directly even if non-disclosure
    attribution is `.unknown`. -/
def evalP7Art3 (inp : P7Art3Input) : Verdict :=
  evalWithProtocolBinding "P7-Art3" inp.protocolBinding <|
    let trigger :=
      inp.finalConvictionReversedOrPardonedOnNewFact.and
        (inp.conclusivelyShowsMiscarriageOfJustice.and inp.sufferedPunishment)
    match trigger with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "P7-Art3:reversal_conclusive_miscarriage_and_punishment_facts"
    | .yes =>
      let vComp := Verdict.requireFact inp.compensationGranted
        "P7-Art3:wrongful_conviction_without_compensation"
        "P7-Art3:compensation_fact"
      let vAttr :=
        match inp.nonDisclosureWhollyOrPartlyAttributableToPerson with
        | .yes => Verdict.mkSat
        | .no => Verdict.mkViol "P7-Art3:non_disclosure_not_attributable_to_person"
        | .unknown => Verdict.mkMissing "P7-Art3:non_disclosure_attribution_fact"
      vComp.or vAttr

/-- Input for Protocol 7 Article 4 (*Ne bis in idem* — NON-DEROGABLE under § 3!
    *Sergey Zolotukhin v. Russia* [GC], *A and B v. Norway* [GC]). -/
structure P7Art4Input where
  protocolBinding                                 : ProtocolBindingStatus
  /-- Both proceedings under the jurisdiction of the same State. -/
  sameStateJurisdiction                           : TriBool
  /-- First proceeding is "criminal" under the autonomous *Engel* criteria. -/
  firstProceedingCriminalEngel                    : TriBool
  /-- Second proceeding is "criminal" under the autonomous *Engel* criteria. -/
  secondProceedingCriminalEngel                   : TriBool
  /-- First acquittal or conviction became *final* (res judicata). -/
  firstDecisionFinal                              : TriBool
  /-- *Idem* (*Sergey Zolotukhin* [GC]): identical or substantially the same facts. -/
  sameOrSubstantiallySameFacts                    : TriBool
  /-- *Bis*: duplicate trial or punishment initiated/continued. -/
  duplicateTrialOrPunishment                      : TriBool
  /-- Explicitly ignored: differing domestic legal labels do NOT defeat *Zolotukhin* *idem*! -/
  differentDomesticLegalClassification            : Bool := false
  /-- P7 Art. 4 § 2 reopening prong 1: in accordance with domestic law and penal procedure. -/
  reopeningInAccordanceWithLaw                    : TriBool := .no
  /-- P7 Art. 4 § 2 reopening prong 2: new/newly discovered facts or fundamental defect affecting outcome. -/
  newFactsOrFundamentalDefectAffectingOutcome     : TriBool := .no
  /-- *A and B v. Norway* [GC]: dual proceedings sufficiently closely connected in substance and time. -/
  dualProceedingsCloseConnectionSubstanceAndTime  : TriBool := .no
  /-- Explicitly ignored: P7 Art. 4 § 3 strictly bars any Art. 15 derogation! -/
  art15EmergencyDerogationInvoked                 : Bool := false
  deriving DecidableEq, Repr

/-- Evaluate Protocol 7 Article 4 (*ne bis in idem*). Non-derogable under P7 Art. 4 § 3.
    Defeated ONLY by P7 Art. 4 § 2 reopening or (under *A and B v. Norway* [GC])
    sufficiently close connection in substance and time between dual proceedings.
    When both defeats are `.unknown`, `Verdict.or` preserves BOTH `.missingFact` and
    `.openTexture` uncertainty items simultaneously. -/
def evalP7Art4 (r : Articles13_14_ProtocolsReading) (inp : P7Art4Input) : Verdict :=
  evalWithProtocolBinding "P7-Art4" inp.protocolBinding <|
    let prereqs :=
      inp.sameStateJurisdiction.and
        (inp.firstProceedingCriminalEngel.and
          (inp.secondProceedingCriminalEngel.and
            (inp.firstDecisionFinal.and
              (inp.sameOrSubstantiallySameFacts.and inp.duplicateTrialOrPunishment))))
    match prereqs with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "P7-Art4:ne_bis_in_idem_prerequisites_fact"
    | .yes =>
      let reopeningDefeat :=
        inp.reopeningInAccordanceWithLaw.and inp.newFactsOrFundamentalDefectAffectingOutcome
      let vReopening : Verdict :=
        match reopeningDefeat with
        | .yes => Verdict.mkSat
        | .no => Verdict.mkViol "P7-Art4:ne_bis_in_idem_duplicate_prosecution_or_punishment"
        | .unknown => Verdict.mkMissing "P7-Art4:reopening_section_2_facts"
      match r.p7Art4DualProceedingsAxis with
      | .strictZolotukhinBar => vReopening
      | .aAndBCloseConnectionRecognised =>
        let vDual : Verdict :=
          match inp.dualProceedingsCloseConnectionSubstanceAndTime with
          | .yes => Verdict.mkSat
          | .no => Verdict.mkViol "P7-Art4:no_A_and_B_close_connection"
          | .unknown => Verdict.mkOpenTexture (.custom "P7-Art4:A_and_B_close_connection_substance_and_time")
        vReopening.or vDual

/-- Input for Protocol 7 Article 5 (Equality between spouses). -/
structure P7Art5Input where
  protocolBinding                   : ProtocolBindingStatus
  privateLawSpousalOrParentalMatter : TriBool
  unequalRightsOrResponsibilities   : TriBool
  necessaryInInterestsOfChildren    : TriBool
  deriving DecidableEq, Repr

/-- Evaluate Protocol 7 Article 5 (spousal equality, subject to interests of the children). -/
def evalP7Art5 (inp : P7Art5Input) : Verdict :=
  evalWithProtocolBinding "P7-Art5" inp.protocolBinding <|
    match inp.privateLawSpousalOrParentalMatter.and inp.unequalRightsOrResponsibilities with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "P7-Art5:spousal_inequality_scope_fact"
    | .yes =>
      Verdict.requireEvaluative inp.necessaryInInterestsOfChildren
        "P7-Art5:unjustified_inequality_between_spouses"
        .proportionalityStrictoSensu

/-! ### 8. Universal Structural Theorems & Landmark Grand Chamber Cases -/

-- 8.1 Coordinate Space, Uniform Protocol Bindingness & Full Corpus Alignment Theorems

theorem allReadings_count_is_16 : allReadings.length = 16 := by
  decide

theorem allReadings_nodup : allReadings.eraseDups.length = 16 := by
  decide

theorem allReadings_complete (r : Articles13_14_ProtocolsReading) : r ∈ allReadings := by
  rcases r with ⟨a1, a2, a3, a4⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> decide

theorem protocol_binding_not_ratified_is_sat (code : String) (v : Verdict) :
    (evalWithProtocolBinding code .notRatifiedOrNotYetInForce v).status = .sat ∧
    protocolBindingApplicability code .notRatifiedOrNotYetInForce =
      .inapplicablePrereq s!"{code}:protocol_not_ratified_or_not_yet_in_force" := by
  simp [evalWithProtocolBinding, protocolBindingApplicability, Verdict.mkSat]

theorem protocol_binding_unknown_is_missingFact (code : String) (v : Verdict) :
    (evalWithProtocolBinding code .bindingUnknown v).status = .undet ∧
    (evalWithProtocolBinding code .bindingUnknown v).hasMissingFact = true := by
  simp [evalWithProtocolBinding, Verdict.mkMissing, Verdict.mkUndet, Verdict.hasMissingFact]

/-- Full verification of ALL 16 Module M9 provisions (Art. 12, 13, 14, P1-1..3,
    P4-1..4, P7-1..5, P12-1) in `Echr.Core.Corpus`. -/
theorem corpus_m9_provisions_verified :
    (lookupArticle "Art.12").map (·.category) = some .familyEquality ∧
    (lookupArticle "Art.13").map (·.category) = some .proceduralFairness ∧
    (lookupArticle "Art.14").map (·.category) = some .antiDiscrimination ∧
    (lookupArticle "P1-Art.1").map (·.category) = some .qualifiedRight ∧
    (lookupArticle "P1-Art.2").map (·.category) = some .qualifiedRight ∧
    (lookupArticle "P1-Art.3").map (·.category) = some .qualifiedRight ∧
    (lookupArticle "P4-Art.1").map (·.category) = some .absoluteRight ∧
    (lookupArticle "P4-Art.2").map (·.category) = some .qualifiedRight ∧
    (lookupArticle "P4-Art.3").map (·.category) = some .absoluteRight ∧
    (lookupArticle "P4-Art.4").map (·.category) = some .absoluteRight ∧
    (lookupArticle "P7-Art.1").map (·.category) = some .proceduralFairness ∧
    (lookupArticle "P7-Art.2").map (·.category) = some .proceduralFairness ∧
    (lookupArticle "P7-Art.3").map (·.category) = some .proceduralFairness ∧
    (lookupArticle "P7-Art.4").map (·.category) = some .absoluteRight ∧
    (lookupArticle "P7-Art.4").map (·.derogation) = some .nonDerogableAbsolute ∧
    (lookupArticle "P7-Art.5").map (·.category) = some .familyEquality ∧
    (lookupArticle "P12-Art.1").map (·.category) = some .antiDiscrimination := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- 8.2 Article 12 Theorems

theorem art12_impairing_very_essence_violates (inp : Art12Input)
    (hs : inp.marriageableAgeAndScope = .yes)
    (hr : inp.restrictionImposed = .yes)
    (he : inp.impairsVeryEssence = .yes) :
    (evalArt12 inp).status = .viol := by
  simp only [evalArt12, hs, hr, he]
  cases inp.prescribedByNationalLaw <;>
  cases inp.arbitraryOrDisproportionate <;>
  rfl

theorem art12_unknown_very_essence_is_openTexture (inp : Art12Input)
    (hs : inp.marriageableAgeAndScope = .yes)
    (hr : inp.restrictionImposed = .yes)
    (hl : inp.prescribedByNationalLaw = .yes)
    (he : inp.impairsVeryEssence = .unknown)
    (hp : inp.arbitraryOrDisproportionate = .no) :
    (evalArt12 inp).status = .undet ∧
    (evalArt12 inp).hasOpenTexture = true ∧
    (evalArt12 inp).hasMissingFact = false := by
  simp [evalArt12, hs, hr, hl, he, hp,
    Verdict.requireFact, Verdict.allOf, Verdict.and, Verdict.mkSat,
    Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.hasOpenTexture,
    Verdict.hasMissingFact, StatusTag.and]

theorem art12_proportionate_national_regulation_sat :
    (evalArt12 {
      marriageableAgeAndScope := .yes
      restrictionImposed := .yes
      prescribedByNationalLaw := .yes
      impairsVeryEssence := .no
      arbitraryOrDisproportionate := .no
    }).status = .sat := by
  decide

-- 8.3 Article 13 Theorems & Landmark Cases

theorem art13_no_arguable_claim_is_sat (inp : Art13Input)
    (h : inp.arguableConventionClaim = .no)
    (hs : inp.substantiveViolationEstablished = .no) :
    art13Applicability inp = .inapplicablePrereq "Art13:no_arguable_convention_claim" ∧
    (evalArt13 inp).status = .sat := by
  simp [art13Applicability, evalArt13, h, hs, Verdict.mkSat]

theorem art13_inconsistent_substantive_violation_without_arguable_claim_is_undet (inp : Art13Input)
    (ha : inp.arguableConventionClaim = .no)
    (hs : inp.substantiveViolationEstablished = .yes) :
    (evalArt13 inp).status = .undet ∧
    (evalArt13 inp).hasMissingFact = true := by
  simp [evalArt13, ha, hs, Verdict.mkMissing, Verdict.mkUndet, Verdict.hasMissingFact]

theorem art13_unknown_arguable_claim_is_missingFact (inp : Art13Input)
    (h : inp.arguableConventionClaim = .unknown) :
    (evalArt13 inp).status = .undet ∧
    (evalArt13 inp).hasMissingFact = true := by
  simp [evalArt13, h, Verdict.mkMissing, Verdict.mkUndet, Verdict.hasMissingFact]

theorem art13_ineffective_in_practice_violates_without_substantive_violation (inp : Art13Input)
    (ha : inp.arguableConventionClaim = .yes)
    (hp : inp.remedyEffectiveInPractice = .no) :
    (evalArt13 inp).status = .viol := by
  simp only [evalArt13, ha, hp]
  cases inp.remedyEffectiveInLaw <;>
  cases inp.capableOfProvidingRedress <;>
  cases inp.blockedByOfficialCapacityImmunity <;>
  cases inp.riskProfile <;>
  cases inp.automaticSuspensiveEffect <;>
  cases inp.remedyRenderedIllusoryByRushedRemoval <;>
  rfl

theorem art13_official_capacity_immunity_violates (inp : Art13Input)
    (ha : inp.arguableConventionClaim = .yes)
    (ho : inp.blockedByOfficialCapacityImmunity = .yes) :
    (evalArt13 inp).status = .viol := by
  simp only [evalArt13, ha, ho]
  cases inp.remedyEffectiveInLaw <;>
  cases inp.remedyEffectiveInPractice <;>
  cases inp.capableOfProvidingRedress <;>
  cases inp.riskProfile <;>
  cases inp.automaticSuspensiveEffect <;>
  cases inp.remedyRenderedIllusoryByRushedRemoval <;>
  rfl

theorem art13_art2_or_3_refoulement_without_automatic_suspensive_effect_violates (inp : Art13Input)
    (ha : inp.arguableConventionClaim = .yes)
    (hr : inp.riskProfile = .art2Or3IrreversibleRefoulement)
    (hs : inp.automaticSuspensiveEffect = .no) :
    (evalArt13 inp).status = .viol := by
  simp only [evalArt13, ha, hr, hs]
  cases inp.remedyEffectiveInLaw <;>
  cases inp.remedyEffectiveInPractice <;>
  cases inp.capableOfProvidingRedress <;>
  cases inp.blockedByOfficialCapacityImmunity <;>
  rfl

/-- *Kudla v. Poland* [GC] (2000): arguable Art. 6 § 1 excessive-length claim with no
    effective domestic remedy violates Art. 13. -/
theorem art13_kudla_v_poland_gc :
    (evalArt13 {
      arguableConventionClaim := .yes
      substantiveViolationEstablished := .yes
      remedyEffectiveInLaw := .no
      remedyEffectiveInPractice := .no
      capableOfProvidingRedress := .no
      blockedByOfficialCapacityImmunity := .no
      riskProfile := .standardNonRemoval
      automaticSuspensiveEffect := .unknown
    }).status = .viol := by
  decide

/-- *Boyle and Rice v. the United Kingdom* / *Kudla* autonomy: Art. 13 is violated
    when an arguable claim lacks an effective remedy EVEN IF no substantive violation
    is ultimately established. -/
theorem art13_boyle_and_rice_independent_of_substantive_breach :
    (evalArt13 {
      arguableConventionClaim := .yes
      substantiveViolationEstablished := .no
      remedyEffectiveInLaw := .yes
      remedyEffectiveInPractice := .no
      capableOfProvidingRedress := .no
      blockedByOfficialCapacityImmunity := .no
      riskProfile := .standardNonRemoval
      automaticSuspensiveEffect := .unknown
    }).status = .viol := by
  decide

/-- *M.S.S. v. Belgium and Greece* [GC] (2011): removal carrying an arguable Art. 2/3
    refoulement risk strictly requires automatic suspensive effect; its absence violates
    Art. 13 even if a remedy otherwise exists in law and practice. -/
theorem art13_mss_v_belgium_and_greece_gc :
    (evalArt13 {
      arguableConventionClaim := .yes
      substantiveViolationEstablished := .no
      remedyEffectiveInLaw := .yes
      remedyEffectiveInPractice := .yes
      capableOfProvidingRedress := .yes
      blockedByOfficialCapacityImmunity := .no
      riskProfile := .art2Or3IrreversibleRefoulement
      automaticSuspensiveEffect := .no
    }).status = .viol := by
  decide

/-- *De Souza Ribeiro v. France* [GC] (2012) §§ 82–83, 94–96 & *Khlaifia* [GC] § 281:
    for Art. 8 removal (or standalone P4 Art. 4 without Art. 2/3 risk), lack of automatic
    suspensive effect does NOT per se violate Art. 13 when the remedy remains accessible
    and unhurried (`.sat`), whereas hasty 50-minute removal rendering the remedy illusory
    violates Art. 13 (`.viol`). -/
theorem art13_de_souza_ribeiro_v_france_gc :
    let accessibleArt8Removal : Art13Input := {
      arguableConventionClaim := .yes
      substantiveViolationEstablished := .no
      remedyEffectiveInLaw := .yes
      remedyEffectiveInPractice := .yes
      capableOfProvidingRedress := .yes
      blockedByOfficialCapacityImmunity := .no
      riskProfile := .art8RemovalOrP4Art4WithoutArt2Or3Risk
      automaticSuspensiveEffect := .no
      remedyRenderedIllusoryByRushedRemoval := .no
    }
    let rushedDeSouzaRibeiroRemoval : Art13Input := {
      arguableConventionClaim := .yes
      substantiveViolationEstablished := .no
      remedyEffectiveInLaw := .yes
      remedyEffectiveInPractice := .yes
      capableOfProvidingRedress := .yes
      blockedByOfficialCapacityImmunity := .no
      riskProfile := .art8RemovalOrP4Art4WithoutArt2Or3Risk
      automaticSuspensiveEffect := .no
      remedyRenderedIllusoryByRushedRemoval := .yes
    }
    (evalArt13 accessibleArt8Removal).status = .sat ∧
    (evalArt13 rushedDeSouzaRibeiroRemoval).status = .viol := by
  decide

-- 8.4 Article 14 & Protocol 12 Art. 1 Theorems & Landmark Cases

theorem art14_outside_ambit_never_violates (r : Articles13_14_ProtocolsReading) (inp : Art14Input)
    (h : inp.withinConventionAmbit = .no)
    (hs : inp.substantiveViolationEstablished = .no) :
    art14Applicability inp = .inapplicablePrereq "Art14:outside_convention_ambit" ∧
    (evalArt14 r inp).status = .sat := by
  simp [art14Applicability, evalArt14, h, hs, Verdict.mkSat]

theorem art14_inconsistent_substantive_violation_outside_ambit_is_undet
    (r : Articles13_14_ProtocolsReading) (inp : Art14Input)
    (h : inp.withinConventionAmbit = .no)
    (hs : inp.substantiveViolationEstablished = .yes) :
    (evalArt14 r inp).status = .undet ∧
    (evalArt14 r inp).hasMissingFact = true := by
  simp [evalArt14, h, hs, Verdict.mkMissing, Verdict.mkUndet, Verdict.hasMissingFact]

theorem art14_no_objective_justification_violates (r : Articles13_14_ProtocolsReading) (inp : Art14Input)
    (ha : inp.withinConventionAmbit = .yes)
    (hf : inp.facts.form = .directAnalogous)
    (ht : inp.facts.analogousSituationsTreatedDifferently = .yes)
    (hp : inp.facts.reasonableRelationshipOfProportionality = .no) :
    (evalArt14 r inp).status = .viol := by
  rcases r with ⟨a1, _, _, _⟩
  rcases inp with ⟨ambit, substV, ⟨g, form, dir, ind, thl, eth, aim, prop, vwr⟩⟩
  cases ha; cases hf; cases ht; cases hp
  cases a1 <;> cases eth <;> cases aim <;> cases g <;> cases vwr <;> rfl

theorem art14_indirect_disproportionate_impact_violates (r : Articles13_14_ProtocolsReading)
    (inp : Art14Input)
    (ha : inp.withinConventionAmbit = .yes)
    (hf : inp.facts.form = .indirectDisproportionateImpact)
    (ht : inp.facts.neutralRuleDisproportionateGroupImpact = .yes)
    (hp : inp.facts.reasonableRelationshipOfProportionality = .no) :
    (evalArt14 r inp).status = .viol := by
  rcases r with ⟨a1, _, _, _⟩
  rcases inp with ⟨ambit, substV, ⟨g, form, dir, ind, thl, eth, aim, prop, vwr⟩⟩
  cases ha; cases hf; cases ht; cases hp
  cases a1 <;> cases eth <;> cases aim <;> cases g <;> cases vwr <;> rfl

theorem art14_thlimmenos_failure_to_differentiate_violates (r : Articles13_14_ProtocolsReading)
    (inp : Art14Input)
    (ha : inp.withinConventionAmbit = .yes)
    (hf : inp.facts.form = .thlimmenosSignificantlyDifferent)
    (ht : inp.facts.significantlyDifferentTreatedIdentically = .yes)
    (haim : inp.facts.legitimateAim = .no) :
    (evalArt14 r inp).status = .viol := by
  rcases r with ⟨a1, _, _, _⟩
  rcases inp with ⟨ambit, substV, ⟨g, form, dir, ind, thl, eth, aim, prop, vwr⟩⟩
  cases ha; cases hf; cases ht; cases haim
  cases a1 <;> cases eth <;> cases prop <;> cases g <;> cases vwr <;> rfl

/-- *Sejdić and Finci* [GC] § 44: differential treatment based exclusively or to a decisive
    extent on ethnic origin or race is incapable of objective justification in a contemporary
    democratic society — unconditional `.viol` in the canonical reading even if legitimate aim,
    proportionality, and very weighty reasons are asserted. -/
theorem art14_sejdic_finci_s44_exclusive_ethnic_racial_basis_violates_canonical
    (r : Articles13_14_ProtocolsReading) (inp : Art14Input)
    (hr : r.art14SuspectScrutiny = .veryWeightyReasonsRequired)
    (ha : inp.withinConventionAmbit = .yes)
    (hf : inp.facts.form = .directAnalogous)
    (ht : inp.facts.analogousSituationsTreatedDifferently = .yes)
    (he : inp.facts.exclusiveOrDecisiveEthnicRacialBasis = .yes) :
    (evalArt14 r inp).status = .viol := by
  simp only [evalArt14, evalDiscriminationJustification, hr, ha, hf, ht, he]
  cases inp.facts.legitimateAim <;>
  cases inp.facts.reasonableRelationshipOfProportionality <;>
  cases inp.facts.ground.isSuspect <;>
  cases inp.facts.veryWeightyReasons <;>
  rfl

theorem art14_suspect_ground_without_very_weighty_reasons_violates_strict
    (r : Articles13_14_ProtocolsReading) (inp : Art14Input)
    (hr : r.art14SuspectScrutiny = .veryWeightyReasonsRequired)
    (ha : inp.withinConventionAmbit = .yes)
    (hf : inp.facts.form = .directAnalogous)
    (ht : inp.facts.analogousSituationsTreatedDifferently = .yes)
    (hs : inp.facts.ground.isSuspect = true)
    (hv : inp.facts.veryWeightyReasons = .no) :
    (evalArt14 r inp).status = .viol := by
  rcases r with ⟨a1, _, _, _⟩
  rcases inp with ⟨ambit, substV, ⟨g, form, dir, ind, thl, eth, aim, prop, vwr⟩⟩
  cases hr; cases ha; cases hf; cases ht; cases hv
  cases g <;> try (cases hs)
  all_goals (cases eth <;> cases aim <;> cases prop <;> rfl)

theorem art14_suspect_ground_reading_divergence :
    let inp : Art14Input := {
      withinConventionAmbit := .yes
      facts := {
        ground := .sexualOrientation
        form := .directAnalogous
        analogousSituationsTreatedDifferently := .yes
        exclusiveOrDecisiveEthnicRacialBasis := .no
        legitimateAim := .yes
        reasonableRelationshipOfProportionality := .yes
        veryWeightyReasons := .no
      }
    }
    (evalArt14 canonicalReading inp).status = .viol ∧
    (evalArt14 { canonicalReading with art14SuspectScrutiny := .deferentialMarginAllowed } inp).status = .sat := by
  decide

theorem art14_unknown_proportionality_is_openTexture (r : Articles13_14_ProtocolsReading)
    (inp : Art14Input)
    (ha : inp.withinConventionAmbit = .yes)
    (hf : inp.facts.form = .directAnalogous)
    (ht : inp.facts.analogousSituationsTreatedDifferently = .yes)
    (he : inp.facts.exclusiveOrDecisiveEthnicRacialBasis = .no)
    (haim : inp.facts.legitimateAim = .yes)
    (hp : inp.facts.reasonableRelationshipOfProportionality = .unknown)
    (hns : inp.facts.ground.isSuspect = false) :
    (evalArt14 r inp).status = .undet ∧
    (evalArt14 r inp).hasOpenTexture = true := by
  cases hsc : r.art14SuspectScrutiny <;>
  simp [evalArt14, evalDiscriminationJustification, hsc, ha, hf, ht, he, haim, hp, hns,
    Verdict.requireFact, Verdict.requireEvaluative, Verdict.allOf, Verdict.and,
    Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.hasOpenTexture,
    StatusTag.and]

theorem p12_art1_unratified_state_inapplicable (r : Articles13_14_ProtocolsReading)
    (inp : Protocol12Art1Input)
    (hu : inp.protocolBinding = .notRatifiedOrNotYetInForce) :
    protocol12Art1Applicability inp = .inapplicablePrereq "P12-Art1:protocol_not_ratified_or_not_yet_in_force" ∧
    (evalProtocol12Art1 r inp).status = .sat := by
  simp [protocol12Art1Applicability, evalProtocol12Art1, evalWithProtocolBinding, hu, Verdict.mkSat]

theorem p12_art1_applies_outside_convention_ambit (r : Articles13_14_ProtocolsReading)
    (inp : Protocol12Art1Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hdom : inp.rightSetForthByDomesticLawOrPublicAuthority = .yes)
    (hf : inp.facts.form = .directAnalogous)
    (ht : inp.facts.analogousSituationsTreatedDifferently = .yes)
    (hp : inp.facts.reasonableRelationshipOfProportionality = .no) :
    (evalProtocol12Art1 r inp).status = .viol := by
  rcases r with ⟨a1, _, _, _⟩
  rcases inp with ⟨bind, dom, ambit, ⟨g, form, dir, ind, thl, eth, aim, prop, vwr⟩⟩
  cases hb; cases hdom; cases hf; cases ht; cases hp
  cases a1 <;> cases eth <;> cases aim <;> cases g <;> cases vwr <;> rfl

/-- *Sejdić and Finci v. Bosnia and Herzegovina* [GC] (2009) §§ 44, 50–51:
    1. House of Peoples (legislature, within P1 Art. 3 ambit): violates Art. 14 taken in
       conjunction with P1 Art. 3 across all 16 readings (per § 51, the Grand Chamber
       found it unnecessary to examine the same House of Peoples complaint separately
       under Protocol 12 Art. 1).
    2. Presidency (executive body, not a "legislature" under P1 Art. 3): Art. 14 is
       inapplicable (outside Convention ambit), whereas Protocol 12 Art. 1 is violated
       across all 16 readings.
    3. Per § 44, in the canonical reading, even if legitimate aim, proportionality, and
       very weighty reasons were asserted, exclusive/decisive ethnic origin still yields
       unconditional `.viol`. -/
theorem sejdic_and_finci_v_bosnia_gc_art14_vs_p12 (r : Articles13_14_ProtocolsReading) :
    let ethnicExclusion : DiscriminationFacts := {
      ground := .race
      form := .directAnalogous
      analogousSituationsTreatedDifferently := .yes
      exclusiveOrDecisiveEthnicRacialBasis := .yes
      legitimateAim := .yes
      reasonableRelationshipOfProportionality := .no
      veryWeightyReasons := .no
    }
    let presidencyArt14 : Art14Input := {
      withinConventionAmbit := .no
      substantiveViolationEstablished := .no
      facts := ethnicExclusion
    }
    let presidencyP12 : Protocol12Art1Input := {
      protocolBinding := .boundAtRelevantDate
      rightSetForthByDomesticLawOrPublicAuthority := .yes
      withinConventionAmbit := .no
      facts := ethnicExclusion
    }
    let houseOfPeoplesArt14 : Art14Input := {
      withinConventionAmbit := .yes
      substantiveViolationEstablished := .no
      facts := ethnicExclusion
    }
    let assertedJustificationP12 : Protocol12Art1Input := {
      protocolBinding := .boundAtRelevantDate
      rightSetForthByDomesticLawOrPublicAuthority := .yes
      withinConventionAmbit := .no
      facts := {
        ethnicExclusion with
        legitimateAim := .yes
        reasonableRelationshipOfProportionality := .yes
        veryWeightyReasons := .yes
      }
    }
    art14Applicability presidencyArt14 = .inapplicablePrereq "Art14:outside_convention_ambit" ∧
    (evalArt14 r presidencyArt14).status = .sat ∧
    (evalProtocol12Art1 r presidencyP12).status = .viol ∧
    (evalArt14 r houseOfPeoplesArt14).status = .viol ∧
    (evalProtocol12Art1 canonicalReading assertedJustificationP12).status = .viol := by
  rcases r with ⟨a1, a2, a3, a4⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> decide

/-- *Thlimmenos v. Greece* [GC] (2000): refusing to distinguish a religiously motivated
    conscientious-objection felony conviction from dishonest felonies in chartered-accountant
    licensing violates Art. 14 taken in conjunction with Art. 9 across all 16 readings. -/
theorem thlimmenos_v_greece_gc (r : Articles13_14_ProtocolsReading) :
    (evalArt14 r {
      withinConventionAmbit := .yes
      substantiveViolationEstablished := .no
      facts := {
        ground := .religion
        form := .thlimmenosSignificantlyDifferent
        significantlyDifferentTreatedIdentically := .yes
        exclusiveOrDecisiveEthnicRacialBasis := .no
        legitimateAim := .no
        reasonableRelationshipOfProportionality := .no
        veryWeightyReasons := .no
      }
    }).status = .viol := by
  rcases r with ⟨a1, a2, a3, a4⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> decide

-- 8.5 Protocol 1 Arts. 1–3 Theorems & Landmark Cases

theorem p1_art1_no_possession_is_sat (r : Articles13_14_ProtocolsReading) (inp : P1Art1Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (h : inp.possessionExists = .no) :
    (evalP1Art1 r inp).status = .sat := by
  simp [evalP1Art1, evalWithProtocolBinding, hb, h, Verdict.mkSat]

theorem p1_art1_deprivation_without_law_violates (r : Articles13_14_ProtocolsReading)
    (inp : P1Art1Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hp : inp.possessionExists = .yes)
    (hi : inp.interference = .yes)
    (hr : inp.rule = .secondRuleDeprivation)
    (hl : inp.providedForByLaw = .no) :
    (evalP1Art1 r inp).status = .viol := by
  simp only [evalP1Art1, evalWithProtocolBinding, hb, hp, hi, hr, hl]
  cases inp.lawAccessibleAndForeseeable <;>
  cases inp.inPublicOrGeneralInterest <;>
  cases inp.ownerIsForeignNational <;>
  cases inp.consistentWithGeneralPrinciplesIntlLaw <;>
  cases r.p1Art1CompensationAxis <;>
  cases inp.compensationReasonablyRelated <;>
  cases inp.exceptionalCircumstancesNoCompensation <;>
  cases inp.fairBalanceAchieved <;>
  rfl

theorem p1_art1_deprivation_without_public_interest_violates (r : Articles13_14_ProtocolsReading)
    (inp : P1Art1Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hp : inp.possessionExists = .yes)
    (hi : inp.interference = .yes)
    (hr : inp.rule = .secondRuleDeprivation)
    (hpi : inp.inPublicOrGeneralInterest = .no) :
    (evalP1Art1 r inp).status = .viol := by
  simp only [evalP1Art1, evalWithProtocolBinding, hb, hp, hi, hr, hpi]
  cases inp.providedForByLaw <;>
  cases inp.lawAccessibleAndForeseeable <;>
  cases inp.ownerIsForeignNational <;>
  cases inp.consistentWithGeneralPrinciplesIntlLaw <;>
  cases r.p1Art1CompensationAxis <;>
  cases inp.compensationReasonablyRelated <;>
  cases inp.exceptionalCircumstancesNoCompensation <;>
  cases inp.fairBalanceAchieved <;>
  rfl

/-- *James and Others v. the United Kingdom* (1986) §§ 58–66: "the general principles of
    international law" in P1 Art. 1 Rule 2 apply specifically to foreign nationals (aliens),
    not to a State's taking of its own nationals' property. -/
theorem p1_art1_james_intl_law_applies_to_aliens_not_nationals
    (r : Articles13_14_ProtocolsReading) :
    let nationalOwner : P1Art1Input := {
      protocolBinding := .boundAtRelevantDate
      possessionExists := .yes
      interference := .yes
      rule := .secondRuleDeprivation
      providedForByLaw := .yes
      lawAccessibleAndForeseeable := .yes
      inPublicOrGeneralInterest := .yes
      ownerIsForeignNational := .no
      consistentWithGeneralPrinciplesIntlLaw := .no
      compensationReasonablyRelated := .yes
      exceptionalCircumstancesNoCompensation := .no
      fairBalanceAchieved := .yes
    }
    let foreignOwner : P1Art1Input := {
      nationalOwner with ownerIsForeignNational := .yes
    }
    (evalP1Art1 r nationalOwner).status = .sat ∧
    (evalP1Art1 r foreignOwner).status = .viol := by
  rcases r with ⟨a1, a2, a3, a4⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> decide

theorem p1_art1_control_of_use_without_general_interest_or_fiscal_basis_violates
    (r : Articles13_14_ProtocolsReading)
    (inp : P1Art1Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hp : inp.possessionExists = .yes)
    (hi : inp.interference = .yes)
    (hr : inp.rule = .thirdRuleControlOfUse)
    (hgi : inp.inPublicOrGeneralInterest = .no)
    (hfisc : inp.securingTaxesContributionsOrPenalties = .no) :
    (evalP1Art1 r inp).status = .viol := by
  simp only [evalP1Art1, evalWithProtocolBinding, hb, hp, hi, hr, hgi, hfisc]
  cases inp.providedForByLaw <;>
  cases inp.lawAccessibleAndForeseeable <;>
  cases inp.fairBalanceAchieved <;>
  rfl

theorem p1_art1_rule3_tax_enforcement_distinct_from_rule1 (r : Articles13_14_ProtocolsReading) :
    let base : P1Art1Input := {
      protocolBinding := .boundAtRelevantDate
      possessionExists := .yes
      interference := .yes
      rule := .thirdRuleControlOfUse
      providedForByLaw := .yes
      lawAccessibleAndForeseeable := .yes
      inPublicOrGeneralInterest := .no
      securingTaxesContributionsOrPenalties := .yes
      fairBalanceAchieved := .yes
    }
    (evalP1Art1 r base).status = .sat ∧
    (evalP1Art1 r { base with rule := .firstRulePeacefulEnjoyment }).status = .viol := by
  rcases r with ⟨a1, a2, a3, a4⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> decide

theorem p1_art1_unknown_fair_balance_is_openTexture (r : Articles13_14_ProtocolsReading)
    (inp : P1Art1Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hp : inp.possessionExists = .yes)
    (hi : inp.interference = .yes)
    (hr : inp.rule = .thirdRuleControlOfUse)
    (hl1 : inp.providedForByLaw = .yes)
    (hl2 : inp.lawAccessibleAndForeseeable = .yes)
    (hgi : inp.inPublicOrGeneralInterest = .yes)
    (hfb : inp.fairBalanceAchieved = .unknown) :
    (evalP1Art1 r inp).status = .undet ∧
    (evalP1Art1 r inp).hasOpenTexture = true := by
  cases hfisc : inp.securingTaxesContributionsOrPenalties <;>
  simp [evalP1Art1, evalWithProtocolBinding, hb, hp, hi, hr, hl1, hl2, hgi, hfb, hfisc,
    Verdict.requireFact, Verdict.requireEvaluative, Verdict.allOf, Verdict.and, Verdict.or,
    Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkMissing, Verdict.mkUndet, Verdict.mkViol,
    Verdict.hasOpenTexture, StatusTag.and]

/-- Even under the alternative compensation reading, uncompensated non-exceptional
    expropriation is NEVER `.sat` across any of the 16 readings. -/
theorem p1_art1_uncompensated_non_exceptional_deprivation_never_sat
    (r : Articles13_14_ProtocolsReading) (inp : P1Art1Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hp : inp.possessionExists = .yes)
    (hi : inp.interference = .yes)
    (hr : inp.rule = .secondRuleDeprivation)
    (hc : inp.compensationReasonablyRelated = .no)
    (he : inp.exceptionalCircumstancesNoCompensation = .no) :
    (evalP1Art1 r inp).status ≠ .sat := by
  simp only [evalP1Art1, evalWithProtocolBinding, hb, hp, hi, hr, hc, he]
  cases inp.providedForByLaw <;>
  cases inp.lawAccessibleAndForeseeable <;>
  cases inp.inPublicOrGeneralInterest <;>
  cases inp.ownerIsForeignNational <;>
  cases inp.consistentWithGeneralPrinciplesIntlLaw <;>
  cases r.p1Art1CompensationAxis <;>
  cases inp.fairBalanceAchieved <;>
  decide

theorem p1_art1_uncompensated_deprivation_reading_divergence :
    let inp : P1Art1Input := {
      protocolBinding := .boundAtRelevantDate
      possessionExists := .yes
      interference := .yes
      rule := .secondRuleDeprivation
      providedForByLaw := .yes
      lawAccessibleAndForeseeable := .yes
      inPublicOrGeneralInterest := .yes
      ownerIsForeignNational := .no
      consistentWithGeneralPrinciplesIntlLaw := .yes
      compensationReasonablyRelated := .no
      exceptionalCircumstancesNoCompensation := .no
      fairBalanceAchieved := .unknown
    }
    (evalP1Art1 canonicalReading inp).status = .viol ∧
    (evalP1Art1 { canonicalReading with p1Art1CompensationAxis := .exceptionalCircumstancesPermitted } inp).status = .undet := by
  decide

/-- *Sporrong and Lonnroth v. Sweden* (1982): protracted expropriation permits and
    construction prohibitions (Rule 1 peaceful enjoyment) placing an individual and
    excessive burden violate P1 Art. 1 across all 16 readings. -/
theorem sporrong_and_lonnroth_v_sweden (r : Articles13_14_ProtocolsReading) :
    (evalP1Art1 r {
      protocolBinding := .boundAtRelevantDate
      possessionExists := .yes
      interference := .yes
      rule := .firstRulePeacefulEnjoyment
      providedForByLaw := .yes
      lawAccessibleAndForeseeable := .yes
      inPublicOrGeneralInterest := .yes
      fairBalanceAchieved := .no
    }).status = .viol := by
  rcases r with ⟨a1, a2, a3, a4⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> decide

/-- *Jahn and Others v. Germany* [GC] (2005): exceptional historical circumstances of
    German reunification defeat the ordinary compensation requirement under P1 Art. 1 Rule 2. -/
theorem jahn_and_others_v_germany_gc (r : Articles13_14_ProtocolsReading) :
    (evalP1Art1 r {
      protocolBinding := .boundAtRelevantDate
      possessionExists := .yes
      interference := .yes
      rule := .secondRuleDeprivation
      providedForByLaw := .yes
      lawAccessibleAndForeseeable := .yes
      inPublicOrGeneralInterest := .yes
      ownerIsForeignNational := .no
      consistentWithGeneralPrinciplesIntlLaw := .yes
      compensationReasonablyRelated := .no
      exceptionalCircumstancesNoCompensation := .yes
      fairBalanceAchieved := .yes
    }).status = .sat := by
  rcases r with ⟨a1, a2, a3, a4⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> decide

/-- *Leyla Sahin v. Turkey* [GC] (2005) vs *Catan and Others v. Moldova and Russia* [GC] (2012):
    foreseeable, legitimate, proportionate university regulation satisfies P1 Art. 2, whereas
    forced closure of Latin-script schools impairing the very essence of education violates P1 Art. 2. -/
theorem p1_art2_leyla_sahin_and_catan_gc :
    let leylaSahin : P1Art2Input := {
      protocolBinding := .boundAtRelevantDate
      restrictionOrDenialOfAccess := .yes
      impairsVeryEssenceOfEducation := .no
      foreseeableLegalBasis := .yes
      legitimateAim := .yes
      proportionateToAim := .yes
    }
    let catan : P1Art2Input := {
      protocolBinding := .boundAtRelevantDate
      restrictionOrDenialOfAccess := .yes
      impairsVeryEssenceOfEducation := .yes
      foreseeableLegalBasis := .no
      legitimateAim := .no
      proportionateToAim := .no
    }
    (evalP1Art2 leylaSahin).status = .sat ∧
    (evalP1Art2 catan).status = .viol := by
  decide

theorem p1_art2_unknown_very_essence_is_openTexture (inp : P1Art2Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hr : inp.restrictionOrDenialOfAccess = .yes)
    (he : inp.impairsVeryEssenceOfEducation = .unknown)
    (hl : inp.foreseeableLegalBasis = .yes)
    (ha : inp.legitimateAim = .yes)
    (hp : inp.proportionateToAim = .yes)
    (hpar : inp.parentalConvictionsEngaged = false) :
    (evalP1Art2 inp).status = .undet ∧
    (evalP1Art2 inp).hasOpenTexture = true ∧
    (evalP1Art2 inp).hasMissingFact = false := by
  simp [evalP1Art2, evalWithProtocolBinding, hb, hr, he, hl, ha, hp, hpar,
    Verdict.requireFact, Verdict.requireEvaluative, Verdict.allOf, Verdict.and,
    Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.hasOpenTexture,
    Verdict.hasMissingFact, StatusTag.and]

theorem p1_art3_blanket_prisoner_disenfranchisement_always_violates (inp : P1Art3Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hl : inp.concernsLegislature = .yes)
    (hr : inp.restrictionOnVotingOrCandidacy = .yes)
    (hbl : inp.blanketAutomaticDisenfranchisement = .yes) :
    (evalP1Art3 inp).status = .viol := by
  simp only [evalP1Art3, evalWithProtocolBinding, hb, hl, hr, hbl]
  cases inp.electionsHeldAtReasonableIntervals <;>
  cases inp.electionsBySecretBallot <;>
  cases inp.conditionsEnsureFreeExpressionOfPeople <;>
  cases inp.impairsVeryEssenceOrFreeExpression <;>
  cases inp.lawfulAndNonArbitrary <;>
  cases inp.legitimateAim <;>
  cases inp.proportionate <;>
  rfl

theorem p1_art3_inconsistent_blanket_ban_without_restriction_is_undet (inp : P1Art3Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hl : inp.concernsLegislature = .yes)
    (hi : inp.electionsHeldAtReasonableIntervals = .yes)
    (hs : inp.electionsBySecretBallot = .yes)
    (hf : inp.conditionsEnsureFreeExpressionOfPeople = .yes)
    (hr : inp.restrictionOnVotingOrCandidacy = .no)
    (hbl : inp.blanketAutomaticDisenfranchisement = .yes) :
    (evalP1Art3 inp).status = .undet ∧
    (evalP1Art3 inp).hasMissingFact = true := by
  simp [evalP1Art3, evalWithProtocolBinding, hb, hl, hi, hs, hf, hr, hbl,
    Verdict.requireFact, Verdict.requireEvaluative, Verdict.allOf, Verdict.and,
    Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet, Verdict.hasMissingFact, StatusTag.and]

theorem p1_art3_unknown_very_essence_is_openTexture (inp : P1Art3Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hl : inp.concernsLegislature = .yes)
    (hi : inp.electionsHeldAtReasonableIntervals = .yes)
    (hs : inp.electionsBySecretBallot = .yes)
    (hf : inp.conditionsEnsureFreeExpressionOfPeople = .yes)
    (hr : inp.restrictionOnVotingOrCandidacy = .yes)
    (hbl : inp.blanketAutomaticDisenfranchisement = .no)
    (he : inp.impairsVeryEssenceOrFreeExpression = .unknown)
    (hlaw : inp.lawfulAndNonArbitrary = .yes)
    (haim : inp.legitimateAim = .yes)
    (hp : inp.proportionate = .yes) :
    (evalP1Art3 inp).status = .undet ∧
    (evalP1Art3 inp).hasOpenTexture = true ∧
    (evalP1Art3 inp).hasMissingFact = false := by
  simp [evalP1Art3, evalWithProtocolBinding, hb, hl, hi, hs, hf, hr, hbl, he, hlaw, haim, hp,
    Verdict.requireFact, Verdict.requireEvaluative, Verdict.allOf, Verdict.and,
    Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.hasOpenTexture,
    Verdict.hasMissingFact, StatusTag.and]

theorem p1_art3_missing_secret_ballot_or_periodic_elections_violates :
    let noSecretBallot : P1Art3Input := {
      protocolBinding := .boundAtRelevantDate
      concernsLegislature := .yes
      electionsHeldAtReasonableIntervals := .yes
      electionsBySecretBallot := .no
      conditionsEnsureFreeExpressionOfPeople := .yes
      restrictionOnVotingOrCandidacy := .no
    }
    let noReasonableIntervals : P1Art3Input := {
      protocolBinding := .boundAtRelevantDate
      concernsLegislature := .yes
      electionsHeldAtReasonableIntervals := .no
      electionsBySecretBallot := .yes
      conditionsEnsureFreeExpressionOfPeople := .yes
      restrictionOnVotingOrCandidacy := .no
    }
    (evalP1Art3 noSecretBallot).status = .viol ∧
    (evalP1Art3 noReasonableIntervals).status = .viol := by
  decide

/-- *Hirst v. the United Kingdom (no. 2)* [GC] (2005): automatic, blanket disenfranchisement
    of all convicted prisoners irrespective of offence or sentence violates P1 Art. 3. -/
theorem hirst_no2_v_united_kingdom_gc :
    (evalP1Art3 {
      protocolBinding := .boundAtRelevantDate
      concernsLegislature := .yes
      electionsHeldAtReasonableIntervals := .yes
      electionsBySecretBallot := .yes
      conditionsEnsureFreeExpressionOfPeople := .yes
      restrictionOnVotingOrCandidacy := .yes
      blanketAutomaticDisenfranchisement := .yes
      impairsVeryEssenceOrFreeExpression := .no
      lawfulAndNonArbitrary := .yes
      legitimateAim := .yes
      proportionate := .no
    }).status = .viol := by
  decide

-- 8.6 Protocol 4 Arts. 1–4 Theorems & Landmark Cases

theorem p4_art1_imprisonment_solely_for_contractual_debt_violates (inp : P4Art1Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hd : inp.deprivedOfLiberty = .yes)
    (hc : inp.solelyInabilityToFulfilContract = .yes) :
    (evalP4Art1 inp).status = .viol := by
  simp [evalP4Art1, evalWithProtocolBinding, hb, hd, hc, Verdict.mkViol]

theorem p4_art2_aim_outside_closed_list_always_violates (inp : P4Art2Input) (lbl : String)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hl : inp.lawfullyWithinTerritory = .yes)
    (hi : inp.interference = .yes)
    (ha : inp.invokedAim = .unlistedAim lbl) :
    (evalP4Art2 inp).status = .viol := by
  cases hright : inp.right
  · simp only [evalP4Art2, evalWithProtocolBinding, hb, hright, hl, ha]
    exact threeStage_aim_outside_closed_list_always_violates inp.toThreeStageSec3 hi
      (by simp [P4Art2Input.toThreeStageSec3, ha, P4Art2Aim.isValidSec3Aim])
  · simp only [evalP4Art2, evalWithProtocolBinding, hb, hright]
    exact threeStage_aim_outside_closed_list_always_violates inp.toThreeStageSec3 hi
      (by simp [P4Art2Input.toThreeStageSec3, ha, P4Art2Aim.isValidSec3Aim])

theorem p4_art2_sec4_public_interest_cannot_justify_leaving_country (inp : P4Art2Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hright : inp.right = .leaveAnyCountryP4Art2_2)
    (hi : inp.interference = .yes)
    (ha : inp.invokedAim = .publicInterestInParticularArea) :
    (evalP4Art2 inp).status = .viol := by
  simp only [evalP4Art2, evalWithProtocolBinding, hb, hright]
  exact threeStage_aim_outside_closed_list_always_violates inp.toThreeStageSec3 hi
    (by simp [P4Art2Input.toThreeStageSec3, ha, P4Art2Aim.isValidSec3Aim])

/-- *Garib v. the Netherlands* [GC] (2017): a Protocol 4 Art. 2 § 4 restriction on choice
    of residence in a particular area that is lawful, genuinely in the public interest,
    proportionate (fair balance in a democratic society), and free of Art. 18 ulterior
    purpose is `.sat` EVEN IF § 3 `pressingSocialNeed := .no`. -/
theorem p4_art2_sec4_garib_public_interest_sat_without_pressing_social_need :
    (evalP4Art2 {
      protocolBinding := .boundAtRelevantDate
      right := .movementAndResidenceP4Art2_1
      lawfullyWithinTerritory := .yes
      interference := .yes
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .publicInterestInParticularArea
      restrictedToParticularArea := true
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .no
      proportionateMeasure := .yes
      ulteriorPurposeArt18 := .no
    }).status = .sat := by
  decide

theorem p4_art2_sec4_unknown_fair_balance_is_openTexture :
    let inp : P4Art2Input := {
      protocolBinding := .boundAtRelevantDate
      right := .movementAndResidenceP4Art2_1
      lawfullyWithinTerritory := .yes
      interference := .yes
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .publicInterestInParticularArea
      restrictedToParticularArea := true
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .no
      proportionateMeasure := .unknown
      ulteriorPurposeArt18 := .no
    }
    (evalP4Art2 inp).status = .undet ∧
    (evalP4Art2 inp).hasOpenTexture = true := by
  decide

theorem p4_art3_expulsion_of_national_absolute_violation (inp : P4Art3Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hn : inp.isNationalOfRespondentState = .yes)
    (he : inp.expelledIndividualOrCollective = .yes) :
    (evalP4Art3 inp).status = .viol := by
  simp only [evalP4Art3, evalWithProtocolBinding, hb, hn, he]
  cases inp.deprivedOfRightToEnter <;> rfl

theorem p4_art3_refusal_of_entry_of_national_absolute_violation (inp : P4Art3Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hn : inp.isNationalOfRespondentState = .yes)
    (he : inp.deprivedOfRightToEnter = .yes) :
    (evalP4Art3 inp).status = .viol := by
  simp only [evalP4Art3, evalWithProtocolBinding, hb, hn, he]
  cases inp.expelledIndividualOrCollective <;> rfl

theorem p4_art4_individual_expulsion_without_group_nexus_outside_scope
    (r : Articles13_14_ProtocolsReading) (inp : P4Art4Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hg : inp.collectiveMeasureOrGroupNexus = .no) :
    (evalP4Art4 r inp).status = .sat := by
  simp only [evalP4Art4, evalWithProtocolBinding, hb, hg]
  cases inp.isAlien <;>
  cases inp.stateJurisdictionExercised <;>
  cases inp.expulsionOrPushbackOccurred <;>
  rfl

theorem p4_art4_collective_expulsion_cannot_be_justified_by_public_order
    (r : Articles13_14_ProtocolsReading) (inp : P4Art4Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (ha : inp.isAlien = .yes)
    (hj : inp.stateJurisdictionExercised = .yes)
    (he : inp.expulsionOrPushbackOccurred = .yes)
    (hg : inp.collectiveMeasureOrGroupNexus = .yes)
    (hi : inp.genuineIndividualisedExamination = .no)
    (hc : inp.lackOfIndividualDecisionDueToOwnCulpableConduct = .no) :
    (evalP4Art4 r inp).status = .viol := by
  rcases r with ⟨_, _, a3, _⟩
  rcases inp with ⟨bind, al, jur, exp, grp, exam, acc, nocog, culp, _, _⟩
  cases hb; cases ha; cases hj; cases he; cases hg; cases hi; cases hc
  cases a3 <;> cases acc <;> cases nocog <;> rfl

/-- Under *N.D. and N.T. v. Spain* [GC] §§ 201, 211, where cogent reasons attributable
    to the Respondent State prevented use of legal entry procedures, the own-culpable-conduct
    exception is defeated and collective expulsion violates P4 Art. 4 across all 16 readings. -/
theorem p4_art4_state_attributable_obstacles_defeat_nd_nt_exception
    (r : Articles13_14_ProtocolsReading) (inp : P4Art4Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (ha : inp.isAlien = .yes)
    (hj : inp.stateJurisdictionExercised = .yes)
    (he : inp.expulsionOrPushbackOccurred = .yes)
    (hg : inp.collectiveMeasureOrGroupNexus = .yes)
    (hi : inp.genuineIndividualisedExamination = .no)
    (ho : inp.noCogentReasonsAttributableToStatePreventingLegalEntry = .no) :
    (evalP4Art4 r inp).status = .viol := by
  rcases r with ⟨_, _, a3, _⟩
  rcases inp with ⟨bind, al, jur, exp, grp, exam, acc, nocog, culp, _, _⟩
  cases hb; cases ha; cases hj; cases he; cases hg; cases hi; cases ho
  cases a3 <;> cases acc <;> cases culp <;> rfl

/-- *Hirsi Jamaa and Others v. Italy* [GC] (2012): pushback of migrants intercepted on
    the high seas without any individualised examination violates P4 Art. 4 across all 16 readings. -/
theorem hirsi_jamaa_v_italy_gc (r : Articles13_14_ProtocolsReading) :
    (evalP4Art4 r {
      protocolBinding := .boundAtRelevantDate
      isAlien := .yes
      stateJurisdictionExercised := .yes
      expulsionOrPushbackOccurred := .yes
      collectiveMeasureOrGroupNexus := .yes
      genuineIndividualisedExamination := .no
      genuineEffectiveAccessToLawfulEntry := .no
      noCogentReasonsAttributableToStatePreventingLegalEntry := .no
      lackOfIndividualDecisionDueToOwnCulpableConduct := .no
      invokedPublicOrderOrMigrationPressure := true
      claimedProportionality := .yes
    }).status = .viol := by
  rcases r with ⟨a1, a2, a3, a4⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> decide

/-- *N.D. and N.T. v. Spain* [GC] (2020): where the State provided genuine and effective
    access to lawful entry procedures, no cogent State-attributable reasons prevented their
    use, and lack of an individual decision resulted solely from own culpable conduct,
    `ndNtExceptionRecognised` yields `.sat` whereas `strictIndividualExaminationAlways`
    yields `.viol`. -/
theorem nd_and_nt_v_spain_gc_reading_divergence :
    let inp : P4Art4Input := {
      protocolBinding := .boundAtRelevantDate
      isAlien := .yes
      stateJurisdictionExercised := .yes
      expulsionOrPushbackOccurred := .yes
      collectiveMeasureOrGroupNexus := .yes
      genuineIndividualisedExamination := .no
      genuineEffectiveAccessToLawfulEntry := .yes
      noCogentReasonsAttributableToStatePreventingLegalEntry := .yes
      lackOfIndividualDecisionDueToOwnCulpableConduct := .yes
    }
    (evalP4Art4 canonicalReading inp).status = .sat ∧
    (evalP4Art4 { canonicalReading with p4Art4OwnConductAxis := .strictIndividualExaminationAlways } inp).status = .viol := by
  decide

-- 8.7 Protocol 7 Arts. 1–5 Theorems & Landmark Cases

theorem p7_art1_expulsion_without_law_violates (inp : P7Art1Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hr : inp.lawfullyResidentAlien = .yes)
    (he : inp.expulsionMeasure = .yes)
    (hl : inp.decisionInAccordanceWithLaw = .no) :
    (evalP7Art1 inp).status = .viol := by
  simp only [evalP7Art1, evalWithProtocolBinding, hb, hr, he, hl, TriBool.and]
  cases inp.expelledBeforeSafeguards <;>
  cases inp.necessaryInInterestsOfPublicOrder <;>
  cases inp.groundedOnReasonsOfNationalSecurity <;>
  cases inp.allowedToSubmitReasons <;>
  cases inp.allowedCaseReview <;>
  cases inp.allowedRepresentation <;>
  rfl

/-- Protocol 7 Art. 1 § 2 (*Guide Art. 1 P7* §§ 87–89): prior expulsion on public-order
    necessity or national-security grounds ONLY defers the timing of the § 1(a)–(c)
    safeguards and NEVER extinguishes them — denying any safeguard post-expulsion
    violates P7 Art. 1. -/
theorem p7_art1_prior_expulsion_post_expulsion_denial_of_safeguards_violates (inp : P7Art1Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hr : inp.lawfullyResidentAlien = .yes)
    (he : inp.expulsionMeasure = .yes)
    (hp : inp.expelledBeforeSafeguards = true)
    (hdenied : inp.allowedToSubmitReasons = .no ∨ inp.allowedCaseReview = .no ∨ inp.allowedRepresentation = .no) :
    (evalP7Art1 inp).status = .viol := by
  rcases hdenied with h1 | h2 | h3
  · simp only [evalP7Art1, evalWithProtocolBinding, hb, hr, he, hp, h1, TriBool.and]
    cases inp.decisionInAccordanceWithLaw <;>
    cases inp.necessaryInInterestsOfPublicOrder <;>
    cases inp.groundedOnReasonsOfNationalSecurity <;>
    cases inp.allowedCaseReview <;>
    cases inp.allowedRepresentation <;>
    rfl
  · simp only [evalP7Art1, evalWithProtocolBinding, hb, hr, he, hp, h2, TriBool.and]
    cases inp.decisionInAccordanceWithLaw <;>
    cases inp.necessaryInInterestsOfPublicOrder <;>
    cases inp.groundedOnReasonsOfNationalSecurity <;>
    cases inp.allowedToSubmitReasons <;>
    cases inp.allowedRepresentation <;>
    rfl
  · simp only [evalP7Art1, evalWithProtocolBinding, hb, hr, he, hp, h3, TriBool.and]
    cases inp.decisionInAccordanceWithLaw <;>
    cases inp.necessaryInInterestsOfPublicOrder <;>
    cases inp.groundedOnReasonsOfNationalSecurity <;>
    cases inp.allowedToSubmitReasons <;>
    cases inp.allowedCaseReview <;>
    rfl

theorem p7_art1_prior_expulsion_national_security_with_post_expulsion_safeguards_sat :
    (evalP7Art1 {
      protocolBinding := .boundAtRelevantDate
      lawfullyResidentAlien := .yes
      expulsionMeasure := .yes
      decisionInAccordanceWithLaw := .yes
      allowedToSubmitReasons := .yes
      allowedCaseReview := .yes
      allowedRepresentation := .yes
      expelledBeforeSafeguards := true
      necessaryInInterestsOfPublicOrder := .no
      groundedOnReasonsOfNationalSecurity := .yes
    }).status = .sat := by
  decide

theorem p7_art2_denial_of_appeal_without_exception_violates (inp : P7Art2Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hc : inp.convictedOfCriminalOffence = .yes)
    (hr : inp.reviewByHigherTribunalAvailable = .no)
    (he : inp.invokedException = .none) :
    (evalP7Art2 inp).status = .viol := by
  simp [evalP7Art2, evalWithProtocolBinding, hb, hc, hr, he,
    Verdict.requireFact, Verdict.or, Verdict.mkViol]

theorem p7_art2_three_exhaustive_exceptions_defeat_violation (ex : P7Art2Exception)
    (hne : ex ≠ .none) :
    (evalP7Art2 {
      protocolBinding := .boundAtRelevantDate
      convictedOfCriminalOffence := .yes
      reviewByHigherTribunalAvailable := .no
      invokedException := ex
      exceptionConditionsMet := .yes
    }).status = .sat := by
  cases ex
  · exact absurd rfl hne
  · decide
  · decide
  · decide

theorem p7_art2_valid_exception_short_circuits_unknown_review (inp : P7Art2Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hc : inp.convictedOfCriminalOffence = .yes)
    (hr : inp.reviewByHigherTribunalAvailable = .unknown)
    (hne : inp.invokedException ≠ .none)
    (hmet : inp.exceptionConditionsMet = .yes) :
    (evalP7Art2 inp).status = .sat := by
  cases hex : inp.invokedException
  · exact absurd hex hne
  · simp [evalP7Art2, evalWithProtocolBinding, hb, hc, hr, hex, hmet,
      Verdict.requireFact, Verdict.or, Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet]
  · simp [evalP7Art2, evalWithProtocolBinding, hb, hc, hr, hex, hmet,
      Verdict.requireFact, Verdict.or, Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet]
  · simp [evalP7Art2, evalWithProtocolBinding, hb, hc, hr, hex, hmet,
      Verdict.requireFact, Verdict.or, Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet]

theorem p7_art3_wrongful_conviction_uncompensated_violates (inp : P7Art3Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hr : inp.finalConvictionReversedOrPardonedOnNewFact = .yes)
    (hm : inp.conclusivelyShowsMiscarriageOfJustice = .yes)
    (hp : inp.sufferedPunishment = .yes)
    (hn : inp.nonDisclosureWhollyOrPartlyAttributableToPerson = .no)
    (hc : inp.compensationGranted = .no) :
    (evalP7Art3 inp).status = .viol := by
  simp [evalP7Art3, evalWithProtocolBinding, hb, hr, hm, hp, hn, hc,
    TriBool.and, Verdict.requireFact, Verdict.or, Verdict.mkViol]

theorem p7_art3_compensation_granted_short_circuits_unknown_attribution (inp : P7Art3Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hr : inp.finalConvictionReversedOrPardonedOnNewFact = .yes)
    (hm : inp.conclusivelyShowsMiscarriageOfJustice = .yes)
    (hp : inp.sufferedPunishment = .yes)
    (hn : inp.nonDisclosureWhollyOrPartlyAttributableToPerson = .unknown)
    (hc : inp.compensationGranted = .yes) :
    (evalP7Art3 inp).status = .sat := by
  simp [evalP7Art3, evalWithProtocolBinding, hb, hr, hm, hp, hn, hc,
    TriBool.and, Verdict.requireFact, Verdict.or, Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet]

theorem p7_art3_inconclusive_miscarriage_does_not_violate (inp : P7Art3Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hm : inp.conclusivelyShowsMiscarriageOfJustice = .no) :
    (evalP7Art3 inp).status = .sat := by
  simp only [evalP7Art3, evalWithProtocolBinding, hb, hm]
  cases inp.finalConvictionReversedOrPardonedOnNewFact <;>
  cases inp.sufferedPunishment <;>
  rfl

theorem p7_art4_duplicate_final_prosecution_no_reopening_no_close_connection_violates
    (r : Articles13_14_ProtocolsReading) (inp : P7Art4Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hs : inp.sameStateJurisdiction = .yes)
    (hc1 : inp.firstProceedingCriminalEngel = .yes)
    (hc2 : inp.secondProceedingCriminalEngel = .yes)
    (hf : inp.firstDecisionFinal = .yes)
    (hi : inp.sameOrSubstantiallySameFacts = .yes)
    (hbis : inp.duplicateTrialOrPunishment = .yes)
    (hre : inp.reopeningInAccordanceWithLaw = .no)
    (hcc : inp.dualProceedingsCloseConnectionSubstanceAndTime = .no) :
    (evalP7Art4 r inp).status = .viol := by
  rcases r with ⟨_, _, _, a4⟩
  rcases inp with ⟨bind, s, c1, c2, fin, idem, bis, _, re1, re2, cc, _⟩
  cases hb; cases hs; cases hc1; cases hc2; cases hf; cases hi; cases hbis; cases hre; cases hcc
  cases a4 <;> cases re2 <;> rfl

/-- Lawful Protocol 7 Art. 4 § 2 reopening (in accordance with domestic law and penal
    procedure on new facts or a fundamental defect affecting outcome) defeats the P7 Art. 4
    violation across all 16 interpretive readings. -/
theorem p7_art4_lawful_section2_reopening_defeats_violation_all_readings
    (r : Articles13_14_ProtocolsReading) (inp : P7Art4Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hs : inp.sameStateJurisdiction = .yes)
    (hc1 : inp.firstProceedingCriminalEngel = .yes)
    (hc2 : inp.secondProceedingCriminalEngel = .yes)
    (hf : inp.firstDecisionFinal = .yes)
    (hi : inp.sameOrSubstantiallySameFacts = .yes)
    (hbis : inp.duplicateTrialOrPunishment = .yes)
    (hre1 : inp.reopeningInAccordanceWithLaw = .yes)
    (hre2 : inp.newFactsOrFundamentalDefectAffectingOutcome = .yes) :
    (evalP7Art4 r inp).status = .sat := by
  simp only [evalP7Art4, evalWithProtocolBinding, hb, hs, hc1, hc2, hf, hi, hbis, hre1, hre2, TriBool.and]
  cases r.p7Art4DualProceedingsAxis <;>
  cases inp.dualProceedingsCloseConnectionSubstanceAndTime <;>
  rfl

/-- When both P7 Art. 4 § 2 reopening and *A and B v. Norway* close connection are
    `.unknown`, `evalP7Art4` preserves BOTH `.missingFact` AND `.openTexture` uncertainties. -/
theorem p7_art4_simultaneous_reopening_and_close_connection_unknown_preserves_both
    (r : Articles13_14_ProtocolsReading) (inp : P7Art4Input)
    (hr : r.p7Art4DualProceedingsAxis = .aAndBCloseConnectionRecognised)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hs : inp.sameStateJurisdiction = .yes)
    (hc1 : inp.firstProceedingCriminalEngel = .yes)
    (hc2 : inp.secondProceedingCriminalEngel = .yes)
    (hf : inp.firstDecisionFinal = .yes)
    (hi : inp.sameOrSubstantiallySameFacts = .yes)
    (hbis : inp.duplicateTrialOrPunishment = .yes)
    (hre1 : inp.reopeningInAccordanceWithLaw = .unknown)
    (hre2 : inp.newFactsOrFundamentalDefectAffectingOutcome = .yes)
    (hcc : inp.dualProceedingsCloseConnectionSubstanceAndTime = .unknown) :
    (evalP7Art4 r inp).status = .undet ∧
    (evalP7Art4 r inp).hasMissingFact = true ∧
    (evalP7Art4 r inp).hasOpenTexture = true := by
  simp [evalP7Art4, evalWithProtocolBinding, hr, hb, hs, hc1, hc2, hf, hi, hbis, hre1, hre2, hcc,
    TriBool.and, Verdict.or, Verdict.mkMissing, Verdict.mkOpenTexture, Verdict.mkUndet,
    Verdict.hasMissingFact, Verdict.hasOpenTexture]

/-- P7 Art. 4 § 3 non-derogability: invoking an Art. 15 emergency derogation never alters
    the evaluation of Protocol 7 Article 4. -/
theorem p7_art4_non_derogable_under_art15 (r : Articles13_14_ProtocolsReading) (inp : P7Art4Input) :
    evalP7Art4 r { inp with art15EmergencyDerogationInvoked := true } =
    evalP7Art4 r { inp with art15EmergencyDerogationInvoked := false } := by
  rfl

/-- *Sergey Zolotukhin v. Russia* [GC] (2009): final *Engel*-criminal administrative
    conviction for "minor disorderly conduct" bars a subsequent criminal prosecution for
    substantially the same facts regardless of differing domestic legal classifications,
    across all 16 interpretive readings. -/
theorem sergey_zolotukhin_v_russia_gc (r : Articles13_14_ProtocolsReading) :
    (evalP7Art4 r {
      protocolBinding := .boundAtRelevantDate
      sameStateJurisdiction := .yes
      firstProceedingCriminalEngel := .yes
      secondProceedingCriminalEngel := .yes
      firstDecisionFinal := .yes
      sameOrSubstantiallySameFacts := .yes
      duplicateTrialOrPunishment := .yes
      differentDomesticLegalClassification := true
      reopeningInAccordanceWithLaw := .no
      newFactsOrFundamentalDefectAffectingOutcome := .no
      dualProceedingsCloseConnectionSubstanceAndTime := .no
      art15EmergencyDerogationInvoked := true
    }).status = .viol := by
  rcases r with ⟨a1, a2, a3, a4⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> decide

/-- *A and B v. Norway* [GC] (2016): integrated administrative tax surcharge and criminal
    tax-fraud proceedings sufficiently closely connected in substance and time yield `.sat`
    under `aAndBCloseConnectionRecognised` and `.viol` under `strictZolotukhinBar`. -/
theorem a_and_b_v_norway_gc_reading_divergence :
    let inp : P7Art4Input := {
      protocolBinding := .boundAtRelevantDate
      sameStateJurisdiction := .yes
      firstProceedingCriminalEngel := .yes
      secondProceedingCriminalEngel := .yes
      firstDecisionFinal := .yes
      sameOrSubstantiallySameFacts := .yes
      duplicateTrialOrPunishment := .yes
      reopeningInAccordanceWithLaw := .no
      newFactsOrFundamentalDefectAffectingOutcome := .no
      dualProceedingsCloseConnectionSubstanceAndTime := .yes
    }
    (evalP7Art4 canonicalReading inp).status = .sat ∧
    (evalP7Art4 { canonicalReading with p7Art4DualProceedingsAxis := .strictZolotukhinBar } inp).status = .viol := by
  decide

theorem p7_art5_spousal_inequality_without_child_interest_violates (inp : P7Art5Input)
    (hb : inp.protocolBinding = .boundAtRelevantDate)
    (hm : inp.privateLawSpousalOrParentalMatter = .yes)
    (hu : inp.unequalRightsOrResponsibilities = .yes)
    (hc : inp.necessaryInInterestsOfChildren = .no) :
    (evalP7Art5 inp).status = .viol := by
  simp [evalP7Art5, evalWithProtocolBinding, hb, hm, hu, hc,
    TriBool.and, Verdict.requireEvaluative, Verdict.mkViol]

/-! ### Date-Derived Protocol Bindingness & Objective-Only Non-Circular Evaluators -/

/-- Strip evaluative fair-balance and compensation-adequacy fields from `P1Art1Input`. -/
def stripEvaluativeP1Art1 (inp : P1Art1Input) : P1Art1Input :=
  { inp with
    compensationReasonablyRelated := .unknown
    fairBalanceAchieved := .unknown }

/-- Strip evaluative proportionality field from `P1Art3Input`. -/
def stripEvaluativeP1Art3 (inp : P1Art3Input) : P1Art3Input :=
  { inp with proportionate := .unknown }

/-- Strip evaluative proportionality and pressing-social-need fields from `P4Art2Input`. -/
def stripEvaluativeP4Art2 (inp : P4Art2Input) : P4Art2Input :=
  { inp with
    pressingSocialNeed := .unknown
    proportionateMeasure := .unknown }

/-- Strip evaluative justification fields from `Protocol12Art1Input`. -/
def stripEvaluativeProtocol12Art1 (inp : Protocol12Art1Input) : Protocol12Art1Input :=
  { inp with
    facts := { inp.facts with
      legitimateAim := .unknown
      reasonableRelationshipOfProportionality := .unknown
      veryWeightyReasons := .unknown } }

def evalP1Art1ObjectiveOnly (r : Articles13_14_ProtocolsReading) (inp : P1Art1Input) : Verdict :=
  evalP1Art1 r (stripEvaluativeP1Art1 inp)

def evalP1Art3ObjectiveOnly (inp : P1Art3Input) : Verdict :=
  evalP1Art3 (stripEvaluativeP1Art3 inp)

def evalP4Art2ObjectiveOnly (inp : P4Art2Input) : Verdict :=
  evalP4Art2 (stripEvaluativeP4Art2 inp)

def evalProtocol12Art1ObjectiveOnly (r : Articles13_14_ProtocolsReading)
    (inp : Protocol12Art1Input) : Verdict :=
  evalProtocol12Art1 r (stripEvaluativeProtocol12Art1 inp)

theorem deriveProtocolBinding_invalid_event_unknown
    (eif den : Option SimpleDate) (ev : SimpleDate) (hinv : ev.isValid = false) :
    deriveProtocolBinding eif den ev = .bindingUnknown := by
  simp [deriveProtocolBinding, hinv]

theorem deriveProtocolBinding_invalid_denunciation_always_unknown
    (eif : Option SimpleDate) (den ev : SimpleDate) (hd : den.isValid = false) :
    deriveProtocolBinding eif (some den) ev = .bindingUnknown := by
  simp [deriveProtocolBinding, hd]

theorem deriveProtocolBinding_not_ratified
    (ev : SimpleDate) (hv : ev.isValid = true) :
    deriveProtocolBinding none none ev = .notRatifiedOrNotYetInForce := by
  simp [deriveProtocolBinding, hv]

theorem deriveProtocolBinding_before_entry_into_force
    (eif ev : SimpleDate)
    (hv : ev.isValid = true) (he : eif.isValid = true) (hlt : ev.lt eif = true) :
    deriveProtocolBinding (some eif) none ev = .notRatifiedOrNotYetInForce := by
  simp [deriveProtocolBinding, hv, he, hlt]

theorem deriveProtocolBinding_active_without_denunciation
    (eif ev : SimpleDate)
    (hv : ev.isValid = true) (he : eif.isValid = true) (hge : ev.lt eif = false) :
    deriveProtocolBinding (some eif) none ev = .boundAtRelevantDate := by
  simp [deriveProtocolBinding, hv, he, hge]

theorem deriveProtocolBinding_after_denunciation
    (eif den ev : SimpleDate)
    (hv : ev.isValid = true) (he : eif.isValid = true) (hd : den.isValid = true)
    (hge : ev.lt eif = false) (hden : den.le ev = true) :
    deriveProtocolBinding (some eif) (some den) ev = .notRatifiedOrNotYetInForce := by
  simp [deriveProtocolBinding, hv, he, hd, hge, hden]

/-- **Universal Non-Circularity Theorem (P1 Art. 1)**: `evalP1Art1ObjectiveOnly` is
    completely invariant to caller-supplied `fairBalanceAchieved` or
    `compensationReasonablyRelated`. -/
theorem evalP1Art1ObjectiveOnly_ignores_supplied_fairBalance
    (r : Articles13_14_ProtocolsReading) (inp : P1Art1Input) (c1 c2 f1 f2 : TriBool) :
    evalP1Art1ObjectiveOnly r { inp with compensationReasonablyRelated := c1, fairBalanceAchieved := f1 } =
    evalP1Art1ObjectiveOnly r { inp with compensationReasonablyRelated := c2, fairBalanceAchieved := f2 } := by
  rfl

/-- **Objective Structural Proof (*Hirst v. UK (No. 2)* [GC])**: Even when `proportionate`
    is locked to `.unknown`, blanket automatic prisoner disenfranchisement STILL yields
    `.viol` under `evalP1Art3ObjectiveOnly`. -/
theorem evalP1Art3ObjectiveOnly_hirst_blanket_ban_still_violates :
    (evalP1Art3ObjectiveOnly {
      protocolBinding := deriveProtocolBinding (some ⟨1954, 5, 18⟩) none ⟨2001, 4, 1⟩
      concernsLegislature := .yes
      restrictionOnVotingOrCandidacy := .yes
      blanketAutomaticDisenfranchisement := .yes
      lawfulAndNonArbitrary := .yes
      legitimateAim := .yes
      proportionate := .yes
    }).status = .viol := by
  decide

/-- **Objective Structural Proof (*Sejdić and Finci v. Bosnia and Herzegovina* [GC])**:
    Even when `legitimateAim`, `reasonableRelationshipOfProportionality`, and
    `veryWeightyReasons` are ALL locked to `.unknown`, an exclusive ethnic/racial bar on
    electoral eligibility STILL yields `.viol` under canonical reading. -/
theorem evalProtocol12Art1ObjectiveOnly_sejdic_ethnic_bar_still_violates :
    (evalProtocol12Art1ObjectiveOnly canonicalReading {
      protocolBinding := deriveProtocolBinding (some ⟨2005, 4, 1⟩) none ⟨2006, 7, 3⟩
      rightSetForthByDomesticLawOrPublicAuthority := .yes
      withinConventionAmbit := .yes
      facts := {
        ground := .race
        form := .directAnalogous
        analogousSituationsTreatedDifferently := .yes
        exclusiveOrDecisiveEthnicRacialBasis := .yes
        legitimateAim := .yes
        reasonableRelationshipOfProportionality := .yes
        veryWeightyReasons := .yes
      }
    }).status = .viol := by
  decide

end Echr.Reasoning.Articles13_14_ProtocolsDefeasible

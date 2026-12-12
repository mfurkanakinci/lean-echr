/-
  Echr/Reasoning/Articles2to4Defeasible.lean
  Module M5 of `lean-echr`: Formal defeasible reasoning kernel for Articles 2, 3, and 4
  of the European Convention on Human Rights (and Protocols Nos. 6 and 13).

  Verified primary treaty sources (`data/corpus/convention_eng.txt`):
    - Article 2 (Right to life): § 1 protection by law & death penalty saving clause;
      § 2 exhaustive closed list (a) defence of any person from unlawful violence,
      (b) lawful arrest / preventing escape of lawfully detained person,
      (c) action lawfully taken for quelling a riot or insurrection — strictly "no more
      than absolutely necessary"; Art. 15 § 2 narrow lawful-acts-of-war exclusion.
    - Protocol No. 6 (Strasbourg, 28.IV.1983): Art. 1 peacetime abolition; Art. 2 narrow
      exception strictly for *acts committed* in time of war or imminent threat of war,
      requiring specific statutory wartime provision and CoE Secretary General communication;
      Art. 3 no Art. 15 derogation; Art. 4 no Art. 57 reservation.
    - Protocol No. 13 (Vilnius, 3.V.2002): Art. 1 abolition in all circumstances; Art. 2
      no Art. 15 derogation; Art. 3 no Art. 57 reservation.
    - Article 3 (Prohibition of torture): strictly absolute prohibition of torture,
      inhuman or degrading treatment or punishment — zero exceptions, zero proportionality
      balancing, zero national security or emergency defence; absolute non-refoulement
      (prospective and consummated); procedural investigation duty.
    - Article 4 (Prohibition of slavery and forced labour):
      § 1 absolute prohibition of slavery and servitude (immune to Art. 4 § 3 and Art. 15 § 2);
      § 2 prohibition of forced or compulsory labour;
      § 3 exhaustive closed-list exclusions (a)-(d) applicable ONLY to § 2, including work
      in ordinary Art. 5 detention or during conditional release from such detention (§ 3(a));
      distinction between direct state attribution and private-actor exploitation;
      decoupled positive anti-trafficking duties (legislative framework, operational
      protection, effective investigation).

  Landmark Grand Chamber & Chamber authorities formalized:
    - Soering v. the United Kingdom (1989)
    - McCann and Others v. the United Kingdom [GC] (1995)
    - Assenov and Others v. Bulgaria (1998)
    - Osman v. the United Kingdom [GC] (1998)
    - Makaratzis v. Greece [GC] (2004)
    - Öcalan v. Turkey [GC] (2005)
    - Saadi v. Italy [GC] (2008)
    - Al-Saadoon and Mufdhi v. the United Kingdom (2010)
    - Gäfgen v. Germany [GC] (2010)
    - Rantsev v. Cyprus and Russia (2010)
    - Al-Skeini and Others v. the United Kingdom [GC] (2011)
    - Bouyid v. Belgium [GC] (2015)
    - Mustafa Tunç and Fecire Tunç v. Turkey [GC] (2015)
    - S.M. v. Croatia [GC] (2020)
    - V.C.L. and A.N. v. the United Kingdom (2021)

  Design principles:
    - Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero `axiom`,
      zero `unsafe`, zero compiler warnings.
    - Explicit 16-reading interpretive coordinate space (`Articles2to4Reading`, 4 orthogonal axes)
      separating universal treaty invariants from Strasbourg evolutive doctrines.
-/

import Echr.Core.Verdict
import Echr.Core.Defeasible
import Echr.Core.Corpus

namespace Echr.Reasoning.Articles2to4Defeasible

open Echr.Core.Verdict
open Echr.Core.Defeasible
open Echr.Core.Corpus

/-! ### 1. 16-Reading Interpretive Coordinate Space (`Articles2to4Reading`) -/

/-- Axis 1: Interaction between Art. 2 § 1 sentence 2 death penalty saving clause,
    Article 3, and Protocols Nos. 6 & 13 (*Öcalan* [GC] §§ 165–175;
    *Al-Saadoon and Mufdhi* §§ 115–145). -/
inductive DeathPenaltyEvolution where
  | strictProtocolBinding      -- General abolition binds only upon State ratification of P6 / P13
  | livingInstrumentAbolition  -- *Al-Saadoon* consensus: death penalty prohibited under Art. 3 / amended Art. 2
  deriving DecidableEq, Repr

/-- Axis 2: Scope of scrutiny under Art. 2 § 2 absolute necessity (*McCann* [GC]). -/
inductive UseOfForceControlScope where
  | immediateActionOnly        -- Focuses solely on immediate agent actions at moment of force
  | planningAndControlStrict   -- *McCann* [GC]: scrutinises operational planning and control too
  deriving DecidableEq, Repr

/-- Axis 3: Art. 3 dignity threshold for state physical force during custody or police
    encounters (*Bouyid v. Belgium* [GC] §§ 88, 100–101). -/
inductive SeverityAndVulnerability where
  | standardThreshold          -- General minimum-severity assessment without *Bouyid* override
  | strictCustodyAndDignity    -- *Bouyid* [GC]: unnecessary police/custody force violates Art. 3 regardless of severity tier
  deriving DecidableEq, Repr

/-- Axis 4: Art. 4 scope for human trafficking, forced prostitution & positive obligations
    (*Rantsev*; *S.M. v. Croatia* [GC] §§ 296–320). -/
inductive TraffickingAndPositiveDuty where
  | traditionalTextual         -- Classic Art. 4 categories; evolutive trafficking duties stay open texture
  | rantsevSmPositiveDuties    -- *Rantsev* / *S.M.* [GC]: full decoupled positive anti-trafficking duties
  deriving DecidableEq, Repr

/-- Complete 4-axis interpretive coordinate (`2^4 = 16` readings) for Articles 2–4. -/
structure Articles2to4Reading where
  deathPenaltyEvolution      : DeathPenaltyEvolution
  useOfForceControlScope     : UseOfForceControlScope
  severityAndVulnerability   : SeverityAndVulnerability
  traffickingAndPositiveDuty : TraffickingAndPositiveDuty
  deriving DecidableEq, Repr

/-- Canonical Strasbourg Grand Chamber reading (*McCann*, *Al-Saadoon*, *Bouyid*, *S.M. v. Croatia*). -/
def canonicalStrasbourgReading : Articles2to4Reading :=
  { deathPenaltyEvolution      := .livingInstrumentAbolition
    useOfForceControlScope     := .planningAndControlStrict
    severityAndVulnerability   := .strictCustodyAndDignity
    traffickingAndPositiveDuty := .rantsevSmPositiveDuties }

/-- Strict textual / narrow-evolution baseline reading for sensitivity comparison. -/
def strictTextualReading : Articles2to4Reading :=
  { deathPenaltyEvolution      := .strictProtocolBinding
    useOfForceControlScope     := .immediateActionOnly
    severityAndVulnerability   := .standardThreshold
    traffickingAndPositiveDuty := .traditionalTextual }

/-- Enumeration of all 16 readings in the `Articles2to4Reading` coordinate space. -/
def allReadings : List Articles2to4Reading :=
  let dpAxes : List DeathPenaltyEvolution := [.strictProtocolBinding, .livingInstrumentAbolition]
  let ufAxes : List UseOfForceControlScope := [.immediateActionOnly, .planningAndControlStrict]
  let svAxes : List SeverityAndVulnerability := [.standardThreshold, .strictCustodyAndDignity]
  let trAxes : List TraffickingAndPositiveDuty := [.traditionalTextual, .rantsevSmPositiveDuties]
  dpAxes.flatMap fun dp =>
    ufAxes.flatMap fun uf =>
      svAxes.flatMap fun sv =>
        trAxes.map fun tr =>
          ⟨dp, uf, sv, tr⟩

/-! ### 2. Article 2 — Right to Life (Death Penalty, Lethal Force, Preventive & Procedural Duties) -/

/-- Context in which a death penalty sentence, execution, or extradition exposure arises.
    Distinguishes time of sentence/execution from when the underlying *act* was committed
    (which governs Protocol No. 6 Art. 2). -/
inductive DeathPenaltyContext where
  | noDeathPenalty
  | sentenceOrExecutionInPeacetime
  | sentenceOrExecutionInWartime
  | transferExposingToRealRiskOfDeathPenalty
  deriving DecidableEq, Repr

/-- Respondent State ratification and Protocol No. 6 Art. 2 notification status. -/
structure ProtocolRatification where
  protocol6Ratified          : Bool
  protocol13Ratified         : Bool
  /-- Protocol No. 6 Art. 2 requires communicating the relevant wartime death-penalty
      statutory provisions to the Secretary General of the Council of Europe.
      Defaults to `.unknown` (no silent `.no` coercion). -/
  warLawNotifiedToCoESecGen  : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Input for evaluating death penalty compliance under Art. 2 § 1, Art. 3 (*Öcalan* [GC]
    §§ 165–175; *Al-Saadoon and Mufdhi* §§ 115–145), and Protocols Nos. 6 and 13. -/
structure DeathPenaltyInput where
  context                           : DeathPenaltyContext
  /-- Protocol No. 6 Art. 2 hinges on whether the *act* was committed in time of war
      or of imminent threat of war, NOT merely whether sentence or execution occurs in wartime. -/
  actCommittedInWarOrImminentThreat : TriBool := .unknown
  /-- Protocol No. 6 Art. 2: specific domestic statutory provision for wartime death penalty
      applied strictly in the instances laid down in that law and in accordance with its provisions. -/
  wartimeStatutoryProvisionApplied  : TriBool := .unknown
  ratification                      : ProtocolRatification
  /-- Art. 2 § 1 s. 2: sentence of a court following conviction of a crime for which
      the penalty is provided by law. -/
  providedByLawAndCourtConviction   : TriBool
  /-- *Öcalan v. Turkey* [GC] §§ 165–175: the Grand Chamber did NOT conclusively decide
      general Art. 2 abolition; it found an **Article 3** violation (inhuman treatment)
      for imposing a death sentence following an unfair trial in circumstances creating
      a genuine fear of execution. -/
  fairTrialCompliant                : TriBool
  /-- *Öcalan v. Turkey* [GC] §§ 166–175: whether imposition of the sentence created a
      genuine fear of execution. Defaults to `.unknown` (never silently assumes fear). -/
  genuineFearOfExecution            : TriBool := .unknown
  /-- P6 Art. 3 and P13 Art. 2 strictly forbid Art. 15 derogations; carried to prove immunity. -/
  art15DerogationInvoked            : Bool := false
  deriving DecidableEq, Repr

/-- Evaluate death penalty compliance under Art. 2 § 1, Art. 3 (*Öcalan* [GC] §§ 165–175;
    *Al-Saadoon and Mufdhi* §§ 115–145), and Protocols Nos. 6 and 13.
    Accumulates ALL independent violation reasons without discarding P6 notification breaches,
    domestic legal basis defects, or *Öcalan* unfair-trial Art. 2 § 1 / Art. 3 violations alongside
    Protocol No. 13 or *Al-Saadoon* living-instrument grounds. -/
def evalDeathPenaltyArt2 (r : Articles2to4Reading) (inp : DeathPenaltyInput) : Verdict :=
  match inp.context with
  | .noDeathPenalty => Verdict.mkSat
  | .sentenceOrExecutionInPeacetime
  | .sentenceOrExecutionInWartime
  | .transferExposingToRealRiskOfDeathPenalty =>
    let vP13 : Verdict :=
      if inp.ratification.protocol13Ratified then
        Verdict.mkViol "P13-Art.1+Art.2:death_penalty_abolished_all_circumstances"
      else
        Verdict.mkSat
    let vP6 : Verdict :=
      if inp.ratification.protocol6Ratified then
        match inp.actCommittedInWarOrImminentThreat with
        | .no =>
          Verdict.mkViol "P6-Art.1:death_penalty_abolished_for_non_wartime_acts"
        | .unknown =>
          Verdict.mkMissing "P6-Art.2:act_committed_in_war_or_imminent_threat_fact"
        | .yes =>
          let vP6Law := Verdict.requireFact inp.wartimeStatutoryProvisionApplied
            "P6-Art.2:no_specific_wartime_statutory_provision"
            "P6-Art.2:wartime_statutory_provision_fact"
          let vP6Notify := Verdict.requireFact inp.ratification.warLawNotifiedToCoESecGen
            "P6-Art.2:wartime_law_not_communicated_to_secgen"
            "P6-Art.2:wartime_law_notification_fact"
          Verdict.allOf [vP6Law, vP6Notify]
      else
        Verdict.mkSat
    let vEvolutive : Verdict :=
      match r.deathPenaltyEvolution with
      | .livingInstrumentAbolition =>
        match inp.context with
        | .transferExposingToRealRiskOfDeathPenalty =>
          Verdict.mkViol "Art.3+AlSaadoon:transfer_exposing_to_real_risk_of_death_penalty_violates_art3"
        | _ =>
          Verdict.mkViol "Art.3+AlSaadoon:living_instrument_death_penalty_prohibited"
      | .strictProtocolBinding =>
        Verdict.mkSat
    let vLaw : Verdict :=
      Verdict.requireFact inp.providedByLawAndCourtConviction
        "Art.2_1:death_penalty_not_provided_by_law_or_court"
        "Art.2_1:death_penalty_law_conviction_fact"
    let vOcalan : Verdict :=
      match inp.fairTrialCompliant with
      | .yes => Verdict.mkSat
      | .unknown => Verdict.mkMissing "Art.2_1+Art.3+Ocalan:fair_trial_fact"
      | .no =>
        -- *Öcalan* [GC] §§ 165–169: imposing/executing a death penalty following an unfair trial
        -- is unlawful under Art. 2 § 1 (arbitrary deprivation of life), AND where it creates
        -- a genuine fear of execution it additionally violates Art. 3 (inhuman treatment).
        let vUnfairArt2 :=
          Verdict.mkViol "Art.2_1+Ocalan:death_penalty_after_unfair_trial_arbitrary_under_art2"
        let vFearArt3 :=
          match inp.genuineFearOfExecution with
          | .yes => Verdict.mkViol "Art.3+Ocalan:death_sentence_after_unfair_trial_inhuman_treatment"
          | .no => Verdict.mkSat
          | .unknown => Verdict.mkMissing "Art.3+Ocalan:genuine_fear_of_execution_fact"
        vUnfairArt2.and vFearArt3
    Verdict.allOf [vP13, vP6, vEvolutive, vLaw, vOcalan]

/-- Exhaustive closed list of permissible purposes under Art. 2 § 2(a)-(c),
    together with representative outside-list purposes that can never justify lethal force. -/
inductive Art2ForcePurpose where
  | defenceFromUnlawfulViolence_2_2_a
  | lawfulArrestOrPreventEscape_2_2_b
  | quellingRiotOrInsurrection_2_2_c
  | propertyProtectionOnly
  | deterrentOrPunitiveForce
  | nationalSecurityPreemption
  | otherUnlistedPurpose (label : String)
  deriving DecidableEq, Repr

/-- Membership predicate for the exhaustive closed list of Art. 2 § 2(a)-(c). -/
def Art2ForcePurpose.inClosedList : Art2ForcePurpose → Bool
  | .defenceFromUnlawfulViolence_2_2_a => true
  | .lawfulArrestOrPreventEscape_2_2_b => true
  | .quellingRiotOrInsurrection_2_2_c  => true
  | .propertyProtectionOnly            => false
  | .deterrentOrPunitiveForce          => false
  | .nationalSecurityPreemption        => false
  | .otherUnlistedPurpose _            => false

/-- Input for evaluating intentional or potentially lethal state use of force under Art. 2 § 2. -/
structure Art2UseOfForceInput where
  potentiallyLethalStateForce           : TriBool
  /-- Art. 15 § 2 narrow exception: deaths resulting from lawful acts of war under a valid
      Art. 15 derogation are excluded from ordinary Art. 2 § 2 liability. -/
  lawfulActOfWarArt15_2                 : TriBool := .no
  purpose                               : Art2ForcePurpose
  purposeFactuallyEstablished           : TriBool
  /-- Domestic legal basis & lawfulness of the arrest/detention or riot-quelling action. -/
  actionLawfullyTaken                   : TriBool
  /-- Art. 2 § 2: force must be "no more than absolutely necessary" (evaluative open texture
      `.absoluteNecessityArt2_2` when `.unknown`). -/
  absolutelyNecessary                   : TriBool
  /-- *McCann and Others v. UK* [GC]: operational planning, intelligence handling, and
      command control must minimise recourse to lethal force (evaluative open texture
      `.custom "art2_mccann_planning_control"` when `.unknown`). -/
  operationProperlyPlannedAndControlled : TriBool
  deriving DecidableEq, Repr

/-- Evaluate state use of potentially lethal force under Art. 2 § 2, Art. 15 § 2, and
    *McCann* [GC].
    - Excludes deaths resulting from lawful acts of war under Art. 15 § 2.
    - When `purposeFactuallyEstablished = .unknown`, emits `.undet (.missingFact ...)`
      and NEVER emits `.viol` solely from an unproven `Art2ForcePurpose` tag.
    - Any factually established purpose outside the exhaustive closed list `(a)-(c)` is
      an unconditional `.viol`. -/
def evalArt2UseOfForce (r : Articles2to4Reading) (inp : Art2UseOfForceInput) : Verdict :=
  match inp.potentiallyLethalStateForce with
  | .no => Verdict.mkSat
  | .unknown => Verdict.mkMissing "Art.2:potentially_lethal_state_force_fact"
  | .yes =>
    match inp.lawfulActOfWarArt15_2 with
    | .yes => Verdict.mkSat
    | .unknown => Verdict.mkMissing "Art.2+Art.15_2:lawful_act_of_war_fact"
    | .no =>
      let vPurpose : Verdict :=
        match inp.purposeFactuallyEstablished with
        | .unknown => Verdict.mkMissing "Art.2_2:purpose_fact"
        | .no => Verdict.mkViol "Art.2_2:claimed_purpose_not_established"
        | .yes =>
          if inp.purpose.inClosedList then
            Verdict.mkSat
          else
            Verdict.mkViol "Art.2_2:purpose_outside_exhaustive_closed_list"
      let vLawful :=
        Verdict.requireFact inp.actionLawfullyTaken
          "Art.2_2:action_not_lawfully_taken"
          "Art.2_2:lawfulness_fact"
      let vAbsNec :=
        Verdict.requireEvaluative inp.absolutelyNecessary
          "Art.2_2:force_exceeds_absolute_necessity"
          .absoluteNecessityArt2_2
      let vPlanning :=
        match r.useOfForceControlScope with
        | .planningAndControlStrict =>
          Verdict.requireEvaluative inp.operationProperlyPlannedAndControlled
            "Art.2+McCann:defective_planning_and_control"
            (.custom "art2_mccann_planning_control")
        | .immediateActionOnly =>
          Verdict.mkSat
      Verdict.allOf [vPurpose, vLawful, vAbsNec, vPlanning]

/-- Input for the Art. 2 positive operational preventive duty (*Osman v. UK* [GC] § 116). -/
structure OsmanOperationalInput where
  realAndImmediateRiskToLife        : TriBool
  authoritiesKnewOrOughtToHaveKnown : TriBool
  /-- Whether authorities took reasonable preventive measures within the scope of their powers.
      `.yes` short-circuits to `.sat` even if constructive knowledge is unknown. -/
  reasonableMeasuresTaken           : TriBool
  /-- *Osman* [GC] § 116: duty must not be interpreted to impose an impossible or
      disproportionate burden on authorities. Defaults to `.unknown`. -/
  imposesDisproportionateBurden     : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Evaluate the *Osman v. UK* [GC] positive operational duty to protect an identified
    individual's life from a real and immediate risk. -/
def evalArt2OsmanPreventiveDuty (inp : OsmanOperationalInput) : Verdict :=
  if inp.reasonableMeasuresTaken == .yes then
    Verdict.mkSat
  else if inp.imposesDisproportionateBurden == .yes then
    Verdict.mkSat
  else
    match inp.realAndImmediateRiskToLife, inp.authoritiesKnewOrOughtToHaveKnown with
    | .no, _ => Verdict.mkSat
    | _, .no => Verdict.mkSat
    | .yes, .yes =>
      match inp.reasonableMeasuresTaken with
      | .yes => Verdict.mkSat
      | .unknown => Verdict.mkMissing "Art.2+Osman:preventive_measures_fact"
      | .no =>
        match inp.imposesDisproportionateBurden with
        | .yes => Verdict.mkSat
        | .no => Verdict.mkViol "Art.2+Osman:failure_operational_preventive_duty"
        | .unknown => Verdict.mkOpenTexture (.custom "Art.2+Osman:disproportionate_burden_assessment")
    | .unknown, .unknown =>
      Verdict.and
        (Verdict.mkMissing "Art.2+Osman:real_and_immediate_risk_fact")
        (Verdict.mkMissing "Art.2+Osman:authorities_knowledge_fact")
    | .unknown, .yes => Verdict.mkMissing "Art.2+Osman:real_and_immediate_risk_fact"
    | .yes, .unknown => Verdict.mkMissing "Art.2+Osman:authorities_knowledge_fact"

/-- Assessment tier for each Art. 2 procedural investigation criterion
    (*Mustafa Tunç and Fecire Tunç v. Turkey* [GC] § 225):
    distinguishes complete absence / serious structural failure (`.viol`) from a minor
    isolated shortcoming requiring holistic overall-adequacy assessment. -/
inductive InvestigationCriterionStatus where
  | satisfied
  | minorIsolatedShortcoming
  | seriousFailureOrAbsent
  | unknown
  deriving DecidableEq, Repr

/-- Input for the Art. 2 procedural obligation to conduct an effective official investigation
    (*Makaratzis v. Greece* [GC]; *Al-Skeini* [GC] §§ 163–167;
    *Mustafa Tunç and Fecire Tunç* [GC] §§ 169–182, 225). -/
structure Art2ProceduralInput where
  suspiciousOrStateAttributedDeath                              : TriBool
  /-- *Makaratzis v. Greece* [GC]: potentially lethal state force or life-threatening
      incident triggers the Art. 2 procedural duty even where the victim survives. -/
  potentiallyLethalForceOrLifeThreateningIncidentVictimSurvived : TriBool := .no
  officialExOfficioInitiation                                   : InvestigationCriterionStatus
  independentAndImpartial                                       : InvestigationCriterionStatus
  effectiveAndAdequate                                          : InvestigationCriterionStatus
  promptAndReasonablyExpeditious                                : InvestigationCriterionStatus
  accessibleToNextOfKinAndPublicScrutiny                        : InvestigationCriterionStatus
  /-- *Mustafa Tunç* [GC] § 225: holistic overall-adequacy assessment applied when one or
      more criteria show only a minor isolated shortcoming (no serious structural failure).
      When `.unknown`, emits `.openTexture (.custom "art2_investigation_holistic_adequacy")`. -/
  holisticOverallAdequacyMet                                    : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Helper evaluating a single Art. 2 investigation criterion for serious failure or factual gap. -/
def evalInvestigationCriterion (st : InvestigationCriterionStatus)
    (violCode : String) (missingLabel : String) : Verdict :=
  match st with
  | .satisfied | .minorIsolatedShortcoming => Verdict.mkSat
  | .seriousFailureOrAbsent => Verdict.mkViol violCode
  | .unknown => Verdict.mkMissing missingLabel

/-- Evaluate the Art. 2 procedural duty to investigate suspicious/state-attributed deaths
    AND potentially lethal / life-threatening incidents where the victim survived
    (*Makaratzis* [GC]), incorporating the holistic overall-adequacy rule of
    *Mustafa Tunç and Fecire Tunç* [GC] § 225. -/
def evalArt2ProceduralInvestigation (inp : Art2ProceduralInput) : Verdict :=
  let trigger :=
    inp.suspiciousOrStateAttributedDeath.or
      inp.potentiallyLethalForceOrLifeThreateningIncidentVictimSurvived
  match trigger with
  | .no => Verdict.mkSat
  | .unknown => Verdict.mkMissing "Art.2_proc:death_or_life_threatening_incident_trigger_fact"
  | .yes =>
    let vInit := evalInvestigationCriterion inp.officialExOfficioInitiation
      "Art.2_proc:no_ex_officio_investigation"
      "Art.2_proc:ex_officio_initiation_fact"
    let vIndep := evalInvestigationCriterion inp.independentAndImpartial
      "Art.2_proc:investigation_lacks_independence"
      "Art.2_proc:independence_fact"
    let vEff := evalInvestigationCriterion inp.effectiveAndAdequate
      "Art.2_proc:investigation_ineffective"
      "Art.2_proc:effectiveness_fact"
    let vPrompt := evalInvestigationCriterion inp.promptAndReasonablyExpeditious
      "Art.2_proc:investigation_lacks_promptness"
      "Art.2_proc:promptness_fact"
    let vAccess := evalInvestigationCriterion inp.accessibleToNextOfKinAndPublicScrutiny
      "Art.2_proc:next_of_kin_excluded_from_scrutiny"
      "Art.2_proc:accessibility_fact"
    let hasMinor : Bool :=
      inp.officialExOfficioInitiation == .minorIsolatedShortcoming ||
      inp.independentAndImpartial == .minorIsolatedShortcoming ||
      inp.effectiveAndAdequate == .minorIsolatedShortcoming ||
      inp.promptAndReasonablyExpeditious == .minorIsolatedShortcoming ||
      inp.accessibleToNextOfKinAndPublicScrutiny == .minorIsolatedShortcoming
    let vHolistic : Verdict :=
      if hasMinor then
        Verdict.requireEvaluative inp.holisticOverallAdequacyMet
          "Art.2_proc+MustafaTunc:investigation_inadequate_overall"
          (.custom "art2_investigation_holistic_adequacy")
      else
        Verdict.mkSat
    Verdict.allOf [vInit, vIndep, vEff, vPrompt, vAccess, vHolistic]

/-- Composite Article 2 case input combining all four limbs. -/
structure Art2CaseInput where
  deathPenalty : DeathPenaltyInput
  useOfForce   : Art2UseOfForceInput
  osmanDuty    : OsmanOperationalInput
  procedural   : Art2ProceduralInput
  deriving DecidableEq, Repr

/-- Composite Article 2 evaluation across death penalty, use of force, positive preventive
    duty, and procedural investigation obligation. -/
def evalArt2 (r : Articles2to4Reading) (inp : Art2CaseInput) : Verdict :=
  Verdict.allOf [
    evalDeathPenaltyArt2 r inp.deathPenalty,
    evalArt2UseOfForce r inp.useOfForce,
    evalArt2OsmanPreventiveDuty inp.osmanDuty,
    evalArt2ProceduralInvestigation inp.procedural
  ]

/-! ### 3. Article 3 — Absolute Prohibition of Torture, Inhuman or Degrading Treatment -/

/-- Classification of alleged ill-treatment relative to the Art. 3 minimum level of severity. -/
inductive Art3TreatmentClass where
  | torture
  | inhumanTreatmentOrPunishment
  | degradingTreatmentOrPunishment
  | belowMinimumSeverity
  | evaluativeUnresolved
  deriving DecidableEq, Repr

/-- Whether the treatment classification meets the Art. 3 minimum level of severity. -/
def Art3TreatmentClass.reachesThreshold : Art3TreatmentClass → TriBool
  | .torture                        => .yes
  | .inhumanTreatmentOrPunishment   => .yes
  | .degradingTreatmentOrPunishment => .yes
  | .belowMinimumSeverity           => .no
  | .evaluativeUnresolved           => .unknown

/-- Violation code specific to the Art. 3 severity tier. -/
def Art3TreatmentClass.violationCode : Art3TreatmentClass → String
  | .torture                        => "Art.3:prohibition_of_torture_violated"
  | .inhumanTreatmentOrPunishment   => "Art.3:prohibition_of_inhuman_treatment_violated"
  | .degradingTreatmentOrPunishment => "Art.3:prohibition_of_degrading_treatment_violated"
  | .belowMinimumSeverity           => "Art.3:none"
  | .evaluativeUnresolved           => "Art.3+Bouyid:unnecessary_police_or_custody_force_degrading"

/-- Input for substantive Art. 3 assessment.
    Separates direct state attribution (`stateAttribution`) from positive-duty breach
    (`positiveDutyFailure`), and models *Bouyid v. Belgium* [GC] §§ 100–101 across both
    deprivation of liberty and police encounters/control (`inStateCustodyOrPoliceControl` +
    `unnecessaryPhysicalForceByStateAgent`).
    The five state-plea fields are carried explicitly to prove mathematically that Art. 3
    is strictly invariant to all of them (*Chahal*, *Saadi* [GC], *Gäfgen* [GC]). -/
structure Art3SubstantiveInput where
  treatmentClass                       : Art3TreatmentClass
  stateAttribution                     : TriBool
  positiveDutyFailure                  : TriBool := .no
  /-- *Bouyid v. Belgium* [GC] §§ 88, 100–101: person deprived of liberty OR confronted
      with law-enforcement officers / under police control. -/
  inStateCustodyOrPoliceControl        : TriBool := .no
  /-- *Bouyid v. Belgium* [GC] §§ 100–101: physical force by state agents not made strictly
      necessary by the person's own conduct. Under `strictCustodyAndDignity`, this violates
      Art. 3 regardless of `treatmentClass` (cannot be bypassed by `.belowMinimumSeverity`). -/
  unnecessaryPhysicalForceByStateAgent : TriBool := .no
  nationalSecurityPleaded              : Bool := false
  counterTerrorismOrTickingBombPleaded : Bool := false
  applicantDangerousnessOrSeriousCrime : Bool := false
  publicEmergencyArt15Pleaded          : Bool := false
  proportionalityBalancingPleaded      : Bool := false
  deriving DecidableEq, Repr

/-- Evaluate substantive Article 3 compliance.
    - STRICTLY ABSOLUTE: national security, counter-terrorism / ticking-bomb urgency,
      applicant dangerousness, Art. 15 emergency, and proportionality balancing NEVER justify
      or excuse treatment violating Art. 3.
    - *Bouyid* [GC] §§ 100–101 override: under `strictCustodyAndDignity`, established
      unnecessary state physical force during custody or police control ALWAYS violates
      Art. 3 (human dignity / degrading treatment) even if `treatmentClass = .belowMinimumSeverity`.
    - Uncertainty hygiene: if `stateAttribution = .no` and `positiveDutyFailure = .no`,
      returns `.sat` even when severity is unresolved; if BOTH state responsibility and
      severity are unknown, accumulates BOTH uncertainty reasons. -/
def evalArt3Substantive (r : Articles2to4Reading) (inp : Art3SubstantiveInput) : Verdict :=
  let stateResp : TriBool := inp.stateAttribution.or inp.positiveDutyFailure
  let bouyidForce : TriBool :=
    inp.inStateCustodyOrPoliceControl.and inp.unnecessaryPhysicalForceByStateAgent
  let bouyidStrict : Bool := r.severityAndVulnerability == .strictCustodyAndDignity
  let bouyidEstablished : Bool := bouyidStrict && (bouyidForce == .yes)
  let bouyidUncertainty : Verdict :=
    if !bouyidStrict then
      Verdict.mkSat
    else
      match inp.inStateCustodyOrPoliceControl, inp.unnecessaryPhysicalForceByStateAgent with
      | .no, _ | _, .no => Verdict.mkSat
      | .yes, .yes => Verdict.mkSat
      | .yes, .unknown => Verdict.mkOpenTexture (.custom "art3_bouyid_strict_necessity_of_force")
      | .unknown, .yes => Verdict.mkMissing "Art.3+Bouyid:custody_or_police_control_fact"
      | .unknown, .unknown =>
        Verdict.and
          (Verdict.mkMissing "Art.3+Bouyid:custody_or_police_control_fact")
          (Verdict.mkOpenTexture (.custom "art3_bouyid_strict_necessity_of_force"))
  match stateResp with
  | .no => Verdict.mkSat
  | .yes =>
    match inp.treatmentClass.reachesThreshold with
    | .yes =>
      if bouyidEstablished then
        Verdict.mkViol inp.treatmentClass.violationCode
          ["Art.3+Bouyid:unnecessary_police_or_custody_force_degrading"]
      else
        Verdict.mkViol inp.treatmentClass.violationCode
    | .no =>
      if bouyidEstablished then
        Verdict.mkViol "Art.3+Bouyid:unnecessary_police_or_custody_force_degrading"
      else
        bouyidUncertainty
    | .unknown =>
      if bouyidEstablished then
        Verdict.mkViol "Art.3+Bouyid:unnecessary_police_or_custody_force_degrading"
      else
        Verdict.and (Verdict.mkOpenTexture .minimumLevelOfSeverityArt3) bouyidUncertainty
  | .unknown =>
    let vAttr := Verdict.mkMissing "Art.3:state_attribution_or_positive_duty_fact"
    match inp.treatmentClass.reachesThreshold with
    | .yes => vAttr
    | .no =>
      if bouyidEstablished then
        vAttr
      else if bouyidStrict && (bouyidForce == .unknown) then
        Verdict.and vAttr bouyidUncertainty
      else
        Verdict.mkSat
    | .unknown =>
      if bouyidEstablished then
        vAttr
      else
        Verdict.allOf [vAttr, Verdict.mkOpenTexture .minimumLevelOfSeverityArt3, bouyidUncertainty]

/-- Temporal posture of the expulsion or extradition (*Soering v. UK*; *Saadi v. Italy* [GC]):
    distinguishes a proposed/pending removal (prospective Art. 3 violation if executed) from
    an already-executed removal (consummated refoulement violation). -/
inductive RemovalStatus where
  | proposedPendingExecution
  | alreadyExecuted
  deriving DecidableEq, Repr

/-- Input for absolute Art. 3 *non-refoulement* (*Soering v. UK*; *Saadi v. Italy* [GC]). -/
structure Art3NonRefoulementInput where
  removalOrExtraditionContemplated : TriBool
  removalStatus                    : RemovalStatus := .proposedPendingExecution
  /-- Substantial grounds shown for believing the individual faces a real risk of Art. 3
      ill-treatment in the receiving State. -/
  substantialGroundsRealRiskArt3   : TriBool
  /-- Non-justifying pleas carried to prove strict invariance under *Saadi v. Italy* [GC]. -/
  nationalSecurityThreat           : Bool := false
  applicantDangerousness           : Bool := false
  terrorismConvictionOrSuspicion   : Bool := false
  art15EmergencyPleaded            : Bool := false
  deriving DecidableEq, Repr

/-- Evaluate Art. 3 absolute *non-refoulement* (*Soering*; *Saadi v. Italy* [GC]).
    - Proposed removal with real risk -> `.viol` tagged `"Art3:prospective_violation_if_removed"`.
    - Already executed removal with real risk -> `.viol` tagged `"Art3:consummated_refoulement_violation"`.
    - Unknown real risk -> `.openTexture (.custom "art3_non_refoulement_real_risk")`.
    - Strictly invariant to national security, dangerousness, terrorism, or Art. 15 emergency. -/
def evalArt3NonRefoulement (inp : Art3NonRefoulementInput) : Verdict :=
  match inp.removalStatus with
  | .alreadyExecuted =>
    -- An already-executed removal is evaluated directly on real risk regardless of
    -- `removalOrExtraditionContemplated` (which applies to prospective removals).
    match inp.substantialGroundsRealRiskArt3 with
    | .yes => Verdict.mkViol "Art3:consummated_refoulement_violation"
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkOpenTexture (.custom "art3_non_refoulement_real_risk")
  | .proposedPendingExecution =>
    match inp.removalOrExtraditionContemplated with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "Art.3_refoulement:removal_fact"
    | .yes =>
      match inp.substantialGroundsRealRiskArt3 with
      | .yes => Verdict.mkViol "Art3:prospective_violation_if_removed"
      | .no => Verdict.mkSat
      | .unknown => Verdict.mkOpenTexture (.custom "art3_non_refoulement_real_risk")

/-- Input for Art. 3 procedural duty to investigate arguable ill-treatment claims
    (*Assenov v. Bulgaria*; *Bouyid v. Belgium* [GC]). -/
structure Art3ProceduralInput where
  arguableArt3Claim              : TriBool
  officialEffectiveInvestigation : TriBool
  independentAndImpartial        : TriBool
  promptAndThorough              : TriBool
  victimAccessAndScrutiny        : TriBool
  deriving DecidableEq, Repr

/-- Evaluate the Art. 3 procedural investigation duty. -/
def evalArt3ProceduralInvestigation (inp : Art3ProceduralInput) : Verdict :=
  match inp.arguableArt3Claim with
  | .no => Verdict.mkSat
  | .unknown => Verdict.mkMissing "Art.3_proc:arguable_claim_fact"
  | .yes =>
    let vEff := Verdict.requireFact inp.officialEffectiveInvestigation
      "Art.3_proc:no_effective_official_investigation"
      "Art.3_proc:effective_investigation_fact"
    let vIndep := Verdict.requireFact inp.independentAndImpartial
      "Art.3_proc:investigation_lacks_independence"
      "Art.3_proc:independence_fact"
    let vPrompt := Verdict.requireFact inp.promptAndThorough
      "Art.3_proc:investigation_lacks_promptness_thoroughness"
      "Art.3_proc:promptness_fact"
    let vAccess := Verdict.requireFact inp.victimAccessAndScrutiny
      "Art.3_proc:victim_access_denied"
      "Art.3_proc:victim_access_fact"
    Verdict.allOf [vEff, vIndep, vPrompt, vAccess]

/-- Composite Article 3 case input. -/
structure Art3CaseInput where
  substantive    : Art3SubstantiveInput
  nonRefoulement : Art3NonRefoulementInput
  procedural     : Art3ProceduralInput
  deriving DecidableEq, Repr

/-- Composite Article 3 evaluation across substantive prohibition, absolute non-refoulement,
    and procedural investigation duty. -/
def evalArt3 (r : Articles2to4Reading) (inp : Art3CaseInput) : Verdict :=
  Verdict.allOf [
    evalArt3Substantive r inp.substantive,
    evalArt3NonRefoulement inp.nonRefoulement,
    evalArt3ProceduralInvestigation inp.procedural
  ]

/-! ### 4. Article 4 — Slavery, Servitude, Forced Labour & Human Trafficking Positive Duties -/

/-- Conduct category under Article 4:
    - § 1 absolute core: slavery and servitude;
    - § 2 forced or compulsory labour;
    - *Rantsev* / *S.M. v. Croatia* [GC] §§ 296–303: explicitly distinguishes `humanTrafficking`
      (meeting the three Palermo/Anti-Trafficking Convention elements) from
      `forcedProstitutionOrExploitation` (which engages Art. 4 as forced/compulsory labour
      or exploitation even where not all trafficking elements are established). -/
inductive Art4Conduct where
  | none
  | slavery_4_1
  | servitude_4_1
  | forcedOrCompulsoryLabour_4_2
  | humanTrafficking
  | forcedProstitutionOrExploitation
  deriving DecidableEq, Repr

/-- Exhaustive closed list of Art. 4 § 3(a)-(d) exclusions from "forced or compulsory labour",
    plus explicit non-listed claims. These exclusions apply ONLY to Art. 4 § 2, NEVER to § 1.
    Per `convention_eng.txt` Art. 4 § 3(a), exclusion (a) covers work required in the ordinary
    course of Art. 5 detention OR during conditional release from such detention. -/
inductive Art4_3Exclusion where
  | none
  | art5DetentionOrConditionalReleaseWork_4_3_a
  | militaryOrConscientiousObjectorService_4_3_b
  | emergencyOrCalamityService_4_3_c
  | normalCivicObligation_4_3_d
  | unlistedEconomicOrFiscalExigency
  deriving DecidableEq, Repr

/-- Membership predicate for the exhaustive closed list of Art. 4 § 3(a)-(d). -/
def Art4_3Exclusion.inClosedList : Art4_3Exclusion → Bool
  | .art5DetentionOrConditionalReleaseWork_4_3_a  => true
  | .militaryOrConscientiousObjectorService_4_3_b => true
  | .emergencyOrCalamityService_4_3_c             => true
  | .normalCivicObligation_4_3_d                  => true
  | .none                                         => false
  | .unlistedEconomicOrFiscalExigency             => false

/-- Input for substantive (negative-obligation) Article 4 evaluation.
    Separates direct state perpetration or complicity (`directStatePerpetrationOrComplicity`)
    from private-actor conduct (`privateActorConduct`), so purely private trafficking or
    exploitation does NOT impose strict direct liability on the State when all positive
    obligations are fulfilled (*S.M. v. Croatia* [GC] §§ 296–303). -/
structure Art4SubstantiveInput where
  conduct                             : Art4Conduct
  conductFactuallyEstablished         : TriBool
  /-- Direct perpetration or complicity by State agents/organs. -/
  directStatePerpetrationOrComplicity : TriBool
  /-- Conduct committed by private (non-State) actors; engages positive obligations in
      `evalArt4TraffickingPositive`, not direct negative-obligation attribution. -/
  privateActorConduct                 : TriBool := .no
  claimedExclusion                    : Art4_3Exclusion := .none
  /-- Whether the statutory preconditions of the claimed Art. 4 § 3 exclusion are met
      (e.g., Art. 5-compliant detention or conditional release for (a); genuine calamity for (c)).
      Defaults to `.unknown` (no silent `.no` coercion). -/
  exclusionConditionsMet              : TriBool := .unknown
  /-- Art. 15 § 2 bars derogation from Art. 4 § 1; carried to prove immunity. -/
  art15EmergencyDerogationPleaded     : Bool := false
  /-- Imported precondition from the Art. 15 derogation gate (`DerogationAbuseDefeasible`):
      whether a valid Art. 15 § 1 derogation applies to Art. 4 § 2 (forced labour).
      Returns `.missingFact` when `.unknown` (and no Art. 4 § 3 exclusion applies);
      NEVER justifies Art. 4 § 1 slavery or servitude. Defaults to `.unknown`. -/
  art15DerogationValidated            : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Evaluate substantive (negative-obligation) Article 4 compliance.
    Key structural invariants:
    - Art. 4 § 1 (slavery & servitude) perpetrated/complicit by the State is ABSOLUTE and
      completely immune to Art. 4 § 3(a)-(d) exclusions and Art. 15 derogations.
    - Purely private-actor conduct (`directStatePerpetrationOrComplicity = .no`) yields `.sat`
      on this negative-obligation limb; State responsibility is governed by the decoupled
      positive obligations in `evalArt4TraffickingPositive`. -/
def evalArt4Substantive (r : Articles2to4Reading) (inp : Art4SubstantiveInput) : Verdict :=
  match inp.conduct with
  | .none => Verdict.mkSat
  | .slavery_4_1 =>
    match inp.conductFactuallyEstablished with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "Art.4_1:slavery_fact"
    | .yes =>
      match inp.directStatePerpetrationOrComplicity with
      | .no => Verdict.mkSat
      | .unknown => Verdict.mkMissing "Art.4_1:direct_state_attribution_fact"
      | .yes => Verdict.mkViol "Art.4_1:absolute_prohibition_of_slavery"
  | .servitude_4_1 =>
    match inp.conductFactuallyEstablished with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "Art.4_1:servitude_fact"
    | .yes =>
      match inp.directStatePerpetrationOrComplicity with
      | .no => Verdict.mkSat
      | .unknown => Verdict.mkMissing "Art.4_1:direct_state_attribution_fact"
      | .yes => Verdict.mkViol "Art.4_1:absolute_prohibition_of_servitude"
  | .forcedOrCompulsoryLabour_4_2 =>
    match inp.conductFactuallyEstablished with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "Art.4_2:forced_labour_fact"
    | .yes =>
      match inp.directStatePerpetrationOrComplicity with
      | .no => Verdict.mkSat
      | .unknown => Verdict.mkMissing "Art.4_2:direct_state_attribution_fact"
      | .yes =>
        let vExclusion : Verdict :=
          if inp.claimedExclusion.inClosedList then
            Verdict.requireFact inp.exclusionConditionsMet
              "Art.4_2+4_3:exclusion_conditions_not_met"
              "Art.4_3:exclusion_conditions_fact"
          else
            Verdict.mkViol "Art.4_2:forced_labour_outside_art4_3_closed_list"
        match inp.art15DerogationValidated with
        | .yes => Verdict.mkSat
        | .no => vExclusion
        | .unknown =>
          Verdict.or vExclusion (Verdict.mkMissing "Art.4_2+Art.15:derogation_gate_validation_fact")
  | .humanTrafficking =>
    match inp.conductFactuallyEstablished with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "Art.4+Rantsev:human_trafficking_fact"
    | .yes =>
      match inp.directStatePerpetrationOrComplicity with
      | .no => Verdict.mkSat
      | .unknown => Verdict.mkMissing "Art.4+Rantsev:direct_state_attribution_fact"
      | .yes =>
        match r.traffickingAndPositiveDuty with
        | .rantsevSmPositiveDuties =>
          Verdict.mkViol "Art.4+Rantsev+SMCroatia:state_perpetrated_or_complicit_human_trafficking"
        | .traditionalTextual =>
          Verdict.mkOpenTexture .livingInstrumentConsensus
  | .forcedProstitutionOrExploitation =>
    match inp.conductFactuallyEstablished with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "Art.4+SMCroatia:forced_prostitution_or_exploitation_fact"
    | .yes =>
      match inp.directStatePerpetrationOrComplicity with
      | .no => Verdict.mkSat
      | .unknown => Verdict.mkMissing "Art.4+SMCroatia:direct_state_attribution_fact"
      | .yes =>
        match r.traffickingAndPositiveDuty with
        | .rantsevSmPositiveDuties =>
          Verdict.mkViol "Art.4+SMCroatia:state_perpetrated_or_complicit_forced_prostitution"
        | .traditionalTextual =>
          Verdict.mkOpenTexture .livingInstrumentConsensus

/-- Input for Art. 4 decoupled three-fold positive anti-trafficking & anti-exploitation duties
    (*Rantsev v. Cyprus and Russia* §§ 284–289; *S.M. v. Croatia* [GC] §§ 306–320;
    *V.C.L. and A.N. v. the United Kingdom* §§ 152–159).
    The three duties have distinct triggers and are evaluated independently:
    (1) Adequate legislative/criminalisation framework (standing general duty, evaluated
        independently of individual operational risk);
    (2) Operational protection measures (triggered by actual/constructive knowledge of a
        real and immediate risk to an identified individual);
    (3) Effective official investigation (triggered by a credible suspicion or arguable claim). -/
structure Art4TraffickingPositiveInput where
  /-- Limb 1: adequate legislative and regulatory criminalisation framework (*Rantsev* § 285). -/
  adequateLegislativeCriminalisation : TriBool
  /-- Limb 2: real and immediate risk to an identified individual of trafficking/exploitation. -/
  realAndImmediateRiskToIndividual   : TriBool
  /-- Limb 2: authorities knew or ought to have known of that real and immediate risk. -/
  authoritiesKnewOrOughtToHaveKnown  : TriBool
  /-- Limb 2: reasonable operational protection measures taken (including victim identification
      and non-prosecution assessment per *V.C.L. and A.N.*). -/
  operationalProtectionMeasuresTaken : TriBool
  /-- Limb 3: credible suspicion or arguable claim of Art. 4 trafficking or exploitation. -/
  credibleSuspicionOrArguableClaim   : TriBool
  /-- Limb 3: effective, independent, prompt official investigation (*S.M. v. Croatia* § 312). -/
  effectiveOfficialInvestigation     : TriBool
  deriving DecidableEq, Repr

/-- Evaluate Art. 4 decoupled three-fold positive duties:
    (1) legislative & criminalisation framework (independent of individual risk),
    (2) operational victim protection (requires real & immediate risk + knowledge,
        short-circuiting to `.sat` when reasonable measures were taken),
    (3) procedural investigation (triggered by credible suspicion / arguable claim). -/
def evalArt4TraffickingPositive (r : Articles2to4Reading)
    (inp : Art4TraffickingPositiveInput) : Verdict :=
  let vLeg : Verdict :=
    Verdict.requireFact inp.adequateLegislativeCriminalisation
      "Art.4+Rantsev:missing_legislative_criminalisation_framework"
      "Art.4+Rantsev:legislative_framework_fact"
  let vOp : Verdict :=
    if inp.operationalProtectionMeasuresTaken == .yes then
      Verdict.mkSat
    else
      match inp.realAndImmediateRiskToIndividual, inp.authoritiesKnewOrOughtToHaveKnown with
      | .no, _ => Verdict.mkSat
      | _, .no => Verdict.mkSat
      | .yes, .yes =>
        Verdict.requireFact inp.operationalProtectionMeasuresTaken
          "Art.4+VCL:failure_operational_victim_protection"
          "Art.4+VCL:operational_protection_fact"
      | .unknown, .unknown =>
        Verdict.and
          (Verdict.mkMissing "Art.4+Rantsev:operational_risk_fact")
          (Verdict.mkMissing "Art.4+Rantsev:authorities_knowledge_fact")
      | .unknown, .yes => Verdict.mkMissing "Art.4+Rantsev:operational_risk_fact"
      | .yes, .unknown => Verdict.mkMissing "Art.4+Rantsev:authorities_knowledge_fact"
  let vInv : Verdict :=
    match inp.credibleSuspicionOrArguableClaim with
    | .no => Verdict.mkSat
    | .unknown =>
      if inp.effectiveOfficialInvestigation == .yes then
        Verdict.mkSat
      else
        Verdict.mkMissing "Art.4+SMCroatia:credible_suspicion_fact"
    | .yes =>
      Verdict.requireFact inp.effectiveOfficialInvestigation
        "Art.4+SMCroatia:failure_effective_trafficking_investigation"
        "Art.4+SMCroatia:investigation_fact"
  let combined := Verdict.allOf [vLeg, vOp, vInv]
  match r.traffickingAndPositiveDuty with
  | .rantsevSmPositiveDuties => combined
  | .traditionalTextual =>
    match combined.status with
    | .sat => Verdict.mkSat
    | _ => Verdict.mkOpenTexture .livingInstrumentConsensus

/-- Composite Article 4 case input. -/
structure Art4CaseInput where
  substantive         : Art4SubstantiveInput
  traffickingPositive : Art4TraffickingPositiveInput
  deriving DecidableEq, Repr

/-- Composite Article 4 evaluation combining direct substantive attribution and decoupled
    positive anti-trafficking / anti-exploitation obligations. -/
def evalArt4 (r : Articles2to4Reading) (inp : Art4CaseInput) : Verdict :=
  Verdict.allOf [
    evalArt4Substantive r inp.substantive,
    evalArt4TraffickingPositive r inp.traffickingPositive
  ]

/-! ### 5. Verified Universal, Structural, and Landmark Grand Chamber Theorems -/

/-! #### 5.1. 16-Reading Coordinate Space Theorems -/

theorem allReadings_count_is_16 : allReadings.length = 16 := by
  decide

theorem allReadings_nodup : allReadings.eraseDups.length = 16 := by
  decide

theorem allReadings_complete (r : Articles2to4Reading) : r ∈ allReadings := by
  rcases r with ⟨dp, uf, sv, tr⟩
  cases dp <;> cases uf <;> cases sv <;> cases tr <;> decide

/-! #### 5.2. Article 2 — Death Penalty, Protocols Nos. 6 & 13, *Öcalan*, *Al-Saadoon* -/

private theorem statusTag_and_ne_conf {a b : StatusTag} (ha : a ≠ .conf) (hb : b ≠ .conf) :
    StatusTag.and a b ≠ .conf := by
  cases a <;> cases b <;> simp_all [StatusTag.and]

private theorem verdict_and_viol_of_left {v1 v2 : Verdict} {code : String}
    (hs1 : v1.status = .viol) (hmem : code ∈ v1.violations) (hnc2 : v2.status ≠ .conf) :
    (v1.and v2).status = .viol ∧ code ∈ (v1.and v2).violations := by
  refine ⟨?_, List.mem_append_left v2.violations hmem⟩
  rw [verdict_and_status, hs1]
  cases h2 : v2.status with
  | conf => exact absurd h2 hnc2
  | sat | viol | undet => rfl

private theorem verdict_and_viol_of_right {v1 v2 : Verdict} {code : String}
    (hs2 : v2.status = .viol) (hmem : code ∈ v2.violations) (hnc1 : v1.status ≠ .conf) :
    (v1.and v2).status = .viol ∧ code ∈ (v1.and v2).violations := by
  refine ⟨?_, List.mem_append_right v1.violations hmem⟩
  rw [verdict_and_status, hs2]
  cases h1 : v1.status with
  | conf => exact absurd h1 hnc1
  | sat | viol | undet => rfl

private theorem allOf_ne_conf : ∀ {vs : List Verdict},
    (∀ v ∈ vs, v.status ≠ .conf) → (Verdict.allOf vs).status ≠ .conf
  | [], _ => by simp [Verdict.allOf, Verdict.mkSat]
  | [v], h => h v (by simp)
  | v :: v2 :: rest, h => by
    simp only [Verdict.allOf, verdict_and_status]
    apply statusTag_and_ne_conf (h v (by simp))
    exact allOf_ne_conf (fun x hx => h x (by simp [hx]))

private theorem allOf_viol_of_mem : ∀ {vs : List Verdict} {v : Verdict} {code : String},
    v ∈ vs → v.status = .viol → code ∈ v.violations →
    (∀ u ∈ vs, u.status ≠ .conf) →
    (Verdict.allOf vs).status = .viol ∧ code ∈ (Verdict.allOf vs).violations
  | [], _, _, hmem, _, _, _ => by simp at hmem
  | [u], v, code, hmem, hv, hcode, _ => by
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact ⟨hv, hcode⟩
  | u :: u2 :: rest, v, code, hmem, hv, hcode, hnc => by
    simp only [Verdict.allOf]
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact verdict_and_viol_of_left hv hcode (allOf_ne_conf (fun x hx => hnc x (List.mem_cons_of_mem _ hx)))
    · have ih := allOf_viol_of_mem htail hv hcode (fun x hx => hnc x (List.mem_cons_of_mem _ hx))
      exact verdict_and_viol_of_right ih.1 ih.2 (hnc u (List.mem_cons_self ..))

private theorem requireFact_ne_conf (tb : TriBool) (v m : String) :
    (Verdict.requireFact tb v m).status ≠ .conf := by
  cases tb <;> simp [Verdict.requireFact, Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]

private theorem requireEvaluative_ne_conf (tb : TriBool) (v : String) (ot : OpenTextureReason) :
    (Verdict.requireEvaluative tb v ot).status ≠ .conf := by
  cases tb <;> simp [Verdict.requireEvaluative, Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]

private theorem deathPenalty_limbs_ne_conf (r : Articles2to4Reading) (inp : DeathPenaltyInput) :
    let vP13 : Verdict :=
      if inp.ratification.protocol13Ratified then
        Verdict.mkViol "P13-Art.1+Art.2:death_penalty_abolished_all_circumstances"
      else Verdict.mkSat
    let vP6 : Verdict :=
      if inp.ratification.protocol6Ratified then
        match inp.actCommittedInWarOrImminentThreat with
        | .no => Verdict.mkViol "P6-Art.1:death_penalty_abolished_for_non_wartime_acts"
        | .unknown => Verdict.mkMissing "P6-Art.2:act_committed_in_war_or_imminent_threat_fact"
        | .yes =>
          Verdict.allOf [
            Verdict.requireFact inp.wartimeStatutoryProvisionApplied
              "P6-Art.2:no_specific_wartime_statutory_provision"
              "P6-Art.2:wartime_statutory_provision_fact",
            Verdict.requireFact inp.ratification.warLawNotifiedToCoESecGen
              "P6-Art.2:wartime_law_not_communicated_to_secgen"
              "P6-Art.2:wartime_law_notification_fact"
          ]
      else Verdict.mkSat
    let vEvolutive : Verdict :=
      match r.deathPenaltyEvolution with
      | .livingInstrumentAbolition =>
        match inp.context with
        | .transferExposingToRealRiskOfDeathPenalty =>
          Verdict.mkViol "Art.3+AlSaadoon:transfer_exposing_to_real_risk_of_death_penalty_violates_art3"
        | _ =>
          Verdict.mkViol "Art.3+AlSaadoon:living_instrument_death_penalty_prohibited"
      | .strictProtocolBinding => Verdict.mkSat
    let vLaw : Verdict :=
      Verdict.requireFact inp.providedByLawAndCourtConviction
        "Art.2_1:death_penalty_not_provided_by_law_or_court"
        "Art.2_1:death_penalty_law_conviction_fact"
    let vOcalan : Verdict :=
      match inp.fairTrialCompliant with
      | .yes => Verdict.mkSat
      | .unknown => Verdict.mkMissing "Art.2_1+Art.3+Ocalan:fair_trial_fact"
      | .no =>
        (Verdict.mkViol "Art.2_1+Ocalan:death_penalty_after_unfair_trial_arbitrary_under_art2").and
          (match inp.genuineFearOfExecution with
          | .yes => Verdict.mkViol "Art.3+Ocalan:death_sentence_after_unfair_trial_inhuman_treatment"
          | .no => Verdict.mkSat
          | .unknown => Verdict.mkMissing "Art.3+Ocalan:genuine_fear_of_execution_fact")
    ∀ u ∈ [vP13, vP6, vEvolutive, vLaw, vOcalan], u.status ≠ .conf := by
  intro vP13 vP6 vEvolutive vLaw vOcalan u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · dsimp only [vP13]; cases inp.ratification.protocol13Ratified <;> simp [Verdict.mkViol, Verdict.mkSat]
  · dsimp only [vP6]
    cases inp.ratification.protocol6Ratified
    · simp [Verdict.mkSat]
    · simp only [↓reduceIte]
      cases inp.actCommittedInWarOrImminentThreat
      · apply allOf_ne_conf
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> apply requireFact_ne_conf
      · simp [Verdict.mkViol]
      · simp [Verdict.mkMissing, Verdict.mkUndet]
  · dsimp only [vEvolutive]
    cases r.deathPenaltyEvolution
    · simp [Verdict.mkSat]
    · cases inp.context <;> simp [Verdict.mkViol]
  · dsimp only [vLaw]; apply requireFact_ne_conf
  · dsimp only [vOcalan]
    cases inp.fairTrialCompliant
    · simp [Verdict.mkSat]
    · cases inp.genuineFearOfExecution <;>
        simp [Verdict.and, StatusTag.and, Verdict.mkViol, Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet]
    · simp [Verdict.mkMissing, Verdict.mkUndet]

theorem art2_protocol13_bars_death_penalty_all_circumstances
    (r : Articles2to4Reading) (inp : DeathPenaltyInput)
    (hctx : inp.context ≠ .noDeathPenalty)
    (hp13 : inp.ratification.protocol13Ratified = true) :
    (evalDeathPenaltyArt2 r inp).status = .viol ∧
    "P13-Art.1+Art.2:death_penalty_abolished_all_circumstances" ∈
      (evalDeathPenaltyArt2 r inp).violations := by
  have hnc := deathPenalty_limbs_ne_conf r inp
  cases h : inp.context with
  | noDeathPenalty => exact absurd h hctx
  | sentenceOrExecutionInPeacetime
  | sentenceOrExecutionInWartime
  | transferExposingToRealRiskOfDeathPenalty =>
    simp only [evalDeathPenaltyArt2, h]
    apply allOf_viol_of_mem (v := if inp.ratification.protocol13Ratified then
        Verdict.mkViol "P13-Art.1+Art.2:death_penalty_abolished_all_circumstances"
      else Verdict.mkSat)
    · simp
    · simp [hp13, Verdict.mkViol]
    · simp [hp13, Verdict.mkViol]
    · simpa only [h] using hnc

/-- Protocol No. 6 Art. 1 & Art. 2: if the underlying *act* was NOT committed in time of war
    or imminent threat of war, Protocol No. 6 bars the death penalty even if the sentence or
    execution occurs during wartime. -/
theorem art2_protocol6_bars_death_penalty_for_non_wartime_acts
    (r : Articles2to4Reading) (inp : DeathPenaltyInput)
    (hctx : inp.context ≠ .noDeathPenalty)
    (hp6 : inp.ratification.protocol6Ratified = true)
    (hact : inp.actCommittedInWarOrImminentThreat = .no) :
    (evalDeathPenaltyArt2 r inp).status = .viol ∧
    "P6-Art.1:death_penalty_abolished_for_non_wartime_acts" ∈
      (evalDeathPenaltyArt2 r inp).violations := by
  have hnc := deathPenalty_limbs_ne_conf r inp
  cases h : inp.context with
  | noDeathPenalty => exact absurd h hctx
  | sentenceOrExecutionInPeacetime
  | sentenceOrExecutionInWartime
  | transferExposingToRealRiskOfDeathPenalty =>
    simp only [evalDeathPenaltyArt2, h]
    apply allOf_viol_of_mem (v := if inp.ratification.protocol6Ratified then
        match inp.actCommittedInWarOrImminentThreat with
        | .no => Verdict.mkViol "P6-Art.1:death_penalty_abolished_for_non_wartime_acts"
        | .unknown => Verdict.mkMissing "P6-Art.2:act_committed_in_war_or_imminent_threat_fact"
        | .yes =>
          Verdict.allOf [
            Verdict.requireFact inp.wartimeStatutoryProvisionApplied
              "P6-Art.2:no_specific_wartime_statutory_provision"
              "P6-Art.2:wartime_statutory_provision_fact",
            Verdict.requireFact inp.ratification.warLawNotifiedToCoESecGen
              "P6-Art.2:wartime_law_not_communicated_to_secgen"
              "P6-Art.2:wartime_law_notification_fact"
          ]
      else Verdict.mkSat)
    · simp
    · simp [hp6, hact, Verdict.mkViol]
    · simp [hp6, hact, Verdict.mkViol]
    · simpa only [h] using hnc

/-- Protocol No. 6 Art. 2: even for wartime acts, missing CoE Secretary General communication
    violates P6 Art. 2 and its violation code is preserved across ALL 16 readings (never
    discarded under canonical reading). -/
theorem art2_protocol6_wartime_requires_secgen_notification
    (r : Articles2to4Reading) (inp : DeathPenaltyInput)
    (hctx : inp.context ≠ .noDeathPenalty)
    (hp6 : inp.ratification.protocol6Ratified = true)
    (hact : inp.actCommittedInWarOrImminentThreat = .yes)
    (hnoNotif : inp.ratification.warLawNotifiedToCoESecGen = .no) :
    (evalDeathPenaltyArt2 r inp).status = .viol ∧
    "P6-Art.2:wartime_law_not_communicated_to_secgen" ∈
      (evalDeathPenaltyArt2 r inp).violations := by
  have hnc := deathPenalty_limbs_ne_conf r inp
  cases h : inp.context with
  | noDeathPenalty => exact absurd h hctx
  | sentenceOrExecutionInPeacetime
  | sentenceOrExecutionInWartime
  | transferExposingToRealRiskOfDeathPenalty =>
    simp only [evalDeathPenaltyArt2, h]
    have hp6v :
        (Verdict.allOf [
          Verdict.requireFact inp.wartimeStatutoryProvisionApplied
            "P6-Art.2:no_specific_wartime_statutory_provision"
            "P6-Art.2:wartime_statutory_provision_fact",
          Verdict.requireFact inp.ratification.warLawNotifiedToCoESecGen
            "P6-Art.2:wartime_law_not_communicated_to_secgen"
            "P6-Art.2:wartime_law_notification_fact"
        ]).status = .viol ∧
        "P6-Art.2:wartime_law_not_communicated_to_secgen" ∈
        (Verdict.allOf [
          Verdict.requireFact inp.wartimeStatutoryProvisionApplied
            "P6-Art.2:no_specific_wartime_statutory_provision"
            "P6-Art.2:wartime_statutory_provision_fact",
          Verdict.requireFact inp.ratification.warLawNotifiedToCoESecGen
            "P6-Art.2:wartime_law_not_communicated_to_secgen"
            "P6-Art.2:wartime_law_notification_fact"
        ]).violations := by
      apply allOf_viol_of_mem (v := Verdict.requireFact inp.ratification.warLawNotifiedToCoESecGen
          "P6-Art.2:wartime_law_not_communicated_to_secgen"
          "P6-Art.2:wartime_law_notification_fact")
      · simp
      · simp [hnoNotif, Verdict.requireFact, Verdict.mkViol]
      · simp [hnoNotif, Verdict.requireFact, Verdict.mkViol]
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> apply requireFact_ne_conf
    apply allOf_viol_of_mem (v := if inp.ratification.protocol6Ratified then
        match inp.actCommittedInWarOrImminentThreat with
        | .no => Verdict.mkViol "P6-Art.1:death_penalty_abolished_for_non_wartime_acts"
        | .unknown => Verdict.mkMissing "P6-Art.2:act_committed_in_war_or_imminent_threat_fact"
        | .yes =>
          Verdict.allOf [
            Verdict.requireFact inp.wartimeStatutoryProvisionApplied
              "P6-Art.2:no_specific_wartime_statutory_provision"
              "P6-Art.2:wartime_statutory_provision_fact",
            Verdict.requireFact inp.ratification.warLawNotifiedToCoESecGen
              "P6-Art.2:wartime_law_not_communicated_to_secgen"
              "P6-Art.2:wartime_law_notification_fact"
          ]
      else Verdict.mkSat)
    · simp
    · simp only [hp6, ↓reduceIte, hact]; exact hp6v.1
    · simp only [hp6, ↓reduceIte, hact]; exact hp6v.2
    · simpa only [h] using hnc

/-- Protocol No. 6 Art. 2: even for wartime acts, lack of a specific wartime statutory
    provision violates P6 Art. 2 across all 16 readings. -/
theorem art2_protocol6_wartime_requires_specific_statute
    (r : Articles2to4Reading) (inp : DeathPenaltyInput)
    (hctx : inp.context ≠ .noDeathPenalty)
    (hp6 : inp.ratification.protocol6Ratified = true)
    (hact : inp.actCommittedInWarOrImminentThreat = .yes)
    (hnoStat : inp.wartimeStatutoryProvisionApplied = .no) :
    (evalDeathPenaltyArt2 r inp).status = .viol ∧
    "P6-Art.2:no_specific_wartime_statutory_provision" ∈
      (evalDeathPenaltyArt2 r inp).violations := by
  have hnc := deathPenalty_limbs_ne_conf r inp
  cases h : inp.context with
  | noDeathPenalty => exact absurd h hctx
  | sentenceOrExecutionInPeacetime
  | sentenceOrExecutionInWartime
  | transferExposingToRealRiskOfDeathPenalty =>
    simp only [evalDeathPenaltyArt2, h]
    have hp6v :
        (Verdict.allOf [
          Verdict.requireFact inp.wartimeStatutoryProvisionApplied
            "P6-Art.2:no_specific_wartime_statutory_provision"
            "P6-Art.2:wartime_statutory_provision_fact",
          Verdict.requireFact inp.ratification.warLawNotifiedToCoESecGen
            "P6-Art.2:wartime_law_not_communicated_to_secgen"
            "P6-Art.2:wartime_law_notification_fact"
        ]).status = .viol ∧
        "P6-Art.2:no_specific_wartime_statutory_provision" ∈
        (Verdict.allOf [
          Verdict.requireFact inp.wartimeStatutoryProvisionApplied
            "P6-Art.2:no_specific_wartime_statutory_provision"
            "P6-Art.2:wartime_statutory_provision_fact",
          Verdict.requireFact inp.ratification.warLawNotifiedToCoESecGen
            "P6-Art.2:wartime_law_not_communicated_to_secgen"
            "P6-Art.2:wartime_law_notification_fact"
        ]).violations := by
      apply allOf_viol_of_mem (v := Verdict.requireFact inp.wartimeStatutoryProvisionApplied
          "P6-Art.2:no_specific_wartime_statutory_provision"
          "P6-Art.2:wartime_statutory_provision_fact")
      · simp
      · simp [hnoStat, Verdict.requireFact, Verdict.mkViol]
      · simp [hnoStat, Verdict.requireFact, Verdict.mkViol]
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> apply requireFact_ne_conf
    apply allOf_viol_of_mem (v := if inp.ratification.protocol6Ratified then
        match inp.actCommittedInWarOrImminentThreat with
        | .no => Verdict.mkViol "P6-Art.1:death_penalty_abolished_for_non_wartime_acts"
        | .unknown => Verdict.mkMissing "P6-Art.2:act_committed_in_war_or_imminent_threat_fact"
        | .yes =>
          Verdict.allOf [
            Verdict.requireFact inp.wartimeStatutoryProvisionApplied
              "P6-Art.2:no_specific_wartime_statutory_provision"
              "P6-Art.2:wartime_statutory_provision_fact",
            Verdict.requireFact inp.ratification.warLawNotifiedToCoESecGen
              "P6-Art.2:wartime_law_not_communicated_to_secgen"
              "P6-Art.2:wartime_law_notification_fact"
          ]
      else Verdict.mkSat)
    · simp
    · simp only [hp6, ↓reduceIte, hact]; exact hp6v.1
    · simp only [hp6, ↓reduceIte, hact]; exact hp6v.2
    · simpa only [h] using hnc

/-- Positive contrast theorem for Protocol No. 6 Art. 2: when a State has ratified P6 (but not P13),
    the act was committed in war/imminent threat of war, a specific wartime statute was applied,
    the statute was communicated to the CoE Secretary General, and law/fair-trial requirements are
    satisfied, strict protocol binding yields `.sat`. -/
theorem art2_protocol6_wartime_statute_and_notification_sat_under_strict_binding :
    let compliantP6Wartime : DeathPenaltyInput :=
      { context := .sentenceOrExecutionInWartime
        actCommittedInWarOrImminentThreat := .yes
        wartimeStatutoryProvisionApplied := .yes
        ratification := ⟨true, false, .yes⟩
        providedByLawAndCourtConviction := .yes
        fairTrialCompliant := .yes
        genuineFearOfExecution := .yes
        art15DerogationInvoked := false }
    (evalDeathPenaltyArt2 strictTextualReading compliantP6Wartime).status = .sat ∧
    (evalDeathPenaltyArt2 canonicalStrasbourgReading compliantP6Wartime).status = .viol ∧
    "Art.3+AlSaadoon:living_instrument_death_penalty_prohibited" ∈
      (evalDeathPenaltyArt2 canonicalStrasbourgReading compliantP6Wartime).violations := by
  decide

/-- *Öcalan v. Turkey* [GC] (2005) §§ 165–175: imposing a death sentence following an unfair
    trial creating genuine fear of execution ALWAYS violates **Article 3** (inhuman treatment),
    across all 16 readings, without needing to decide general Art. 2 abolition. -/
theorem art3_ocalan_unfair_trial_death_sentence_always_violates
    (r : Articles2to4Reading) (inp : DeathPenaltyInput)
    (hctx : inp.context ≠ .noDeathPenalty)
    (hunfair : inp.fairTrialCompliant = .no)
    (hfear : inp.genuineFearOfExecution = .yes) :
    (evalDeathPenaltyArt2 r inp).status = .viol ∧
    "Art.3+Ocalan:death_sentence_after_unfair_trial_inhuman_treatment" ∈
      (evalDeathPenaltyArt2 r inp).violations := by
  have hnc := deathPenalty_limbs_ne_conf r inp
  cases h : inp.context with
  | noDeathPenalty => exact absurd h hctx
  | sentenceOrExecutionInPeacetime
  | sentenceOrExecutionInWartime
  | transferExposingToRealRiskOfDeathPenalty =>
    simp only [evalDeathPenaltyArt2, h]
    apply allOf_viol_of_mem (v := match inp.fairTrialCompliant with
        | .yes => Verdict.mkSat
        | .unknown => Verdict.mkMissing "Art.2_1+Art.3+Ocalan:fair_trial_fact"
        | .no =>
          (Verdict.mkViol "Art.2_1+Ocalan:death_penalty_after_unfair_trial_arbitrary_under_art2").and
            (match inp.genuineFearOfExecution with
            | .yes => Verdict.mkViol "Art.3+Ocalan:death_sentence_after_unfair_trial_inhuman_treatment"
            | .no => Verdict.mkSat
            | .unknown => Verdict.mkMissing "Art.3+Ocalan:genuine_fear_of_execution_fact"))
    · simp
    · simp [hunfair, hfear, Verdict.and, StatusTag.and, Verdict.mkViol]
    · simp [hunfair, hfear, Verdict.and, Verdict.mkViol]
    · simpa only [h] using hnc

/-- Positive contrast theorem for *Öcalan* [GC] §§ 165–175: under `strictTextualReading`
    (before P6/P13 ratification), an unfair trial creating genuine fear of execution triggers
    the *Öcalan* Art. 3 violation, whereas a fair trial with lawful court conviction yields `.sat`. -/
theorem art3_ocalan_fair_trial_positive_contrast_under_strict_binding :
    let ocalanUnfair : DeathPenaltyInput :=
      { context := .sentenceOrExecutionInPeacetime
        actCommittedInWarOrImminentThreat := .no
        wartimeStatutoryProvisionApplied := .no
        ratification := ⟨false, false, .no⟩
        providedByLawAndCourtConviction := .yes
        fairTrialCompliant := .no
        genuineFearOfExecution := .yes }
    let fairTrialContrast : DeathPenaltyInput :=
      { ocalanUnfair with fairTrialCompliant := .yes }
    (evalDeathPenaltyArt2 strictTextualReading ocalanUnfair).status = .viol ∧
    "Art.3+Ocalan:death_sentence_after_unfair_trial_inhuman_treatment" ∈
      (evalDeathPenaltyArt2 strictTextualReading ocalanUnfair).violations ∧
    (evalDeathPenaltyArt2 strictTextualReading fairTrialContrast).status = .sat := by
  decide

/-- Reason preservation under canonical reading: independent P13, P6 notification, domestic
    legal basis, *Öcalan* Art. 3, and *Al-Saadoon* Art. 3 violation codes are ALL accumulated
    without discarding any independent breach. -/
theorem art2_death_penalty_accumulates_all_independent_violations :
    let multiBreach : DeathPenaltyInput :=
      { context := .sentenceOrExecutionInWartime
        actCommittedInWarOrImminentThreat := .yes
        wartimeStatutoryProvisionApplied := .no
        ratification := ⟨true, true, .no⟩
        providedByLawAndCourtConviction := .no
        fairTrialCompliant := .no
        genuineFearOfExecution := .yes }
    let v := evalDeathPenaltyArt2 canonicalStrasbourgReading multiBreach
    v.status = .viol ∧
    "P13-Art.1+Art.2:death_penalty_abolished_all_circumstances" ∈ v.violations ∧
    "P6-Art.2:no_specific_wartime_statutory_provision" ∈ v.violations ∧
    "P6-Art.2:wartime_law_not_communicated_to_secgen" ∈ v.violations ∧
    "Art.3+AlSaadoon:living_instrument_death_penalty_prohibited" ∈ v.violations ∧
    "Art.2_1:death_penalty_not_provided_by_law_or_court" ∈ v.violations ∧
    "Art.3+Ocalan:death_sentence_after_unfair_trial_inhuman_treatment" ∈ v.violations := by
  decide

/-- Landmark case: *Al-Saadoon and Mufdhi v. the United Kingdom* (2010) §§ 115–145 —
    transfer by the UK (a State Party to Protocol No. 13) of detainees in Iraq exposing them
    to the death penalty violated **Article 3** (the Court held that no separate issue arose
    under Article 2 and Protocol No. 13 Art. 1). Under both readings, a P13 State Party is in
    `.viol`, whereas a non-P6/non-P13 State diverges between `canonicalStrasbourgReading`
    (`.viol` via *Al-Saadoon* Art. 3 living-instrument consensus) and `strictTextualReading`
    (`.sat` when law and fair-trial requirements hold). -/
theorem art2_al_saadoon_landmark_and_reading_divergence :
    let ukRatifiedP13 : DeathPenaltyInput :=
      { context := .transferExposingToRealRiskOfDeathPenalty
        actCommittedInWarOrImminentThreat := .no
        wartimeStatutoryProvisionApplied := .no
        ratification := ⟨true, true, .no⟩
        providedByLawAndCourtConviction := .yes
        fairTrialCompliant := .yes
        genuineFearOfExecution := .yes
        art15DerogationInvoked := false }
    let unratifiedState : DeathPenaltyInput :=
      { context := .transferExposingToRealRiskOfDeathPenalty
        actCommittedInWarOrImminentThreat := .no
        wartimeStatutoryProvisionApplied := .no
        ratification := ⟨false, false, .no⟩
        providedByLawAndCourtConviction := .yes
        fairTrialCompliant := .yes
        genuineFearOfExecution := .yes
        art15DerogationInvoked := false }
    (evalDeathPenaltyArt2 canonicalStrasbourgReading ukRatifiedP13).status = .viol ∧
    "Art.3+AlSaadoon:transfer_exposing_to_real_risk_of_death_penalty_violates_art3" ∈
      (evalDeathPenaltyArt2 canonicalStrasbourgReading ukRatifiedP13).violations ∧
    (evalDeathPenaltyArt2 strictTextualReading ukRatifiedP13).status = .viol ∧
    "P13-Art.1+Art.2:death_penalty_abolished_all_circumstances" ∈
      (evalDeathPenaltyArt2 strictTextualReading ukRatifiedP13).violations ∧
    (evalDeathPenaltyArt2 canonicalStrasbourgReading unratifiedState).status = .viol ∧
    (evalDeathPenaltyArt2 strictTextualReading unratifiedState).status = .sat := by
  decide

theorem art2_death_penalty_no_penalty_is_sat
    (r : Articles2to4Reading) (inp : DeathPenaltyInput)
    (hctx : inp.context = .noDeathPenalty) :
    (evalDeathPenaltyArt2 r inp).status = .sat := by
  simp [evalDeathPenaltyArt2, hctx, Verdict.mkSat]

/-! #### 5.3. Article 2 — Use of Force Closed List, Art. 15 § 2, *McCann*, *Osman*, Procedural Duty -/

theorem art2_2_closed_list_exact_membership (p : Art2ForcePurpose) :
    p.inClosedList = true ↔
      p = .defenceFromUnlawfulViolence_2_2_a ∨
      p = .lawfulArrestOrPreventEscape_2_2_b ∨
      p = .quellingRiotOrInsurrection_2_2_c := by
  cases p <;> simp [Art2ForcePurpose.inClosedList]

/-- Universal treaty invariant: ANY factually established purpose outside the exhaustive
    closed list of Art. 2 § 2(a)-(c) (outside Art. 15 § 2 lawful acts of war) ALWAYS violates
    Article 2 across ALL 16 readings, with `"Art.2_2:purpose_outside_exhaustive_closed_list"`
    recorded in `violations`. -/
theorem art2_2_force_outside_closed_list_always_violates
    (r : Articles2to4Reading) (inp : Art2UseOfForceInput)
    (hf : inp.potentiallyLethalStateForce = .yes)
    (hnoWar : inp.lawfulActOfWarArt15_2 = .no)
    (hpEst : inp.purposeFactuallyEstablished = .yes)
    (hout : inp.purpose.inClosedList = false) :
    (evalArt2UseOfForce r inp).status = .viol ∧
    "Art.2_2:purpose_outside_exhaustive_closed_list" ∈
      (evalArt2UseOfForce r inp).violations := by
  rcases r with ⟨dp, uf, sv, tr⟩
  rcases inp with ⟨force, war, purp, pEst, law, nec, plan⟩
  simp only at hf hnoWar hpEst hout
  subst hf; subst hnoWar; subst hpEst
  cases law <;> cases nec <;> cases uf <;> cases plan <;>
    simp [evalArt2UseOfForce, hout, Verdict.allOf, Verdict.and, Verdict.requireFact,
      Verdict.requireEvaluative, Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing,
      Verdict.mkOpenTexture, Verdict.mkUndet, StatusTag.and]

/-- Unproven purpose guard: when `purposeFactuallyEstablished = .unknown`, `evalArt2UseOfForce`
    NEVER emits `.viol` solely from an unproven `Art2ForcePurpose` tag (even an outside-list
    tag); when other prongs hold, it emits `.undet` with `.missingFact "Art.2_2:purpose_fact"`. -/
theorem art2_2_unproven_purpose_yields_missingFact_not_viol
    (r : Articles2to4Reading) (inp : Art2UseOfForceInput)
    (hf : inp.potentiallyLethalStateForce = .yes)
    (hnoWar : inp.lawfulActOfWarArt15_2 = .no)
    (hpUnk : inp.purposeFactuallyEstablished = .unknown)
    (hlaw : inp.actionLawfullyTaken = .yes)
    (hnec : inp.absolutelyNecessary = .yes)
    (hplan : inp.operationProperlyPlannedAndControlled = .yes) :
    (evalArt2UseOfForce r inp).status = .undet ∧
    UncertaintyItem.missingFact "Art.2_2:purpose_fact" ∈
      (evalArt2UseOfForce r inp).uncertain := by
  rcases r with ⟨dp, uf, sv, tr⟩
  cases uf <;>
    simp [evalArt2UseOfForce, hf, hnoWar, hpUnk, hlaw, hnec, hplan,
      Verdict.requireFact, Verdict.requireEvaluative, Verdict.allOf, Verdict.and,
      Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet, StatusTag.and]

/-- Art. 15 § 2 narrow wartime exclusion: deaths resulting from lawful acts of war under a
    valid Art. 15 derogation are excluded from ordinary Art. 2 § 2 liability, and unknown
    wartime status yields `.missingFact`. -/
theorem art2_2_lawful_act_of_war_art15_2_guard
    (r : Articles2to4Reading) (inp : Art2UseOfForceInput)
    (hf : inp.potentiallyLethalStateForce = .yes) :
    (inp.lawfulActOfWarArt15_2 = .yes → (evalArt2UseOfForce r inp).status = .sat) ∧
    (inp.lawfulActOfWarArt15_2 = .unknown →
      (evalArt2UseOfForce r inp).status = .undet ∧
      UncertaintyItem.missingFact "Art.2+Art.15_2:lawful_act_of_war_fact" ∈
        (evalArt2UseOfForce r inp).uncertain) := by
  constructor
  · intro hwar
    simp [evalArt2UseOfForce, hf, hwar, Verdict.mkSat]
  · intro hunk
    simp [evalArt2UseOfForce, hf, hunk, Verdict.mkMissing, Verdict.mkUndet]

theorem art2_2_property_protection_never_justifies_lethal_force
    (r : Articles2to4Reading) (inp : Art2UseOfForceInput)
    (hf : inp.potentiallyLethalStateForce = .yes)
    (hnoWar : inp.lawfulActOfWarArt15_2 = .no)
    (hpEst : inp.purposeFactuallyEstablished = .yes)
    (hprop : inp.purpose = .propertyProtectionOnly) :
    (evalArt2UseOfForce r inp).status = .viol :=
  (art2_2_force_outside_closed_list_always_violates r inp hf hnoWar hpEst
    (by simp [hprop, Art2ForcePurpose.inClosedList])).1

theorem art2_2_exceeding_absolute_necessity_always_violates
    (r : Articles2to4Reading) (inp : Art2UseOfForceInput)
    (hf : inp.potentiallyLethalStateForce = .yes)
    (hnoWar : inp.lawfulActOfWarArt15_2 = .no)
    (hnec : inp.absolutelyNecessary = .no) :
    (evalArt2UseOfForce r inp).status = .viol ∧
    "Art.2_2:force_exceeds_absolute_necessity" ∈
      (evalArt2UseOfForce r inp).violations := by
  simp only [evalArt2UseOfForce, hf, hnoWar]
  apply allOf_viol_of_mem (v := Verdict.requireEvaluative inp.absolutelyNecessary
      "Art.2_2:force_exceeds_absolute_necessity" .absoluteNecessityArt2_2)
  · simp
  · simp [hnec, Verdict.requireEvaluative, Verdict.mkViol]
  · simp [hnec, Verdict.requireEvaluative, Verdict.mkViol]
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · cases inp.purposeFactuallyEstablished
      · cases inp.purpose.inClosedList <;> simp [Verdict.mkSat, Verdict.mkViol]
      · simp [Verdict.mkViol]
      · simp [Verdict.mkMissing, Verdict.mkUndet]
    · apply requireFact_ne_conf
    · apply requireEvaluative_ne_conf
    · cases r.useOfForceControlScope
      · simp [Verdict.mkSat]
      · apply requireEvaluative_ne_conf

theorem art2_2_unknown_absolute_necessity_yields_openTexture
    (r : Articles2to4Reading) (inp : Art2UseOfForceInput)
    (hf : inp.potentiallyLethalStateForce = .yes)
    (hnoWar : inp.lawfulActOfWarArt15_2 = .no)
    (hin : inp.purpose.inClosedList = true)
    (hpEst : inp.purposeFactuallyEstablished = .yes)
    (hlaw : inp.actionLawfullyTaken = .yes)
    (hnec : inp.absolutelyNecessary = .unknown)
    (hplan : inp.operationProperlyPlannedAndControlled = .yes) :
    (evalArt2UseOfForce r inp).status = .undet ∧
    UncertaintyItem.openTexture .absoluteNecessityArt2_2 ∈
      (evalArt2UseOfForce r inp).uncertain := by
  rcases r with ⟨dp, uf, sv, tr⟩
  cases uf <;>
    simp [evalArt2UseOfForce, hf, hnoWar, hin, hpEst, hlaw, hnec, hplan,
      Verdict.requireFact, Verdict.requireEvaluative, Verdict.allOf, Verdict.and,
      Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet, StatusTag.and]

/-- Distinct *McCann* planning open texture: unknown operational planning/control emits
    `.openTexture (.custom "art2_mccann_planning_control")`, distinct from `.absoluteNecessityArt2_2`. -/
theorem art2_mccann_unknown_planning_yields_distinct_openTexture
    (inp : Art2UseOfForceInput)
    (hf : inp.potentiallyLethalStateForce = .yes)
    (hnoWar : inp.lawfulActOfWarArt15_2 = .no)
    (hin : inp.purpose.inClosedList = true)
    (hpEst : inp.purposeFactuallyEstablished = .yes)
    (hlaw : inp.actionLawfullyTaken = .yes)
    (hnec : inp.absolutelyNecessary = .yes)
    (hplan : inp.operationProperlyPlannedAndControlled = .unknown) :
    (evalArt2UseOfForce canonicalStrasbourgReading inp).status = .undet ∧
    UncertaintyItem.openTexture (.custom "art2_mccann_planning_control") ∈
      (evalArt2UseOfForce canonicalStrasbourgReading inp).uncertain ∧
    UncertaintyItem.openTexture .absoluteNecessityArt2_2 ∉
      (evalArt2UseOfForce canonicalStrasbourgReading inp).uncertain := by
  simp [evalArt2UseOfForce, canonicalStrasbourgReading, hf, hnoWar, hin, hpEst, hlaw, hnec, hplan,
    Verdict.requireFact, Verdict.requireEvaluative, Verdict.allOf, Verdict.and,
    Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet, StatusTag.and]

/-- Landmark Grand Chamber case: *McCann and Others v. the United Kingdom* [GC] (1995) —
    even where SAS soldiers acted on an honest belief in defence from unlawful violence
    (Art. 2 § 2(a)), defective operational planning and command control yields `.viol` under
    the canonical Strasbourg reading (diverging from `immediateActionOnly`). -/
theorem art2_mccann_v_uk_planning_control_failure :
    let mccann : Art2UseOfForceInput :=
      { potentiallyLethalStateForce := .yes
        lawfulActOfWarArt15_2 := .no
        purpose := .defenceFromUnlawfulViolence_2_2_a
        purposeFactuallyEstablished := .yes
        actionLawfullyTaken := .yes
        absolutelyNecessary := .yes
        operationProperlyPlannedAndControlled := .no }
    (evalArt2UseOfForce canonicalStrasbourgReading mccann).status = .viol ∧
    "Art.2+McCann:defective_planning_and_control" ∈
      (evalArt2UseOfForce canonicalStrasbourgReading mccann).violations ∧
    (evalArt2UseOfForce strictTextualReading mccann).status = .sat := by
  decide

/-- Landmark Grand Chamber case: *Osman v. the United Kingdom* [GC] (1998) —
    no Art. 2 operational violation because authorities neither knew nor ought to have known
    of a real and immediate risk to life at the decisive moment. -/
theorem art2_osman_v_uk_no_constructive_knowledge_is_sat :
    let osmanFacts : OsmanOperationalInput :=
      { realAndImmediateRiskToLife := .yes
        authoritiesKnewOrOughtToHaveKnown := .no
        reasonableMeasuresTaken := .no
        imposesDisproportionateBurden := .no }
    (evalArt2OsmanPreventiveDuty osmanFacts).status = .sat := by
  decide

/-- *Osman* short-circuit: if authorities DID take reasonable measures within their powers,
    `evalArt2OsmanPreventiveDuty` returns `.sat` even when constructive knowledge or risk is
    `.unknown` (never emits spurious `.undet`). -/
theorem art2_osman_reasonable_measures_taken_short_circuits_to_sat
    (inp : OsmanOperationalInput)
    (hmeas : inp.reasonableMeasuresTaken = .yes) :
    (evalArt2OsmanPreventiveDuty inp).status = .sat := by
  simp [evalArt2OsmanPreventiveDuty, hmeas, Verdict.mkSat]

theorem art2_osman_known_immediate_risk_failure_violates
    (inp : OsmanOperationalInput)
    (hr : inp.realAndImmediateRiskToLife = .yes)
    (hk : inp.authoritiesKnewOrOughtToHaveKnown = .yes)
    (hm : inp.reasonableMeasuresTaken = .no)
    (hb : inp.imposesDisproportionateBurden = .no) :
    (evalArt2OsmanPreventiveDuty inp).status = .viol ∧
    "Art.2+Osman:failure_operational_preventive_duty" ∈
      (evalArt2OsmanPreventiveDuty inp).violations := by
  simp [evalArt2OsmanPreventiveDuty, hr, hk, hm, hb, Verdict.mkViol]

/-- Landmark Grand Chamber case: *Makaratzis v. Greece* [GC] (2004) — potentially lethal
    state force triggers the Art. 2 procedural investigation duty even when the victim survives. -/
theorem art2_makaratzis_survivor_potentially_lethal_force_triggers_investigation :
    let makaratzis : Art2ProceduralInput :=
      { suspiciousOrStateAttributedDeath := .no
        potentiallyLethalForceOrLifeThreateningIncidentVictimSurvived := .yes
        officialExOfficioInitiation := .satisfied
        independentAndImpartial := .satisfied
        effectiveAndAdequate := .seriousFailureOrAbsent
        promptAndReasonablyExpeditious := .satisfied
        accessibleToNextOfKinAndPublicScrutiny := .satisfied
        holisticOverallAdequacyMet := .no }
    (evalArt2ProceduralInvestigation makaratzis).status = .viol ∧
    "Art.2_proc:investigation_ineffective" ∈
      (evalArt2ProceduralInvestigation makaratzis).violations := by
  decide

/-- *Mustafa Tunç and Fecire Tunç v. Turkey* [GC] § 225: a minor isolated shortcoming does
    not mechanically trigger `.viol` without holistic assessment — when `holisticOverallAdequacyMet`
    is `.unknown`, it emits `.openTexture (.custom "art2_investigation_holistic_adequacy")`;
    when `.yes`, the investigation satisfies Art. 2 overall (`.sat`); when `.no`, `.viol`. -/
theorem art2_mustafa_tunc_minor_shortcoming_holistic_assessment :
    let base : Art2ProceduralInput :=
      { suspiciousOrStateAttributedDeath := .yes
        potentiallyLethalForceOrLifeThreateningIncidentVictimSurvived := .no
        officialExOfficioInitiation := .satisfied
        independentAndImpartial := .satisfied
        effectiveAndAdequate := .satisfied
        promptAndReasonablyExpeditious := .minorIsolatedShortcoming
        accessibleToNextOfKinAndPublicScrutiny := .satisfied
        holisticOverallAdequacyMet := .unknown }
    let vUnk := evalArt2ProceduralInvestigation base
    let vSat := evalArt2ProceduralInvestigation { base with holisticOverallAdequacyMet := .yes }
    let vViol := evalArt2ProceduralInvestigation { base with holisticOverallAdequacyMet := .no }
    vUnk.status = .undet ∧
    UncertaintyItem.openTexture (.custom "art2_investigation_holistic_adequacy") ∈ vUnk.uncertain ∧
    vSat.status = .sat ∧
    vViol.status = .viol ∧
    "Art.2_proc+MustafaTunc:investigation_inadequate_overall" ∈ vViol.violations := by
  decide

theorem art2_procedural_serious_lack_of_independence_violates
    (inp : Art2ProceduralInput)
    (htrig : inp.suspiciousOrStateAttributedDeath = .yes ∨
             inp.potentiallyLethalForceOrLifeThreateningIncidentVictimSurvived = .yes)
    (hi : inp.independentAndImpartial = .seriousFailureOrAbsent) :
    (evalArt2ProceduralInvestigation inp).status = .viol ∧
    "Art.2_proc:investigation_lacks_independence" ∈
      (evalArt2ProceduralInvestigation inp).violations := by
  rcases inp with ⟨d, surv, init, ind, eff, pr, acc, hol⟩
  simp only at htrig hi
  subst hi
  have htr : d.or surv = .yes := by
    rcases htrig with h | h <;> simp [h, TriBool.or]
    · cases d <;> rfl
  simp only [evalArt2ProceduralInvestigation, htr]
  cases init <;> cases eff <;> cases pr <;> cases acc <;> cases hol <;>
    exact ⟨rfl, by simp [evalInvestigationCriterion, Verdict.allOf, Verdict.and,
      Verdict.requireEvaluative, Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing,
      Verdict.mkOpenTexture, Verdict.mkUndet]⟩

theorem art2_procedural_all_five_prongs_satisfied_is_sat
    (inp : Art2ProceduralInput)
    (hd : inp.suspiciousOrStateAttributedDeath = .yes)
    (h1 : inp.officialExOfficioInitiation = .satisfied)
    (h2 : inp.independentAndImpartial = .satisfied)
    (h3 : inp.effectiveAndAdequate = .satisfied)
    (h4 : inp.promptAndReasonablyExpeditious = .satisfied)
    (h5 : inp.accessibleToNextOfKinAndPublicScrutiny = .satisfied) :
    (evalArt2ProceduralInvestigation inp).status = .sat := by
  simp [evalArt2ProceduralInvestigation, evalInvestigationCriterion, hd, TriBool.or,
    h1, h2, h3, h4, h5, Verdict.allOf, Verdict.and, Verdict.mkSat, StatusTag.and]

/-! #### 5.4. Article 3 — Absolute Prohibition, *Bouyid*, Non-Refoulement, Grand Chamber Cases -/

/-- Universal absolute invariant: state-attributed torture ALWAYS violates Article 3
    across ALL 16 readings, regardless of national security, counter-terrorism / ticking-bomb
    urgency, applicant dangerousness, Art. 15 emergency, or proportionality balancing. -/
theorem art3_torture_absolutely_prohibited_all_readings
    (r : Articles2to4Reading) (inp : Art3SubstantiveInput)
    (ht : inp.treatmentClass = .torture)
    (ha : inp.stateAttribution = .yes) :
    (evalArt3Substantive r inp).status = .viol ∧
    "Art.3:prohibition_of_torture_violated" ∈
      (evalArt3Substantive r inp).violations := by
  rcases r with ⟨dp, uf, sv, tr⟩
  rcases inp with ⟨tc, sa, pd, ctrl, force, ns, ct, dg, em, pr⟩
  simp only at ht ha
  subst ht; subst ha
  cases sv <;> cases ctrl <;> cases force <;>
    simp [evalArt3Substantive, TriBool.or, TriBool.and, Art3TreatmentClass.reachesThreshold,
      Art3TreatmentClass.violationCode, Verdict.mkViol]

theorem art3_inhuman_and_degrading_absolutely_prohibited
    (r : Articles2to4Reading) (inp : Art3SubstantiveInput)
    (ht : inp.treatmentClass = .inhumanTreatmentOrPunishment ∨
          inp.treatmentClass = .degradingTreatmentOrPunishment)
    (ha : inp.stateAttribution = .yes) :
    (evalArt3Substantive r inp).status = .viol := by
  rcases r with ⟨dp, uf, sv, tr⟩
  rcases inp with ⟨tc, sa, pd, ctrl, force, ns, ct, dg, em, pr⟩
  simp only at ht ha
  subst ha
  rcases ht with h | h <;> subst h <;> cases sv <;> cases ctrl <;> cases force <;>
    simp [evalArt3Substantive, TriBool.or, TriBool.and, Art3TreatmentClass.reachesThreshold,
      Verdict.mkViol]

/-- Strict non-balancing invariance theorem: modifying ANY combination of national security,
    counter-terrorism, dangerousness, Art. 15 emergency, or proportionality pleas produces
    the EXACT same `Verdict` under `evalArt3Substantive`. -/
theorem art3_substantive_strictly_invariant_to_all_state_pleas
    (r : Articles2to4Reading) (inp : Art3SubstantiveInput)
    (ns ct dg em pr : Bool) :
    evalArt3Substantive r
      { inp with
        nationalSecurityPleaded := ns
        counterTerrorismOrTickingBombPleaded := ct
        applicantDangerousnessOrSeriousCrime := dg
        publicEmergencyArt15Pleaded := em
        proportionalityBalancingPleaded := pr } =
    evalArt3Substantive r inp := by
  rfl

/-- *Bouyid v. Belgium* [GC] (2015) §§ 100–101: unnecessary physical force by state agents
    during custody OR police encounters/control ALWAYS violates Art. 3 under
    `canonicalStrasbourgReading` (`strictCustodyAndDignity`), EVEN WHEN `treatmentClass` is
    `.belowMinimumSeverity` (can NEVER be bypassed by `belowMinimumSeverity`). -/
theorem art3_bouyid_below_minimum_severity_still_violates
    (inp : Art3SubstantiveInput)
    (hclass : inp.treatmentClass = .belowMinimumSeverity)
    (hattr : inp.stateAttribution = .yes)
    (hctrl : inp.inStateCustodyOrPoliceControl = .yes)
    (hforce : inp.unnecessaryPhysicalForceByStateAgent = .yes) :
    (evalArt3Substantive canonicalStrasbourgReading inp).status = .viol ∧
    "Art.3+Bouyid:unnecessary_police_or_custody_force_degrading" ∈
      (evalArt3Substantive canonicalStrasbourgReading inp).violations := by
  simp [evalArt3Substantive, canonicalStrasbourgReading, hclass, hattr, hctrl, hforce,
    TriBool.or, TriBool.and, Art3TreatmentClass.reachesThreshold, Verdict.mkViol]

/-- Universal *Bouyid* [GC] §§ 100–101 theorem: under `strictCustodyAndDignity`, unnecessary
    state physical force during custody or police control violates Art. 3 regardless of
    `treatmentClass`. -/
theorem art3_bouyid_unnecessary_police_or_custody_force_violates_any_class
    (r : Articles2to4Reading) (inp : Art3SubstantiveInput)
    (hstrict : r.severityAndVulnerability = .strictCustodyAndDignity)
    (hattr : inp.stateAttribution = .yes)
    (hctrl : inp.inStateCustodyOrPoliceControl = .yes)
    (hforce : inp.unnecessaryPhysicalForceByStateAgent = .yes) :
    (evalArt3Substantive r inp).status = .viol ∧
    "Art.3+Bouyid:unnecessary_police_or_custody_force_degrading" ∈
      (evalArt3Substantive r inp).violations := by
  cases htc : inp.treatmentClass <;>
    simp [evalArt3Substantive, hstrict, hattr, hctrl, hforce, htc,
      TriBool.or, TriBool.and, Art3TreatmentClass.reachesThreshold, Verdict.mkViol]

/-- Uncertainty hygiene (Art. 3 substantive):
    (1) When `stateAttribution = .no` AND `positiveDutyFailure = .no`, returns `.sat` even
        when severity is `.evaluativeUnresolved`.
    (2) When BOTH state attribution and severity are unknown (and no positive-duty breach),
        returns `.undet` accumulating BOTH the missing attribution fact AND severity open texture. -/
theorem art3_substantive_uncertainty_hygiene
    (r : Articles2to4Reading) :
    let noStateResp : Art3SubstantiveInput :=
      { treatmentClass := .evaluativeUnresolved
        stateAttribution := .no
        positiveDutyFailure := .no
        inStateCustodyOrPoliceControl := .no
        unnecessaryPhysicalForceByStateAgent := .no }
    let bothUnknown : Art3SubstantiveInput :=
      { treatmentClass := .evaluativeUnresolved
        stateAttribution := .unknown
        positiveDutyFailure := .no
        inStateCustodyOrPoliceControl := .no
        unnecessaryPhysicalForceByStateAgent := .no }
    (evalArt3Substantive r noStateResp).status = .sat ∧
    (evalArt3Substantive r bothUnknown).status = .undet ∧
    UncertaintyItem.missingFact "Art.3:state_attribution_or_positive_duty_fact" ∈
      (evalArt3Substantive r bothUnknown).uncertain ∧
    UncertaintyItem.openTexture .minimumLevelOfSeverityArt3 ∈
      (evalArt3Substantive r bothUnknown).uncertain := by
  rcases r with ⟨dp, uf, sv, tr⟩
  cases sv <;>
    simp [evalArt3Substantive, TriBool.or, TriBool.and, Art3TreatmentClass.reachesThreshold,
      Verdict.allOf, Verdict.and, Verdict.mkSat, Verdict.mkMissing, Verdict.mkOpenTexture,
      Verdict.mkUndet, StatusTag.and]

theorem art3_unresolved_severity_yields_openTexture
    (r : Articles2to4Reading) (inp : Art3SubstantiveInput)
    (ht : inp.treatmentClass = .evaluativeUnresolved)
    (hattr : inp.stateAttribution = .yes)
    (hnc : inp.inStateCustodyOrPoliceControl = .no) :
    (evalArt3Substantive r inp).status = .undet ∧
    UncertaintyItem.openTexture .minimumLevelOfSeverityArt3 ∈
      (evalArt3Substantive r inp).uncertain := by
  rcases r with ⟨dp, uf, sv, tr⟩
  cases sv <;>
    simp [evalArt3Substantive, ht, hattr, hnc, TriBool.or, TriBool.and,
      Art3TreatmentClass.reachesThreshold, Verdict.and, Verdict.mkOpenTexture,
      Verdict.mkSat, Verdict.mkUndet, StatusTag.and]

/-- Landmark case: *Soering v. the United Kingdom* (1989) — proposed extradition exposing
    the applicant to a real risk of Art. 3 ill-treatment (death row phenomenon) yields a
    prospective Art. 3 violation (`"Art3:prospective_violation_if_removed"`). -/
theorem art3_soering_v_uk_prospective_extradition_violates :
    let soering : Art3NonRefoulementInput :=
      { removalOrExtraditionContemplated := .yes
        removalStatus := .proposedPendingExecution
        substantialGroundsRealRiskArt3 := .yes
        nationalSecurityThreat := false
        applicantDangerousness := true
        terrorismConvictionOrSuspicion := false
        art15EmergencyPleaded := false }
    (evalArt3NonRefoulement soering).status = .viol ∧
    "Art3:prospective_violation_if_removed" ∈ (evalArt3NonRefoulement soering).violations := by
  decide

/-- Universal & Landmark Grand Chamber theorem (*Saadi v. Italy* [GC] (2008)):
    expulsion or extradition where substantial grounds exist for believing there is a real
    risk of Art. 3 ill-treatment is ALWAYS `.viol` for BOTH proposed and consummated removals,
    with distinct violation tags and complete invariance to state security/emergency pleas. -/
theorem art3_saadi_v_italy_non_refoulement_absolute
    (inp : Art3NonRefoulementInput)
    (hrem : inp.removalOrExtraditionContemplated = .yes)
    (hrisk : inp.substantialGroundsRealRiskArt3 = .yes) :
    (evalArt3NonRefoulement inp).status = .viol ∧
    (inp.removalStatus = .proposedPendingExecution →
      "Art3:prospective_violation_if_removed" ∈ (evalArt3NonRefoulement inp).violations) ∧
    (inp.removalStatus = .alreadyExecuted →
      "Art3:consummated_refoulement_violation" ∈ (evalArt3NonRefoulement inp).violations) := by
  cases hs : inp.removalStatus <;>
    simp [evalArt3NonRefoulement, hrem, hrisk, hs, Verdict.mkViol]

theorem art3_non_refoulement_strictly_invariant_to_all_state_pleas
    (inp : Art3NonRefoulementInput) (ns dg tr em : Bool) :
    evalArt3NonRefoulement
      { inp with
        nationalSecurityThreat := ns
        applicantDangerousness := dg
        terrorismConvictionOrSuspicion := tr
        art15EmergencyPleaded := em } =
    evalArt3NonRefoulement inp := by
  rfl

/-- Unknown real risk in Art. 3 *non-refoulement* emits `.openTexture (.custom "art3_non_refoulement_real_risk")`
    (distinct from `.minimumLevelOfSeverityArt3`). -/
theorem art3_non_refoulement_unknown_risk_distinct_openTexture
    (inp : Art3NonRefoulementInput)
    (hrem : inp.removalOrExtraditionContemplated = .yes)
    (hrisk : inp.substantialGroundsRealRiskArt3 = .unknown) :
    (evalArt3NonRefoulement inp).status = .undet ∧
    UncertaintyItem.openTexture (.custom "art3_non_refoulement_real_risk") ∈
      (evalArt3NonRefoulement inp).uncertain ∧
    UncertaintyItem.openTexture .minimumLevelOfSeverityArt3 ∉
      (evalArt3NonRefoulement inp).uncertain := by
  cases hst : inp.removalStatus <;>
    simp [evalArt3NonRefoulement, hst, hrem, hrisk, Verdict.mkOpenTexture, Verdict.mkUndet]

theorem art3_saadi_v_italy_landmark_case :
    let saadiProposed : Art3NonRefoulementInput :=
      { removalOrExtraditionContemplated := .yes
        removalStatus := .proposedPendingExecution
        substantialGroundsRealRiskArt3 := .yes
        nationalSecurityThreat := true
        applicantDangerousness := true
        terrorismConvictionOrSuspicion := true
        art15EmergencyPleaded := true }
    let saadiExecuted : Art3NonRefoulementInput :=
      { saadiProposed with removalStatus := .alreadyExecuted }
    (evalArt3NonRefoulement saadiProposed).status = .viol ∧
    "Art3:prospective_violation_if_removed" ∈ (evalArt3NonRefoulement saadiProposed).violations ∧
    (evalArt3NonRefoulement saadiExecuted).status = .viol ∧
    "Art3:consummated_refoulement_violation" ∈ (evalArt3NonRefoulement saadiExecuted).violations := by
  decide

/-- Landmark Grand Chamber case: *Gäfgen v. Germany* [GC] (2010) — police threat of severe
    physical pain to compel disclosure of a kidnapped child's location constitutes inhuman
    treatment in absolute breach of Art. 3 across all 16 readings. -/
theorem art3_gafgen_v_germany_ticking_bomb_violates (r : Articles2to4Reading) :
    let gafgen : Art3SubstantiveInput :=
      { treatmentClass := .inhumanTreatmentOrPunishment
        stateAttribution := .yes
        positiveDutyFailure := .no
        inStateCustodyOrPoliceControl := .yes
        unnecessaryPhysicalForceByStateAgent := .no
        nationalSecurityPleaded := false
        counterTerrorismOrTickingBombPleaded := true
        applicantDangerousnessOrSeriousCrime := true
        publicEmergencyArt15Pleaded := false
        proportionalityBalancingPleaded := true }
    (evalArt3Substantive r gafgen).status = .viol ∧
    "Art.3:prohibition_of_inhuman_treatment_violated" ∈
      (evalArt3Substantive r gafgen).violations := by
  rcases r with ⟨dp, uf, sv, tr⟩
  cases sv <;>
    simp [evalArt3Substantive, TriBool.or, TriBool.and, Art3TreatmentClass.reachesThreshold,
      Art3TreatmentClass.violationCode, Verdict.mkViol]

/-- Landmark Grand Chamber case: *Bouyid v. Belgium* [GC] (2015) §§ 100–101 — unnecessary
    slap during a police encounter/control violates Art. 3 under `canonicalStrasbourgReading`
    (`strictCustodyAndDignity`) even if classified `.belowMinimumSeverity` or `.evaluativeUnresolved`,
    whereas `strictTextualReading` leaves `.evaluativeUnresolved` as open texture. -/
theorem art3_bouyid_v_belgium_police_encounter_slap_divergence :
    let bouyidUnresolved : Art3SubstantiveInput :=
      { treatmentClass := .evaluativeUnresolved
        stateAttribution := .yes
        positiveDutyFailure := .no
        inStateCustodyOrPoliceControl := .yes
        unnecessaryPhysicalForceByStateAgent := .yes }
    let bouyidBelow : Art3SubstantiveInput :=
      { bouyidUnresolved with treatmentClass := .belowMinimumSeverity }
    (evalArt3Substantive canonicalStrasbourgReading bouyidUnresolved).status = .viol ∧
    "Art.3+Bouyid:unnecessary_police_or_custody_force_degrading" ∈
      (evalArt3Substantive canonicalStrasbourgReading bouyidUnresolved).violations ∧
    (evalArt3Substantive canonicalStrasbourgReading bouyidBelow).status = .viol ∧
    "Art.3+Bouyid:unnecessary_police_or_custody_force_degrading" ∈
      (evalArt3Substantive canonicalStrasbourgReading bouyidBelow).violations ∧
    (evalArt3Substantive strictTextualReading bouyidUnresolved).status = .undet ∧
    (evalArt3Substantive strictTextualReading bouyidUnresolved).hasOpenTexture = true := by
  decide

theorem art3_procedural_arguable_claim_failure_violates
    (inp : Art3ProceduralInput)
    (harg : inp.arguableArt3Claim = .yes)
    (heff : inp.officialEffectiveInvestigation = .no) :
    (evalArt3ProceduralInvestigation inp).status = .viol ∧
    "Art.3_proc:no_effective_official_investigation" ∈
      (evalArt3ProceduralInvestigation inp).violations := by
  rcases inp with ⟨arg, eff, ind, pr, acc⟩
  simp only at harg heff
  subst harg; subst heff
  cases ind <;> cases pr <;> cases acc <;>
    exact ⟨rfl, by simp [evalArt3ProceduralInvestigation, Verdict.allOf, Verdict.and,
      Verdict.requireFact, Verdict.mkViol, Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet]⟩

theorem art3_composite_substantive_violation_dominates
    (r : Articles2to4Reading) (inp : Art3CaseInput)
    (hsub : (evalArt3Substantive r inp.substantive).status = .viol)
    (hnrc : (evalArt3NonRefoulement inp.nonRefoulement).status ≠ .conf)
    (hprc : (evalArt3ProceduralInvestigation inp.procedural).status ≠ .conf) :
    (evalArt3 r inp).status = .viol := by
  simp only [evalArt3, Verdict.allOf, verdict_and_status, hsub]
  cases h1 : (evalArt3NonRefoulement inp.nonRefoulement).status <;>
    cases h2 : (evalArt3ProceduralInvestigation inp.procedural).status <;>
    simp_all [StatusTag.and]

/-! #### 5.5. Article 4 — Slavery/Servitude Absoluteness, Art. 4 § 3 Closed List & Decoupled Duties -/

/-- Universal treaty invariant: State-perpetrated or complicit Art. 4 § 1 slavery is ABSOLUTE —
    NEVER justified by any Art. 4 § 3(a)-(d) exclusion (including emergency/calamity service)
    or any Art. 15 derogation, across all 16 readings. -/
theorem art4_1_slavery_immune_to_art4_3_and_art15
    (r : Articles2to4Reading) (inp : Art4SubstantiveInput)
    (hc : inp.conduct = .slavery_4_1)
    (hest : inp.conductFactuallyEstablished = .yes)
    (hstate : inp.directStatePerpetrationOrComplicity = .yes) :
    (evalArt4Substantive r inp).status = .viol ∧
    "Art.4_1:absolute_prohibition_of_slavery" ∈
      (evalArt4Substantive r inp).violations := by
  simp [evalArt4Substantive, hc, hest, hstate, Verdict.mkViol]

/-- Universal treaty invariant: State-perpetrated or complicit Art. 4 § 1 servitude is ABSOLUTE —
    NEVER justified by any Art. 4 § 3(a)-(d) exclusion or any Art. 15 derogation, across all 16 readings. -/
theorem art4_1_servitude_immune_to_art4_3_and_art15
    (r : Articles2to4Reading) (inp : Art4SubstantiveInput)
    (hc : inp.conduct = .servitude_4_1)
    (hest : inp.conductFactuallyEstablished = .yes)
    (hstate : inp.directStatePerpetrationOrComplicity = .yes) :
    (evalArt4Substantive r inp).status = .viol ∧
    "Art.4_1:absolute_prohibition_of_servitude" ∈
      (evalArt4Substantive r inp).violations := by
  simp [evalArt4Substantive, hc, hest, hstate, Verdict.mkViol]

theorem art4_3_closed_list_exact_membership (e : Art4_3Exclusion) :
    e.inClosedList = true ↔
      e = .art5DetentionOrConditionalReleaseWork_4_3_a ∨
      e = .militaryOrConscientiousObjectorService_4_3_b ∨
      e = .emergencyOrCalamityService_4_3_c ∨
      e = .normalCivicObligation_4_3_d := by
  cases e <;> simp [Art4_3Exclusion.inClosedList]

/-- Formal asymmetry between Art. 4 § 1 and Art. 4 § 2: emergency/calamity service under
    Art. 4 § 3(c) (with conditions met) excludes Art. 4 § 2 forced labour (`.sat`), whereas
    the identical emergency claim STILL yields `.viol` for Art. 4 § 1 slavery. -/
theorem art4_asymmetry_emergency_excludes_4_2_but_never_4_1 (r : Articles2to4Reading) :
    let forcedLabourInCalamity : Art4SubstantiveInput :=
      { conduct := .forcedOrCompulsoryLabour_4_2
        conductFactuallyEstablished := .yes
        directStatePerpetrationOrComplicity := .yes
        privateActorConduct := .no
        claimedExclusion := .emergencyOrCalamityService_4_3_c
        exclusionConditionsMet := .yes
        art15DerogationValidated := .no }
    let slaveryInCalamity : Art4SubstantiveInput :=
      { conduct := .slavery_4_1
        conductFactuallyEstablished := .yes
        directStatePerpetrationOrComplicity := .yes
        privateActorConduct := .no
        claimedExclusion := .emergencyOrCalamityService_4_3_c
        exclusionConditionsMet := .yes
        art15DerogationValidated := .yes }
    (evalArt4Substantive r forcedLabourInCalamity).status = .sat ∧
    (evalArt4Substantive r slaveryInCalamity).status = .viol ∧
    "Art.4_1:absolute_prohibition_of_slavery" ∈
      (evalArt4Substantive r slaveryInCalamity).violations := by
  simp [evalArt4Substantive, Art4_3Exclusion.inClosedList, Verdict.requireFact,
    Verdict.mkSat, Verdict.mkViol]

/-- Art. 4 § 3(a): work required during ordinary Art. 5 detention OR during conditional
    release from such detention is excluded from "forced or compulsory labour" when statutory
    conditions are met, and violates Art. 4 § 2 when those Art. 5 conditions fail. -/
theorem art4_2_detention_or_conditional_release_work_art4_3_a (r : Articles2to4Reading) :
    let compliantConditionalRelease : Art4SubstantiveInput :=
      { conduct := .forcedOrCompulsoryLabour_4_2
        conductFactuallyEstablished := .yes
        directStatePerpetrationOrComplicity := .yes
        privateActorConduct := .no
        claimedExclusion := .art5DetentionOrConditionalReleaseWork_4_3_a
        exclusionConditionsMet := .yes
        art15DerogationValidated := .no }
    let nonCompliantDetentionWork : Art4SubstantiveInput :=
      { compliantConditionalRelease with exclusionConditionsMet := .no }
    (evalArt4Substantive r compliantConditionalRelease).status = .sat ∧
    (evalArt4Substantive r nonCompliantDetentionWork).status = .viol ∧
    "Art.4_2+4_3:exclusion_conditions_not_met" ∈
      (evalArt4Substantive r nonCompliantDetentionWork).violations := by
  simp [evalArt4Substantive, Art4_3Exclusion.inClosedList, Verdict.requireFact,
    Verdict.mkSat, Verdict.mkViol]

/-- Imported Art. 15 gate precondition: for Art. 4 § 2 forced labour outside Art. 4 § 3,
    when `art15DerogationValidated = .unknown`, returns `.undet` with
    `.missingFact "Art.4_2+Art.15:derogation_gate_validation_fact"`. -/
theorem art4_2_unknown_art15_derogation_gate_yields_missingFact
    (r : Articles2to4Reading) (inp : Art4SubstantiveInput)
    (hc : inp.conduct = .forcedOrCompulsoryLabour_4_2)
    (hest : inp.conductFactuallyEstablished = .yes)
    (hstate : inp.directStatePerpetrationOrComplicity = .yes)
    (hout : inp.claimedExclusion.inClosedList = false)
    (hder : inp.art15DerogationValidated = .unknown) :
    (evalArt4Substantive r inp).status = .undet ∧
    UncertaintyItem.missingFact "Art.4_2+Art.15:derogation_gate_validation_fact" ∈
      (evalArt4Substantive r inp).uncertain := by
  simp [evalArt4Substantive, hc, hest, hstate, hout, hder, Verdict.or, Verdict.mkViol,
    Verdict.mkMissing, Verdict.mkUndet]

theorem art4_2_unlisted_exclusion_violates
    (r : Articles2to4Reading) (inp : Art4SubstantiveInput)
    (hc : inp.conduct = .forcedOrCompulsoryLabour_4_2)
    (hest : inp.conductFactuallyEstablished = .yes)
    (hstate : inp.directStatePerpetrationOrComplicity = .yes)
    (hnoDer : inp.art15DerogationValidated = .no)
    (hout : inp.claimedExclusion.inClosedList = false) :
    (evalArt4Substantive r inp).status = .viol ∧
    "Art.4_2:forced_labour_outside_art4_3_closed_list" ∈
      (evalArt4Substantive r inp).violations := by
  simp [evalArt4Substantive, hc, hest, hstate, hnoDer, hout, Verdict.mkViol]

/-- *S.M. v. Croatia* [GC] (2020) §§ 296–303 positive theorem:
    purely private-party human trafficking or forced prostitution (where the State is NOT
    directly implicated) combined with fulfilment of all three positive obligations
    (legislation, operational protection, effective investigation) yields `.sat` for the State! -/
theorem art4_private_trafficking_and_forced_prostitution_all_positive_duties_met_is_sat :
    let privateTraffickingCase : Art4CaseInput :=
      { substantive :=
          { conduct := .humanTrafficking
            conductFactuallyEstablished := .yes
            directStatePerpetrationOrComplicity := .no
            privateActorConduct := .yes }
        traffickingPositive :=
          { adequateLegislativeCriminalisation := .yes
            realAndImmediateRiskToIndividual := .yes
            authoritiesKnewOrOughtToHaveKnown := .yes
            operationalProtectionMeasuresTaken := .yes
            credibleSuspicionOrArguableClaim := .yes
            effectiveOfficialInvestigation := .yes } }
    let privateForcedProstitutionCase : Art4CaseInput :=
      { privateTraffickingCase with
        substantive :=
          { privateTraffickingCase.substantive with
            conduct := .forcedProstitutionOrExploitation } }
    (evalArt4 canonicalStrasbourgReading privateTraffickingCase).status = .sat ∧
    (evalArt4 canonicalStrasbourgReading privateForcedProstitutionCase).status = .sat := by
  decide

/-- Decoupled Art. 4 positive duty (1 — Legislative framework): missing adequate legislative
    criminalisation framework yields `.viol` EVEN WHEN individual operational risk is `.no`
    and there is no pending investigation trigger (`credibleSuspicionOrArguableClaim = .no`). -/
theorem art4_legislative_duty_decoupled_from_operational_risk :
    let noRiskButNoLaw : Art4TraffickingPositiveInput :=
      { adequateLegislativeCriminalisation := .no
        realAndImmediateRiskToIndividual := .no
        authoritiesKnewOrOughtToHaveKnown := .no
        operationalProtectionMeasuresTaken := .no
        credibleSuspicionOrArguableClaim := .no
        effectiveOfficialInvestigation := .no }
    (evalArt4TraffickingPositive canonicalStrasbourgReading noRiskButNoLaw).status = .viol ∧
    "Art.4+Rantsev:missing_legislative_criminalisation_framework" ∈
      (evalArt4TraffickingPositive canonicalStrasbourgReading noRiskButNoLaw).violations := by
  decide

/-- Landmark Grand Chamber case: *S.M. v. Croatia* [GC] (2020) §§ 296–320 —
    private-actor forced prostitution / exploitation allegation with an ineffective official
    investigation yields `.viol` on the procedural positive duty under `canonicalStrasbourgReading`
    (and open texture under `strictTextualReading`), while the direct negative-obligation
    limb stays `.sat`. -/
theorem art4_sm_v_croatia_trafficking_investigation_failure :
    let smCroatiaCase : Art4CaseInput :=
      { substantive :=
          { conduct := .forcedProstitutionOrExploitation
            conductFactuallyEstablished := .yes
            directStatePerpetrationOrComplicity := .no
            privateActorConduct := .yes }
        traffickingPositive :=
          { adequateLegislativeCriminalisation := .yes
            realAndImmediateRiskToIndividual := .no
            authoritiesKnewOrOughtToHaveKnown := .no
            operationalProtectionMeasuresTaken := .yes
            credibleSuspicionOrArguableClaim := .yes
            effectiveOfficialInvestigation := .no } }
    (evalArt4Substantive canonicalStrasbourgReading smCroatiaCase.substantive).status = .sat ∧
    (evalArt4 canonicalStrasbourgReading smCroatiaCase).status = .viol ∧
    "Art.4+SMCroatia:failure_effective_trafficking_investigation" ∈
      (evalArt4 canonicalStrasbourgReading smCroatiaCase).violations ∧
    (evalArt4TraffickingPositive strictTextualReading smCroatiaCase.traffickingPositive).status = .undet ∧
    (evalArt4TraffickingPositive strictTextualReading smCroatiaCase.traffickingPositive).hasOpenTexture = true := by
  decide

/-- Landmark case: *V.C.L. and A.N. v. the United Kingdom* (2021) — prosecuting juvenile
    trafficking victims despite actual/constructive knowledge of real and immediate trafficking
    risk without operational identification and protection assessment breaches Art. 4 positive
    operational duty under `canonicalStrasbourgReading`. -/
theorem art4_vcl_and_an_operational_protection_failure :
    let vclFacts : Art4TraffickingPositiveInput :=
      { adequateLegislativeCriminalisation := .yes
        realAndImmediateRiskToIndividual := .yes
        authoritiesKnewOrOughtToHaveKnown := .yes
        operationalProtectionMeasuresTaken := .no
        credibleSuspicionOrArguableClaim := .yes
        effectiveOfficialInvestigation := .yes }
    (evalArt4TraffickingPositive canonicalStrasbourgReading vclFacts).status = .viol ∧
    "Art.4+VCL:failure_operational_victim_protection" ∈
      (evalArt4TraffickingPositive canonicalStrasbourgReading vclFacts).violations := by
  decide

theorem art4_rantsev_all_positive_duties_met_is_sat
    (inp : Art4TraffickingPositiveInput)
    (hleg : inp.adequateLegislativeCriminalisation = .yes)
    (hop : inp.operationalProtectionMeasuresTaken = .yes)
    (hinv : inp.effectiveOfficialInvestigation = .yes) :
    (evalArt4TraffickingPositive canonicalStrasbourgReading inp).status = .sat := by
  rcases inp with ⟨leg, risk, know, op, susp, inv⟩
  simp only at hleg hop hinv
  subst hleg; subst hop; subst hinv
  cases susp <;>
    simp [evalArt4TraffickingPositive, canonicalStrasbourgReading, Verdict.requireFact,
      Verdict.allOf, Verdict.and, Verdict.mkSat, StatusTag.and]

/-! #### 5.6. Cross-Article Corpus Alignment & Dung Defeasible Argumentation Theorems -/

/-- Complete corpus integrity verification for all Articles 2–4 and Protocols Nos. 6 & 13
    entries (categories, derogation statuses, and Art. 15 cross-reference edges). -/
theorem corpus_articles_2_to_4_and_protocols_verified :
    (lookupArticle "Art.2").map (fun a => (a.category, a.derogation)) =
      some (.limitedClosedExceptions, .nonDerogableExceptLawfulWar) ∧
    (lookupArticle "Art.3").map (fun a => (a.category, a.derogation)) =
      some (.absoluteRight, .nonDerogableAbsolute) ∧
    (lookupArticle "Art.4").map (fun a => (a.category, a.derogation)) =
      some (.limitedClosedExceptions, .partiallyNonDerogableArt4_1) ∧
    (lookupArticle "P6-Art.1").map (fun a => (a.category, a.derogation)) =
      some (.absoluteRight, .nonDerogableAbsolute) ∧
    (lookupArticle "P6-Art.2").map (fun a => (a.category, a.derogation)) =
      some (.limitedClosedExceptions, .nonDerogableAbsolute) ∧
    (lookupArticle "P6-Art.3").map (fun a => (a.category, a.derogation)) =
      some (.derogationOrAbuseGuard, .structuralNotDerogable) ∧
    (lookupArticle "P13-Art.1").map (fun a => (a.category, a.derogation)) =
      some (.absoluteRight, .nonDerogableAbsolute) ∧
    (lookupArticle "P13-Art.2").map (fun a => (a.category, a.derogation)) =
      some (.derogationOrAbuseGuard, .structuralNotDerogable) ∧
    coreCrossRefs.any (fun r => r.sourceCode == "Art.15" && r.targetCode == "Art.2") = true ∧
    coreCrossRefs.any (fun r => r.sourceCode == "Art.15" && r.targetCode == "Art.3") = true ∧
    coreCrossRefs.any (fun r => r.sourceCode == "Art.15" && r.targetCode == "Art.4") = true ∧
    coreCrossRefs.any (fun r => r.sourceCode == "P6-Art.3" && r.targetCode == "Art.15") = true ∧
    coreCrossRefs.any (fun r => r.sourceCode == "P13-Art.2" && r.targetCode == "Art.15") = true := by
  decide

theorem absolute_strength_outranks_exceptions_and_derogations :
    RuleStrength.absoluteNonDerogable.rank > RuleStrength.explicitException.rank ∧
    RuleStrength.explicitException.rank > RuleStrength.derogationMeasure.rank ∧
    RuleStrength.derogationMeasure.rank > RuleStrength.qualifiedLimitation.rank := by
  decide

/-- Dung grounded-extension reinstatement for *McCann* [GC] matched directly to the actual
    `evalArt2UseOfForce` evaluator across both `canonicalStrasbourgReading` and
    `strictTextualReading`:
    - Under `canonicalStrasbourgReading`: `McCann_PlanningFailure` defeats `Art2_2_a_SelfDefence`,
      reinstating `Art2_RightToLife` (`.accepted`), matching evaluator `.viol`.
    - Under `strictTextualReading` (`immediateActionOnly`): `Art2_2_a_SelfDefence` is unattacked
      and defeats `Art2_RightToLife` (`.defeated`), matching evaluator `.sat`. -/
theorem dung_art2_mccann_reinstatement_matches_evaluator :
    let mccann : Art2UseOfForceInput :=
      { potentiallyLethalStateForce := .yes
        lawfulActOfWarArt15_2 := .no
        purpose := .defenceFromUnlawfulViolence_2_2_a
        purposeFactuallyEstablished := .yes
        actionLawfullyTaken := .yes
        absolutelyNecessary := .yes
        operationProperlyPlannedAndControlled := .no }
    let nodesCanon := ["Art2_RightToLife", "Art2_2_a_SelfDefence", "McCann_PlanningFailure"]
    let edgesCanon := [
      ⟨"Art2_2_a_SelfDefence", "Art2_RightToLife"⟩,
      ⟨"McCann_PlanningFailure", "Art2_2_a_SelfDefence"⟩
    ]
    let gCanon := computeGrounded nodesCanon edgesCanon
    let nodesStrict := ["Art2_RightToLife", "Art2_2_a_SelfDefence"]
    let edgesStrict := [⟨"Art2_2_a_SelfDefence", "Art2_RightToLife"⟩]
    let gStrict := computeGrounded nodesStrict edgesStrict
    gCanon "McCann_PlanningFailure" = .accepted ∧
    gCanon "Art2_2_a_SelfDefence" = .defeated ∧
    gCanon "Art2_RightToLife" = .accepted ∧
    (evalArt2UseOfForce canonicalStrasbourgReading mccann).status = .viol ∧
    gStrict "Art2_2_a_SelfDefence" = .accepted ∧
    gStrict "Art2_RightToLife" = .defeated ∧
    (evalArt2UseOfForce strictTextualReading mccann).status = .sat := by
  decide

/-- Dung grounded-extension structural asymmetry matched directly to `evalArt3Substantive`
    and `evalArt4Substantive`: Art. 3 and Art. 4 § 1 admit NO attack edges from emergency/security
    exemptions and stay `.accepted` (matching `.viol`), whereas Art. 4 § 2 forced labour is
    defeated by a verified Art. 4 § 3(c) emergency/calamity exclusion (matching `.sat`). -/
theorem dung_art3_and_art4_1_unattacked_while_art4_2_defeated_matches_evaluator :
    let art3Torture : Art3SubstantiveInput :=
      { treatmentClass := .torture
        stateAttribution := .yes
        positiveDutyFailure := .no
        publicEmergencyArt15Pleaded := true
        nationalSecurityPleaded := true }
    let art4Slavery : Art4SubstantiveInput :=
      { conduct := .slavery_4_1
        conductFactuallyEstablished := .yes
        directStatePerpetrationOrComplicity := .yes
        claimedExclusion := .emergencyOrCalamityService_4_3_c
        exclusionConditionsMet := .yes
        art15EmergencyDerogationPleaded := true
        art15DerogationValidated := .yes }
    let art4ForcedLabour : Art4SubstantiveInput :=
      { art4Slavery with
        conduct := .forcedOrCompulsoryLabour_4_2
        art15DerogationValidated := .no }
    let nodes := [
      "Art3_ProhibitionOfTorture",
      "Art4_1_SlaveryProhibition",
      "Art4_2_ForcedLabourProhibition",
      "Art4_3_c_EmergencyExemption"
    ]
    let edges := [
      ⟨"Art4_3_c_EmergencyExemption", "Art4_2_ForcedLabourProhibition"⟩
    ]
    let g := computeGrounded nodes edges
    g "Art3_ProhibitionOfTorture" = .accepted ∧
    (evalArt3Substantive canonicalStrasbourgReading art3Torture).status = .viol ∧
    g "Art4_1_SlaveryProhibition" = .accepted ∧
    (evalArt4Substantive canonicalStrasbourgReading art4Slavery).status = .viol ∧
    g "Art4_3_c_EmergencyExemption" = .accepted ∧
    g "Art4_2_ForcedLabourProhibition" = .defeated ∧
    (evalArt4Substantive canonicalStrasbourgReading art4ForcedLabour).status = .sat := by
  decide

end Echr.Reasoning.Articles2to4Defeasible

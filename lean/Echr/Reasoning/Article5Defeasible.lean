/-
  Echr/Reasoning/Article5Defeasible.lean
  Module M6 of `lean-echr`: Formal defeasible reasoning model for Article 5
  of the European Convention on Human Rights (Right to liberty and security).

  Exact treaty anchors (verified against `data/corpus/convention_eng.txt`):
    - Art. 5 § 1: Right to liberty and security; exhaustive closed list of six
      permissible grounds (a)–(f); cumulative "procedure prescribed by law",
      foreseeable quality of law, and ground-scoped *Saadi v. UK* [GC]
      non-arbitrariness requirements.
    - Art. 5 vs. Protocol 4 Art. 2 vs. Valid Consent: Deprivation of liberty vs.
      restriction on freedom of movement vs. uncoerced consent outside both
      (*Guzzardi v. Italy*, *Storck v. Germany*, *Austin and Others v. UK* [GC]).
    - Art. 5 § 2: Prompt notification of reasons for arrest and any charge in
      a language understood by the detainee (*Fox, Campbell and Hartley*;
      *Saadi v. UK* [GC]).
    - Art. 5 § 3: Applies specifically to Art. 5 § 1(c) detainees —
        * First limb: explicit posture (`broughtBeforeJudge`,
          `releasedEarlyBeforeJudicialReviewNeeded` per *S., V. and A. v. Denmark* [GC],
          `detentionContinuingWithoutReview` evaluated strictly against the promptness
          window rather than emitting premature `.viol` at 0h); sub-ground-sensitive
          promptness thresholds (stricter 12h/24h scrutiny for non-criminal preventive
          detention per *Guide on Article 5* § 186 vs. 48h/96h for criminal suspicion),
          defeasible only by wholly exceptional material impossibility (*Rigopoulos v. Spain*)
          plus avoidable-delay scrutiny; non-derogable structural/substantive review
          (independent judicial officer — never a prosecutor who may later prosecute —
          automatic review, in-person hearing, merits review for and against detention,
          binding release power per *Brogan*, *McKay* [GC], *Schiesser*, *Huber*).
        * Second limb: trial within a reasonable time or release pending trial
          with relevant and sufficient reasons (*Buzadji v. Moldova* [GC]), with
          safe `.unknown` defaults for omitted evidence.
    - Art. 5 § 4: Habeas corpus — accessible, adversarial (equality of arms),
      speedy judicial review of lawfulness with binding power to order release
      (*Winterwerp v. the Netherlands*, *De Wilde, Ooms and Versyp* incorporated
      review strictly conditioned on valid Art. 5 § 1(a) conviction, causal link,
      and absence of new lawfulness issues).
    - Art. 5 § 5: Enforceable domestic right to compensation triggered strictly
      by Art. 5 §§ 1–4 contraventions (separated from Art. 18), preserving
      `.openTexture` uncertainty and `.conf` collisions without duplicating
      `v1to4` uncertainty items in `evalArticle5`.
    - Art. 15 derogation layer: explicitly scoped (`derogatesArt5_1`,
      `derogatesArt5_3`, defaulting to `false`); under Art. 5 § 1 excuses only
      derogable ground shortfalls and NEVER domestic unlawfulness, foreseeability,
      or bad faith / arbitrariness (*Lawless*, *A. and Others* [GC], *Alparslan Altan*);
      under Art. 5 § 3 excuses ONLY promptness timing delay (*Brannigan and McBride*)
      and NEVER judicial-officer independence or substantive merits review.
    - Art. 18 *Merabishvili v. Georgia* [GC] (§§ 291–308, 353) & *Guide Art. 18* § 53
      predominant-purpose evaluation (including temporal shift from an initially
      legitimate aim to a predominant ulterior purpose), kept cleanly separate
      from Art. 5 §§ 1–4 and Art. 5 § 5 (`evalArt5WithArt18`).

  Design principles:
    - Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`,
      zero custom axioms, zero `unsafe`, zero compiler warnings.
    - 16-reading interpretive coordinate space (`Article5Reading`) over four
      orthogonal Strasbourg doctrinal axes.
-/

import Echr.Core.Verdict
import Echr.Core.Defeasible
import Echr.Core.Corpus

namespace Echr.Reasoning.Article5Defeasible

open Echr.Core.Verdict
open Echr.Core.Defeasible
open Echr.Core.Corpus

/-! ### 1. 16-Reading Interpretive Coordinate Space -/

/-- Axis 1: Treatment of good-faith, strictly necessary public-order crowd-control
    cordons ("kettling") at the boundary between Art. 5 and Protocol 4 Art. 2. -/
inductive KettlingContextReading where
  /-- *Austin and Others v. UK* [GC]: temporary, good-faith, strictly necessary,
      least-intrusive public-order cordon falls outside Art. 5 § 1 deprivation of liberty. -/
  | austinContextSensitive
  /-- Strict *Guzzardi* / *Austin* dissent: coercive confinement is classified solely by
      the concrete *Guzzardi* intensity/duration/manner assessment regardless of public-order aim. -/
  | strictGuzzardiObjective
  deriving DecidableEq, Repr

/-- Axis 2: Scope of the second limb of Art. 5 § 1(c) ("reasonably considered necessary
    to prevent his committing an offence") outside formal criminal proceedings. -/
inductive PreventiveObligationReading where
  /-- *S., V. and A. v. Denmark* [GC]: Art. 5 § 1(c) second limb permits short-term
      preventive detention to avert a concrete, specific imminent offence when strictly
      necessary, without requiring an intention to bring criminal charges if released early. -/
  | svaDenmarkStrictSpecific
  /-- Classic *Lawless* / *Ostendorf* reading: Art. 5 § 1(c) always requires the purpose
      of bringing the detainee before a competent legal authority in criminal proceedings. -/
  | classicLawlessCriminalProceedings
  deriving DecidableEq, Repr

/-- Axis 3: Promptness presumption ceiling under Art. 5 § 3 first limb (both readings
    treat delays above the ceiling as prima facie violations defeasible ONLY by wholly
    exceptional material impossibility per *Rigopoulos v. Spain*, while unjustified
    avoidable delay violates Art. 5 § 3 even below 48h). -/
inductive PromptnessThresholdReading where
  /-- Standard *Brogan* / *McKay* [GC] ceiling: `<= 48h` prima facie prompt (subject to
      no unjustified avoidable delay), `49..96h` evaluative, `> 96h` prima facie violation
      defeasible only by *Rigopoulos* material impossibility. -/
  | standardFourDayCeiling
  /-- Strict 48-hour ceiling: `<= 48h` prima facie prompt (subject to no unjustified
      avoidable delay), `> 48h` prima facie violation defeasible only by *Rigopoulos*
      material impossibility. -/
  | strictFortyEightHourCeiling
  deriving DecidableEq, Repr

/-- Axis 4: Application of Art. 5 § 4 habeas corpus to fixed-term convictions under
    Art. 5 § 1(a) (*De Wilde, Ooms and Versyp v. Belgium* [Plenary]). -/
inductive Art5_4ReviewReading where
  /-- *De Wilde* incorporated review: for a valid fixed-term Art. 5 § 1(a) sentence
      by a competent court with intact causal link and no new lawfulness issues,
      Art. 5 § 4 review is incorporated in the conviction judgment. -/
  | deWildeIncorporatedForFixedSentence
  /-- Continuous independent review: requires separate Art. 5 § 4 habeas corpus review
      even for fixed-term Art. 5 § 1(a) detention. -/
  | continuousIndependentReview
  deriving DecidableEq, Repr

/-- 16-reading interpretive coordinate space (`2 × 2 × 2 × 2 = 16`). -/
structure Article5Reading where
  kettlingContext      : KettlingContextReading
  preventiveObligation : PreventiveObligationReading
  promptnessThreshold  : PromptnessThresholdReading
  art5_4Review         : Art5_4ReviewReading
  deriving DecidableEq, Repr

/-- Default Grand Chamber doctrinal reading. -/
def defaultReading : Article5Reading :=
  { kettlingContext      := .austinContextSensitive
    preventiveObligation := .svaDenmarkStrictSpecific
    promptnessThreshold  := .standardFourDayCeiling
    art5_4Review         := .deWildeIncorporatedForFixedSentence }

/-- Exhaustive enumeration of all 16 interpretive readings. -/
def allReadings : List Article5Reading :=
  let ks : List KettlingContextReading := [.austinContextSensitive, .strictGuzzardiObjective]
  let ps : List PreventiveObligationReading := [.svaDenmarkStrictSpecific, .classicLawlessCriminalProceedings]
  let ts : List PromptnessThresholdReading := [.standardFourDayCeiling, .strictFortyEightHourCeiling]
  let rs : List Art5_4ReviewReading := [.deWildeIncorporatedForFixedSentence, .continuousIndependentReview]
  ks.flatMap fun k =>
    ps.flatMap fun p =>
      ts.flatMap fun t =>
        rs.map fun r => ⟨k, p, t, r⟩

/-! ### 2. Deprivation of Liberty vs. Protocol 4 Art. 2 vs. Valid Consent -/

/-- Concrete *Guzzardi v. Italy* assessment of type, duration, effects, and manner of
    implementation of a coercive measure (independent of *Austin* crowd-control context). -/
inductive GuzzardiIntensityAssessment where
  | clearDeprivation
  | mereMovementRestriction
  | borderlineIntensity
  deriving DecidableEq, Repr

/-- Factual profile of the physical/coercive measure (*Guzzardi*, *Austin* [GC]). -/
inductive LibertyMeasureKind where
  /-- Unambiguous deprivation of liberty (arrest, remand prison, closed psychiatric ward,
      immigration detention centre). -/
  | clearDeprivation
  /-- Restriction on freedom of movement only (curfew, travel ban, area reporting) —
      falls outside Art. 5 and is governed by Protocol 4 Art. 2. -/
  | mereMovementRestriction
  /-- Public-order crowd-control cordon ("kettling") where `austinConditionsMet` tracks
      whether the cumulative *Austin v. UK* [GC] conditions (good faith, extreme public-order
      danger, strictly necessary, least intrusive means, lifted once safe) are met, and
      `guzzardiFallback` gives the concrete *Guzzardi* intensity/duration/manner assessment
      when *Austin* does not exclude Art. 5 (or under `.strictGuzzardiObjective`). -/
  | kettlingPublicOrderCordon
      (austinConditionsMet : TriBool)
      (guzzardiFallback : GuzzardiIntensityAssessment := .clearDeprivation)
  /-- Borderline *Guzzardi* degree/intensity threshold requiring holistic factual balancing. -/
  | borderlineGuzzardiIntensity
  deriving DecidableEq, Repr

/-- Threshold classification distinguishing Art. 5 deprivation of liberty, Protocol 4 Art. 2
    movement restriction, and valid uncoerced consent outside BOTH provisions (*Storck*). -/
inductive LibertyClassification where
  | deprivationArt5
  | restrictionOnMovementP4Art2
  | noRestrictionValidConsent
  | undetermined (item : UncertaintyItem)
  deriving DecidableEq, Repr

/-- Classify a concrete *Guzzardi* intensity/duration/manner assessment. -/
def classifyGuzzardi : GuzzardiIntensityAssessment → LibertyClassification
  | .clearDeprivation => .deprivationArt5
  | .mereMovementRestriction => .restrictionOnMovementP4Art2
  | .borderlineIntensity =>
    .undetermined (.openTexture (.custom "Art5_1:guzzardi_deprivation_vs_movement_threshold"))

/-- Classify whether a measure constitutes an Art. 5 deprivation of liberty, a
    Protocol 4 Art. 2 movement restriction, or valid consent outside both (*Storck*,
    *Guzzardi*, *Austin v. UK* [GC]). When `austinConditionsMet = .no`, falls back to
    the concrete *Guzzardi* intensity/duration/manner assessment rather than hard-coding
    deprivation. -/
def classifyLibertyDeprivation (r : Article5Reading) (measure : LibertyMeasureKind)
    (validConsent : TriBool) : LibertyClassification :=
  match validConsent with
  | .yes => .noRestrictionValidConsent
  | .unknown => .undetermined (.missingFact "Art5_1:valid_consent_subjective_element_fact")
  | .no =>
    match measure with
    | .clearDeprivation => .deprivationArt5
    | .mereMovementRestriction => .restrictionOnMovementP4Art2
    | .borderlineGuzzardiIntensity =>
      .undetermined (.openTexture (.custom "Art5_1:guzzardi_deprivation_vs_movement_threshold"))
    | .kettlingPublicOrderCordon austinMet guzzardiFallback =>
      match r.kettlingContext with
      | .strictGuzzardiObjective => classifyGuzzardi guzzardiFallback
      | .austinContextSensitive =>
        match austinMet with
        | .yes => .restrictionOnMovementP4Art2
        | .no => classifyGuzzardi guzzardiFallback
        | .unknown =>
          match guzzardiFallback with
          | .mereMovementRestriction => .restrictionOnMovementP4Art2
          | _ =>
            .undetermined (.openTexture (.custom "Art5_1:austin_kettling_context_conditions"))

/-! ### 3. Art. 5 § 1 Exhaustive Closed List (a)–(f), Lawfulness, Art. 15 & Art. 18 -/

/-- Art. 5 § 1(a): Lawful detention after conviction by a competent court (*M. v. Germany*). -/
structure GroundAConvictionParams where
  competentCourtConviction : TriBool
  /-- Sufficient causal connection between conviction and continued detention
      (*M. v. Germany*: retroactive preventive detention extension breaks causal link). -/
  sufficientCausalLink     : TriBool
  /-- `true` for a standard fixed-term sentence; `false` for indeterminate / post-tariff /
      preventive detention (relevant to Art. 5 § 4 *De Wilde* incorporated review). -/
  fixedTermSentence        : Bool := true
  deriving DecidableEq, Repr

/-- First limb of Art. 5 § 1(b): detention for non-compliance with the lawful order of a court. -/
structure GroundBCourtOrderParams where
  lawfulCourtOrder              : TriBool
  dulyNotifiedToPerson          : TriBool
  actualNonCompliance           : TriBool
  proportionalityAndOpportunity : TriBool
  deriving DecidableEq, Repr

/-- Second limb of Art. 5 § 1(b): detention to secure the fulfilment of a specific and concrete
    obligation prescribed by law (*Vasileva v. Denmark*, *Ostendorf v. Germany*). -/
structure GroundBStatutoryObligationParams where
  specificAndConcreteObligation : TriBool
  obligationNotYetFulfilled     : TriBool
  detentionCeasesUponFulfilment : TriBool
  necessityAndFairBalance       : TriBool
  deriving DecidableEq, Repr

/-- Art. 5 § 1(b): two genuinely distinct limbs — court-order non-compliance vs.
    securing fulfilment of a specific and concrete statutory obligation. -/
inductive GroundBParams where
  | courtOrderNonCompliance (p : GroundBCourtOrderParams)
  | statutoryObligationFulfilment (p : GroundBStatutoryObligationParams)
  deriving DecidableEq, Repr

/-- Sub-limbs of Art. 5 § 1(c), including explicit invalid general preventive detention. -/
inductive GroundCLimb where
  | reasonableSuspicionOfOffence
  | preventConcreteOffence
  | preventFleeingAfterOffence
  /-- General preventive / executive internment without concrete criminal proceedings
      or specific imminent offence (*Lawless*, *A. and Others v. UK* [GC]): ALWAYS invalid. -/
  | generalPreventiveDetention
  deriving DecidableEq, Repr

/-- Art. 5 § 1(c): Arrest/detention to bring before competent legal authority on reasonable
    suspicion or to prevent a concrete offence or fleeing. -/
structure GroundCParams where
  limb                               : GroundCLimb
  purposeBringBeforeAuthority        : TriBool
  reasonableSuspicion                : TriBool
  concreteAndSpecificOffence         : TriBool
  strictlyNecessaryAndLeastIntrusive : TriBool
  /-- *S., V. and A. v. Denmark* [GC] §§ 115–116, 126–137: for pure preventive detention
      without a purpose to bring before a judge (`purposeBringBeforeAuthority = .no`),
      whether the detainee was actually released promptly once the concrete risk ceased. -/
  releasedPromptlyOnceRiskCeased     : TriBool := .unknown
  /-- *S., V. and A. v. Denmark* [GC]: whether pure preventive detention remained short
      and was not prolonged beyond cessation of the concrete risk. -/
  detentionNotProlongedBeyondRisk    : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Sub-limbs of Art. 5 § 1(d) (detention of a minor). -/
inductive GroundDLimb where
  | educationalSupervision
  | bringBeforeCompetentAuthority
  deriving DecidableEq, Repr

/-- Art. 5 § 1(d): Lawful detention of a minor (*Bouamar v. Belgium*, *D.G. v. Ireland*). -/
structure GroundDParams where
  isMinor                                   : TriBool
  limb                                      : GroundDLimb
  lawfulOrder                               : TriBool
  appropriateEducationalFacility            : TriBool
  /-- Narrow *Bouamar* / *D.G. v. Ireland* allowance: short interim detention immediately
      preparatory to placement in an educational supervision facility. -/
  shortInterimPreparatoryToEducationalPlace : TriBool := .no
  deriving DecidableEq, Repr

/-- Stage of psychiatric confinement under Art. 5 § 1(e) (*Winterwerp v. the Netherlands* § 39). -/
inductive PsychiatricDetentionStage where
  /-- Initial urgent emergency psychiatric admission pending prompt medical examination. -/
  | emergencyAdmission
  /-- Ordinary or continued psychiatric confinement (all three *Winterwerp* criteria mandatory). -/
  | continuedDetention
  deriving DecidableEq, Repr

/-- Art. 5 § 1(e) unsound-mind parameters (*Winterwerp v. the Netherlands* §§ 39, 52). -/
structure UnsoundMindParams where
  stage                                            : PsychiatricDetentionStage := .continuedDetention
  reliableObjectiveMedicalExpertise                : TriBool
  kindOrDegreeWarrantingCompulsoryConfinement      : TriBool
  persistenceOfDisorder                            : TriBool
  /-- *Winterwerp* § 39 emergency psychiatric intervention exception: urgent emergency
      admission pending prompt objective medical examination (applies ONLY at
      `stage = .emergencyAdmission`, NEVER to continued detention). -/
  urgentEmergencyAdmissionPendingPromptMedicalExam : TriBool := .no
  deriving DecidableEq, Repr

/-- Art. 5 § 1(e): Social/medical detention grounds, including *Winterwerp* criteria
    and emergency-admission distinction for persons of unsound mind. -/
inductive GroundECategory where
  | infectiousDisease
      (spreadingDanger : TriBool)
      (lastResortMeasuresInsufficient : TriBool)
  | unsoundMind (p : UnsoundMindParams)
  | alcoholicOrDrugAddict
      (dangerToPublicOrOwnSafety : TriBool)
      (lessSevereMeasuresInsufficient : TriBool)
  | vagrant
      (legallyDefinedVagrancy : TriBool)
  deriving DecidableEq, Repr

/-- Art. 5 § 1(f): Immigration entry control and deportation/extradition
    (*Saadi v. UK* [GC], *Suso Musa v. Malta*, *Chahal v. UK* [GC]). -/
inductive GroundFLimb where
  /-- First limb: prevention of unauthorised entry — applies ONLY while entry has
      not yet been authorised (`entryNotYetAuthorised = .yes`). -/
  | preventUnauthorisedEntry (entryNotYetAuthorised : TriBool)
  /-- Second limb: deportation or extradition with due diligence and realistic prospect. -/
  | deportationOrExtradition
      (actionBeingTakenWithDueDiligence : TriBool)
      (realisticProspectOfRemoval : TriBool)
  deriving DecidableEq, Repr

/-- Exhaustive closed list of six grounds under Art. 5 § 1(a)–(f), plus explicit marker
    for any purported ground outside the closed list. -/
inductive Art5Ground where
  | groundA_conviction (p : GroundAConvictionParams)
  | groundB_courtOrderOrObligation (p : GroundBParams)
  | groundC_criminalSuspicionOrPrevention (p : GroundCParams)
  | groundD_minor (p : GroundDParams)
  | groundE_socialMedical (cat : GroundECategory)
  | groundF_immigrationExtradition (limb : GroundFLimb)
  | outsideClosedList (claimedJustification : String)
  deriving DecidableEq, Repr

/-- Non-arbitrariness principles from *Saadi v. UK* [GC] (§§ 68–74), with
    proportionality/necessity cleanly scoped by Art. 5 § 1 ground. -/
structure SaadiNonArbitrariness where
  /-- Universal (*Saadi* Principle 1): absence of bad faith or deception by authorities. -/
  goodFaithNoDeception           : TriBool
  /-- Universal (*Saadi* Principle 2): detention closely connected to the relied-upon ground. -/
  closelyConnectedToGround       : TriBool
  /-- Universal (*Saadi* Principle 3): place and conditions appropriate to the detention ground. -/
  appropriatePlaceAndConditions  : TriBool
  /-- *Saadi* Principle 4(a) (grounds (b), (d), (e), (f) and outsideClosedList):
      duration must not exceed that reasonably required for the purpose pursued. -/
  reasonableDurationForPurpose   : TriBool
  /-- *Saadi* Principle 4(b) (grounds (b), (d), (e) ONLY — NOT required for ground (f)
      per *Saadi* [GC] §§ 72–74, nor for sentence length under ground (a)):
      strict necessity / proportionality as a measure of last resort. -/
  strictNecessityProportionality : TriBool := .unknown
  deriving DecidableEq, Repr

/-- General Art. 5 § 1 lawfulness ("procedure prescribed by law", foreseeability) and
    non-arbitrariness requirements — NEVER excused by an Art. 15 derogation
    (*Alparslan Altan v. Turkey*, *Akgül*). -/
structure Art5_1Lawfulness where
  procedurePrescribedByLaw : TriBool
  qualityOfLawForeseeable  : TriBool
  saadi                    : SaadiNonArbitrariness
  deriving DecidableEq, Repr

/-- Art. 15 emergency derogation context with explicit per-paragraph scope defaulting
    to `false` so a § 1 derogation never silently excuses § 3 (and vice versa). -/
structure Art15DerogationContext where
  derogationInvoked                : Bool := false
  publicEmergencyThreateningNation : TriBool := .no
  strictlyRequiredByExigencies     : TriBool := .no
  consistentWithOtherIntlLaw       : TriBool := .no
  formalNoticeArt15_3              : TriBool := .no
  safeguardsAgainstAbuse           : TriBool := .no
  derogatesArt5_1                  : Bool := false
  derogatesArt5_3                  : Bool := false
  deriving DecidableEq, Repr

/-- Default context with no Art. 15 derogation invoked. -/
def noDerogation : Art15DerogationContext := {}

/-- Art. 18 ulterior-purpose profile following *Merabishvili v. Georgia* [GC] (§§ 291–308, 353)
    and *Guide on Article 18* § 53: a secondary non-predominant ulterior purpose does NOT
    violate Art. 18, whereas a temporal shift from an initially legitimate aim to a
    predominant ulterior purpose during continued detention violates Art. 18. -/
inductive Art18PurposeProfile where
  | none
  | singleUlterior
  | pluralityLegitimatePredominant
  | pluralityUlteriorPredominant
  /-- *Merabishvili v. Georgia* [GC] §§ 308, 353 & *Guide Art. 18* § 53: detention initially
      pursued a legitimate Convention aim, but its predominant purpose later shifted to an
      ulterior purpose during continued detention. -/
  | shiftedFromLegitimateToUlteriorPredominant
  | pluralityPredominanceContested
  | purposeUnknown
  deriving DecidableEq, Repr

/-! ### 4. Art. 5 §§ 2, 3, 4, 5 Input Structures -/

/-- Art. 5 § 2: Prompt notification of reasons for arrest and charge in an understood language. -/
structure Art5_2Input where
  informedOfReasonsAndCharge : TriBool
  informedPromptly           : TriBool
  languageUnderstood         : TriBool
  deriving DecidableEq, Repr

/-- First-limb procedural posture under Art. 5 § 3 (*Brogan*, *McKay* [GC],
    *S., V. and A. v. Denmark* [GC] §§ 118–126, 133–134). -/
inductive Art5_3FirstLimbPosture where
  /-- Detainee was brought before a judge or judicial officer. -/
  | broughtBeforeJudge
  /-- Detainee was genuinely released early before judicial review became necessary
      (short preventive detention lifted promptly once the concrete risk ceased). -/
  | releasedEarlyBeforeJudicialReviewNeeded
  /-- Detention continued without bringing the detainee before a judicial officer. -/
  | detentionContinuingWithoutReview
  deriving DecidableEq, Repr

/-- Authority before whom an Art. 5 § 1(c) detainee is brought under Art. 5 § 3 first limb. -/
inductive Art5_3OfficerKind where
  | judge
  | independentJudicialOfficer
  /-- A public prosecutor who may later prosecute the detainee NEVER qualifies
      (*Schiesser v. Switzerland*, *Huber v. Switzerland*, *Medvedyev v. France* [GC]). -/
  | prosecutorWhoMayLaterProsecute
  /-- Police or executive official NEVER qualifies as a judicial officer. -/
  | executiveOrPoliceOfficer
  /-- Detainee was never brought before any judicial authority. -/
  | noneBrought
  deriving DecidableEq, Repr

/-- Art. 5 § 3 second limb: trial within a reasonable time or release pending trial
    (*Buzadji v. Moldova* [GC]). All evaluative defaults are `.unknown` so omitted
    evidence never silently defaults to compliant. -/
structure Art5_3SecondLimb where
  /-- Whether pre-trial detention continues beyond initial appearance (engages second limb). -/
  remandContinuedBeyondInitialAppearance : Bool := false
  /-- Persistence of reasonable suspicion (sine qua non for continued remand). -/
  reasonableSuspicionPersists            : TriBool := .unknown
  /-- *Buzadji v. Moldova* [GC]: relevant and sufficient reasons required from first remand. -/
  relevantAndSufficientReasons           : TriBool := .unknown
  /-- Special diligence and overall reasonable time of pre-trial detention. -/
  specialDiligenceInProceedings          : TriBool := .unknown
  /-- Consideration of alternative guarantees to appear for trial. -/
  consideredAlternativeMeasures          : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Art. 5 § 3: Prompt judicial control (first limb) and trial within a reasonable time or
    release pending trial (second limb) — applies specifically to Art. 5 § 1(c) detainees. -/
structure Art5_3Input where
  posture                                   : Art5_3FirstLimbPosture := .broughtBeforeJudge
  officer                                   : Art5_3OfficerKind
  /-- Elapsed hours from arrest until appearance before the officer (or early release). -/
  hoursBeforeOfficer                        : Option Nat
  /-- Evaluative promptness check for intermediate 49..96h window under `.standardFourDayCeiling`. -/
  promptnessInIntermediateWindow            : TriBool := .unknown
  /-- Unjustified avoidable delay before judicial presentation or release (violates Art. 5 § 3
      even below 48h; `.unknown` yields evaluative open texture). -/
  unjustifiedAvoidableDelay                 : TriBool := .unknown
  /-- *Rigopoulos v. Spain* exception: wholly exceptional material impossibility (e.g., 16 days
      at sea following high-seas interception) defeating the prima facie ceiling presumption. -/
  whollyExceptionalMaterialImpossibility    : TriBool := .no
  /-- For `.releasedEarlyBeforeJudicialReviewNeeded` (*S., V. and A. v. Denmark* [GC]):
      whether release occurred promptly once the concrete risk ceased. -/
  releasedPromptlyOnceRiskCeased            : TriBool := .unknown
  /-- *McKay v. UK* [GC]: first-limb judicial control must be automatic, not dependent on application. -/
  automaticReviewWithoutDetaineeApplication : TriBool
  /-- Procedural requirement: officer must hear the detainee in person (*Schiesser*). -/
  officerHeardDetaineeInPerson              : TriBool
  /-- Substantive requirement (*McKay* [GC], *Schiesser*, *Huber*): officer must review
      lawfulness and the merits/circumstances militating for and against detention. -/
  reviewedLawfulnessAndMeritsForAndAgainst  : TriBool
  /-- Substantive requirement: officer must have binding power to order release (*McKay* [GC]). -/
  officerHasPowerToOrderRelease             : TriBool
  /-- Structural independence from executive and parties. -/
  independentOfExecutiveAndParties          : TriBool
  /-- Second limb: continued pre-trial remand requirements (safe `.unknown` defaults). -/
  secondLimb                                : Art5_3SecondLimb := {}
  deriving DecidableEq, Repr

/-- Art. 5 § 4: Habeas corpus — accessible, adversarial (equality of arms), speedy judicial
    review of lawfulness with binding power to order release. -/
structure Art5_4Input where
  /-- Whether new post-conviction issues of lawfulness have arisen (overrides *De Wilde*
      incorporated review even for a valid fixed-term Art. 5 § 1(a) sentence). -/
  newLawfulnessIssuesArisen           : Bool := false
  accessibleJudicialCourt             : TriBool
  reviewCoversLawfulnessSubstantively : TriBool
  adversarialAndEqualityOfArms        : TriBool
  powerToOrderBindingRelease          : TriBool
  decidedSpeedily                     : TriBool
  periodicReviewWhenGroundMayChange   : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Art. 5 § 5: Enforceable domestic right to compensation triggered strictly by
    Art. 5 §§ 1–4 contravention (never solely by Art. 18). -/
structure Art5_5Input where
  domesticBreachAcknowledged          : Bool := false
  enforceableCompensationRemedyExists : TriBool
  deriving DecidableEq, Repr

/-- Complete Article 5 case bundle covering threshold, §§ 1–5, Art. 15 derogation,
    and separate Art. 18 *Merabishvili* purpose profile. -/
structure Article5Case where
  measure      : LibertyMeasureKind
  validConsent : TriBool := .no
  ground       : Art5Ground
  lawfulness   : Art5_1Lawfulness
  art18Purpose : Art18PurposeProfile := .none
  derogation   : Art15DerogationContext := noDerogation
  art5_2       : Art5_2Input
  art5_3       : Art5_3Input
  art5_4       : Art5_4Input
  art5_5       : Art5_5Input
  deriving DecidableEq, Repr

/-! ### 5. Evaluation Functions (Zero Silent Coercion, Proof-Carrying `Verdict`) -/

/-- Evaluate validity of an invoked Art. 15 emergency derogation, using a distinct
    open-texture reason for abuse safeguards (`"art15_safeguards_against_abuse"`). -/
def evalArt15Validity (d : Art15DerogationContext) : Verdict :=
  if !d.derogationInvoked then
    Verdict.mkViol "Art15:no_derogation_invoked"
  else
    Verdict.allOf [
      Verdict.requireFact d.publicEmergencyThreateningNation
        "Art15_1:no_public_emergency_threatening_nation"
        "Art15_1:public_emergency_fact",
      Verdict.requireEvaluative d.strictlyRequiredByExigencies
        "Art15_1:not_strictly_required_by_exigencies"
        .strictlyRequiredByExigenciesArt15,
      Verdict.requireFact d.consistentWithOtherIntlLaw
        "Art15_1:inconsistent_with_other_international_law"
        "Art15_1:international_law_consistency_fact",
      Verdict.requireFact d.formalNoticeArt15_3
        "Art15_3:missing_secretary_general_notice"
        "Art15_3:formal_notice_fact",
      Verdict.requireEvaluative d.safeguardsAgainstAbuse
        "Art15_1:insufficient_safeguards_against_abuse"
        (.custom "art15_safeguards_against_abuse")
    ]

/-- Apply an Art. 15 derogation layer ONLY to a derogable ground/delay shortfall
    (NEVER to domestic lawfulness, foreseeability, or *Saadi* good-faith/arbitrariness).
    When derogation validity is `.undet` against a raw `.viol`, preserves the underlying
    violation codes and uncertainty items instead of silently dropping them. -/
def applyArt15Derogation (vDerogable : Verdict) (d : Art15DerogationContext)
    (coversPara : Bool) : Verdict :=
  if !d.derogationInvoked || !coversPara then
    vDerogable
  else
    match vDerogable.status with
    | .sat => vDerogable
    | .conf => vDerogable
    | .viol =>
      let vDerog := evalArt15Validity d
      match vDerog.status with
      | .sat => Verdict.mkSat
      | .viol => vDerogable.and vDerog
      | .undet =>
        let preservedContext : List UncertaintyItem :=
          vDerogable.violations.map fun code =>
            if vDerog.hasMissingFact then
              .missingFact s!"Art15_pending_excusal_of:{code}"
            else
              .openTexture (.custom s!"Art15_pending_excusal_of:{code}")
        match vDerog.uncertain with
        | [] => vDerogable
        | u :: us => Verdict.mkUndet u (us ++ vDerogable.uncertain ++ preservedContext)
      | .conf => vDerogable.and vDerog
    | .undet =>
      let vDerog := evalArt15Validity d
      match vDerog.status with
      | .sat => Verdict.mkSat
      | .viol => vDerogable
      | .undet => vDerogable.and vDerog
      | .conf => vDerogable.and vDerog

/-- Evaluate whether the specific Art. 5 § 1(a)–(f) ground requirements are satisfied. -/
def evalArt5_1Ground (r : Article5Reading) (g : Art5Ground) : Verdict :=
  match g with
  | .outsideClosedList _ =>
    Verdict.mkViol "Art5_1:detention_outside_exhaustive_closed_list"
  | .groundA_conviction p =>
    Verdict.allOf [
      Verdict.requireFact p.competentCourtConviction
        "Art5_1a:no_conviction_by_competent_court"
        "Art5_1a:competent_court_conviction_fact",
      Verdict.requireEvaluative p.sufficientCausalLink
        "Art5_1a:broken_causal_link_to_conviction"
        (.custom "Art5_1a:causal_link_conviction_to_detention")
    ]
  | .groundB_courtOrderOrObligation limb =>
    match limb with
    | .courtOrderNonCompliance p =>
      Verdict.allOf [
        Verdict.requireFact p.lawfulCourtOrder
          "Art5_1b:no_lawful_court_order"
          "Art5_1b:lawful_court_order_fact",
        Verdict.requireFact p.dulyNotifiedToPerson
          "Art5_1b:court_order_not_duly_notified"
          "Art5_1b:court_order_notification_fact",
        Verdict.requireFact p.actualNonCompliance
          "Art5_1b:no_actual_non_compliance_with_court_order"
          "Art5_1b:actual_non_compliance_fact",
        Verdict.requireEvaluative p.proportionalityAndOpportunity
          "Art5_1b:disproportionate_or_no_opportunity_to_comply"
          (.custom "Art5_1b:court_order_proportionality_and_opportunity")
      ]
    | .statutoryObligationFulfilment p =>
      Verdict.allOf [
        Verdict.requireFact p.specificAndConcreteObligation
          "Art5_1b:obligation_not_specific_and_concrete"
          "Art5_1b:specific_concrete_obligation_fact",
        Verdict.requireFact p.obligationNotYetFulfilled
          "Art5_1b:obligation_already_fulfilled"
          "Art5_1b:obligation_unfulfilled_fact",
        Verdict.requireFact p.detentionCeasesUponFulfilment
          "Art5_1b:detention_continued_after_obligation_fulfilled"
          "Art5_1b:cessation_upon_fulfilment_fact",
        Verdict.requireEvaluative p.necessityAndFairBalance
          "Art5_1b:disproportionate_or_unnecessary_for_obligation"
          (.custom "Art5_1b:statutory_obligation_fair_balance")
      ]
  | .groundC_criminalSuspicionOrPrevention p =>
    match p.limb with
    | .generalPreventiveDetention =>
      Verdict.mkViol "Art5_1c:general_preventive_detention_prohibited"
    | .reasonableSuspicionOfOffence =>
      Verdict.allOf [
        Verdict.requireFact p.purposeBringBeforeAuthority
          "Art5_1c:no_purpose_to_bring_before_authority"
          "Art5_1c:purpose_bring_before_authority_fact",
        Verdict.requireEvaluative p.reasonableSuspicion
          "Art5_1c:no_reasonable_suspicion"
          .reasonableSuspicionArt5
      ]
    | .preventConcreteOffence =>
      let vCore := Verdict.allOf [
        Verdict.requireFact p.concreteAndSpecificOffence
          "Art5_1c:offence_not_concrete_and_specific"
          "Art5_1c:concrete_specific_offence_fact",
        Verdict.requireEvaluative p.strictlyNecessaryAndLeastIntrusive
          "Art5_1c:preventive_detention_not_strictly_necessary"
          (.custom "Art5_1c:preventive_necessity_sva_denmark")
      ]
      match r.preventiveObligation with
      | .svaDenmarkStrictSpecific =>
        let vSvaEarlyRelease := Verdict.allOf [
          Verdict.requireFact p.releasedPromptlyOnceRiskCeased
            "Art5_1c:sva_preventive_detention_not_released_early_once_risk_ceased"
            "Art5_1c:sva_early_release_fact",
          Verdict.requireEvaluative p.detentionNotProlongedBeyondRisk
            "Art5_1c:sva_preventive_detention_prolonged_beyond_short_risk_window"
            (.custom "Art5_1c:sva_short_preventive_duration_limit")
        ]
        match p.purposeBringBeforeAuthority with
        | .yes => vCore
        | .no =>
          -- *S., V. and A. v. Denmark* [GC] §§ 115–116, 126–137: pure preventive detention
          -- without purpose to bring before a judge is permissible ONLY when the detainee
          -- is actually released early and promptly once the concrete risk ceases.
          vCore.and vSvaEarlyRelease
        | .unknown =>
          vCore.and ((Verdict.mkMissing "Art5_1c:purpose_bring_before_authority_fact").or vSvaEarlyRelease)
      | .classicLawlessCriminalProceedings =>
        vCore.and (Verdict.requireFact p.purposeBringBeforeAuthority
          "Art5_1c:no_purpose_to_bring_before_authority_classic"
          "Art5_1c:purpose_bring_before_authority_fact")
    | .preventFleeingAfterOffence =>
      Verdict.allOf [
        Verdict.requireFact p.purposeBringBeforeAuthority
          "Art5_1c:no_purpose_to_bring_before_authority"
          "Art5_1c:purpose_bring_before_authority_fact",
        Verdict.requireEvaluative p.reasonableSuspicion
          "Art5_1c:no_reasonable_suspicion"
          .reasonableSuspicionArt5,
        Verdict.requireEvaluative p.strictlyNecessaryAndLeastIntrusive
          "Art5_1c:fleeing_risk_not_established"
          (.custom "Art5_1c:fleeing_risk_necessity")
      ]
  | .groundD_minor p =>
    let vBase := Verdict.allOf [
      Verdict.requireFact p.isMinor
        "Art5_1d:detainee_is_not_a_minor"
        "Art5_1d:minor_age_fact",
      Verdict.requireFact p.lawfulOrder
        "Art5_1d:no_lawful_order"
        "Art5_1d:lawful_order_fact"
    ]
    match p.limb with
    | .bringBeforeCompetentAuthority => vBase
    | .educationalSupervision =>
      let vPlacement :=
        (Verdict.requireFact p.appropriateEducationalFacility
          "Art5_1d:no_appropriate_educational_facility"
          "Art5_1d:educational_facility_fact").or
        (Verdict.requireEvaluative p.shortInterimPreparatoryToEducationalPlace
          "Art5_1d:interim_detention_not_short_and_preparatory"
          (.custom "Art5_1d:interim_preparatory_educational_supervision"))
      vBase.and vPlacement
  | .groundE_socialMedical cat =>
    match cat with
    | .infectiousDisease spreading lastResort =>
      Verdict.allOf [
        Verdict.requireFact spreading
          "Art5_1e:no_danger_of_spreading_infectious_disease"
          "Art5_1e:infectious_spreading_danger_fact",
        Verdict.requireEvaluative lastResort
          "Art5_1e:less_severe_infectious_measures_sufficient"
          (.custom "Art5_1e:infectious_disease_last_resort")
      ]
    | .unsoundMind p =>
      match p.stage with
      | .emergencyAdmission =>
        -- *Winterwerp* § 39: emergency psychiatric admission pending prompt medical exam
        let vMedOrEmergency :=
          (Verdict.requireFact p.reliableObjectiveMedicalExpertise
            "Art5_1e:winterwerp_no_reliable_objective_medical_expertise"
            "Art5_1e:winterwerp_medical_expertise_fact").or
          (Verdict.requireEvaluative p.urgentEmergencyAdmissionPendingPromptMedicalExam
            "Art5_1e:winterwerp_no_urgent_emergency_justification"
            (.custom "Art5_1e:winterwerp_emergency_admission_exception"))
        Verdict.allOf [
          vMedOrEmergency,
          Verdict.requireEvaluative p.kindOrDegreeWarrantingCompulsoryConfinement
            "Art5_1e:winterwerp_disorder_not_warranting_confinement"
            (.custom "Art5_1e:winterwerp_severity_threshold")
        ]
      | .continuedDetention =>
        -- Three cumulative *Winterwerp v. the Netherlands* criteria (no emergency exception)
        Verdict.allOf [
          Verdict.requireFact p.reliableObjectiveMedicalExpertise
            "Art5_1e:winterwerp_no_reliable_objective_medical_expertise"
            "Art5_1e:winterwerp_medical_expertise_fact",
          Verdict.requireEvaluative p.kindOrDegreeWarrantingCompulsoryConfinement
            "Art5_1e:winterwerp_disorder_not_warranting_confinement"
            (.custom "Art5_1e:winterwerp_severity_threshold"),
          Verdict.requireFact p.persistenceOfDisorder
            "Art5_1e:winterwerp_disorder_not_persisting"
            "Art5_1e:winterwerp_persistence_fact"
        ]
    | .alcoholicOrDrugAddict danger lessSevere =>
      Verdict.allOf [
        Verdict.requireFact danger
          "Art5_1e:no_danger_to_public_or_own_safety"
          "Art5_1e:addiction_safety_danger_fact",
        Verdict.requireEvaluative lessSevere
          "Art5_1e:less_severe_measures_not_considered"
          (.custom "Art5_1e:addiction_last_resort")
      ]
    | .vagrant legallyVagrant =>
      Verdict.requireFact legallyVagrant
        "Art5_1e:vagrancy_not_legally_established"
        "Art5_1e:vagrancy_fact"
  | .groundF_immigrationExtradition limb =>
    match limb with
    | .preventUnauthorisedEntry entryNotYetAuthorised =>
      -- *Saadi v. UK* [GC] § 65 & *Suso Musa*: applies only while entry not yet authorised
      Verdict.requireFact entryNotYetAuthorised
        "Art5_1f:entry_already_authorised_first_limb_inapplicable"
        "Art5_1f:entry_authorisation_status_fact"
    | .deportationOrExtradition diligence prospect =>
      -- *Chahal v. UK* [GC] & *A. and Others v. UK* [GC]: due diligence + realistic prospect
      Verdict.allOf [
        Verdict.requireFact diligence
          "Art5_1f:deportation_proceedings_lack_due_diligence"
          "Art5_1f:due_diligence_fact",
        Verdict.requireFact prospect
          "Art5_1f:no_realistic_prospect_of_removal"
          "Art5_1f:realistic_prospect_of_removal_fact"
      ]

/-- Universal Art. 5 § 1 lawfulness and core *Saadi* non-arbitrariness checks
    applicable across ALL grounds and NEVER excused by Art. 15 (*Alparslan Altan*). -/
def evalArt5_1UniversalLawfulness (law : Art5_1Lawfulness) : Verdict :=
  Verdict.allOf [
    Verdict.requireFact law.procedurePrescribedByLaw
      "Art5_1:not_in_accordance_with_procedure_prescribed_by_law"
      "Art5_1:domestic_procedure_compliance_fact",
    Verdict.requireEvaluative law.qualityOfLawForeseeable
      "Art5_1:domestic_law_lacks_foreseeability_and_precision"
      .qualityOfLawForeseeability,
    Verdict.requireFact law.saadi.goodFaithNoDeception
      "Art5_1:arbitrary_bad_faith_or_deception_saadi"
      "Art5_1:saadi_good_faith_fact",
    Verdict.requireEvaluative law.saadi.closelyConnectedToGround
      "Art5_1:arbitrary_not_closely_connected_to_ground_saadi"
      (.custom "Art5_1:saadi_purpose_connection"),
    Verdict.requireFact law.saadi.appropriatePlaceAndConditions
      "Art5_1:arbitrary_inappropriate_place_or_conditions_saadi"
      "Art5_1:saadi_place_and_conditions_fact"
  ]

/-- Ground-scoped *Saadi v. UK* [GC] (§§ 70–74) duration and necessity requirements:
    - Grounds (b), (d), (e): both reasonable duration AND strict last-resort necessity.
    - Ground (f): reasonable duration ONLY (strict necessity NOT required per *Saadi* §§ 72–74).
    - Ground (a): sentence length not re-litigated under *Saadi* Principle 4.
    - Ground (c): pre-trial duration governed by Art. 5 § 3; preventive necessity in `groundC`. -/
def evalArt5_1GroundScopedSaadi (g : Art5Ground) (saadi : SaadiNonArbitrariness) : Verdict :=
  match g with
  | .groundA_conviction _ => Verdict.mkSat
  | .groundC_criminalSuspicionOrPrevention _ => Verdict.mkSat
  | .groundF_immigrationExtradition _ =>
    Verdict.requireEvaluative saadi.reasonableDurationForPurpose
      "Art5_1f:arbitrary_unreasonable_duration_saadi"
      (.custom "Art5_1:saadi_reasonable_duration")
  | .groundB_courtOrderOrObligation _ | .groundD_minor _ | .groundE_socialMedical _ =>
    Verdict.allOf [
      Verdict.requireEvaluative saadi.reasonableDurationForPurpose
        "Art5_1:arbitrary_unreasonable_duration_saadi"
        (.custom "Art5_1:saadi_reasonable_duration"),
      Verdict.requireEvaluative saadi.strictNecessityProportionality
        "Art5_1:arbitrary_lacks_strict_necessity_saadi"
        (.custom "Art5_1:saadi_strict_necessity_proportionality")
    ]
  | .outsideClosedList _ =>
    Verdict.requireEvaluative saadi.reasonableDurationForPurpose
      "Art5_1:arbitrary_unreasonable_duration_saadi"
      (.custom "Art5_1:saadi_reasonable_duration")

/-- Full Art. 5 § 1 lawfulness and ground-scoped *Saadi* non-arbitrariness check
    (never excused by Art. 15). -/
def evalArt5_1Lawfulness (g : Art5Ground) (law : Art5_1Lawfulness) : Verdict :=
  (evalArt5_1UniversalLawfulness law).and (evalArt5_1GroundScopedSaadi g law.saadi)

/-- Evaluate Art. 18 ulterior-purpose guard under *Merabishvili v. Georgia* [GC]
    (§§ 291–308, 353) and *Guide Art. 18* § 53 (kept separate from Art. 5 §§ 1–4 and Art. 5 § 5). -/
def evalArt18Guard (profile : Art18PurposeProfile) : Verdict :=
  match profile with
  | .none => Verdict.mkSat
  | .pluralityLegitimatePredominant => Verdict.mkSat
  | .singleUlterior => Verdict.mkViol "Art5+Art18:single_ulterior_purpose_detention"
  | .pluralityUlteriorPredominant =>
    Verdict.mkViol "Art5+Art18:predominant_ulterior_purpose_merabishvili"
  | .shiftedFromLegitimateToUlteriorPredominant =>
    Verdict.mkViol "Art5+Art18:predominant_purpose_shifted_to_ulterior_during_detention"
  | .pluralityPredominanceContested =>
    Verdict.mkOpenTexture .ulteriorPurposeProofArt18
  | .purposeUnknown =>
    Verdict.mkMissing "Art18:ulterior_purpose_factual_record"

/-- Core Art. 5 § 1 evaluation prior to the Art. 15 emergency derogation layer. -/
def evalArt5_1Core (r : Article5Reading) (g : Art5Ground) (law : Art5_1Lawfulness) : Verdict :=
  (evalArt5_1Ground r g).and (evalArt5_1Lawfulness g law)

/-- Cross-check *S., V. and A. v. Denmark* [GC] pure preventive detention (`purposeBringBeforeAuthority = .no`)
    against the actual Art. 5 § 3 posture and elapsed hours so prolonged (> 24h) or unreleased
    preventive detention without judicial purpose yields `.viol` under Art. 5 § 1(c) directly. -/
def evalArt5_1PreventivePostureConsistency (r : Article5Reading) (g : Art5Ground)
    (inp3 : Art5_3Input) : Verdict :=
  match g with
  | .groundC_criminalSuspicionOrPrevention p =>
    match p.limb with
    | .preventConcreteOffence =>
      match r.preventiveObligation, p.purposeBringBeforeAuthority with
      | .svaDenmarkStrictSpecific, .no =>
        let vHours :=
          match inp3.hoursBeforeOfficer with
          | none => Verdict.mkMissing "Art5_1c:sva_art5_3_hours_fact"
          | some h =>
            if h ≤ 24 then
              Verdict.mkSat
            else
              Verdict.mkViol "Art5_1c:sva_preventive_detention_exceeded_short_early_release_limit"
        let vReleased :=
          Verdict.requireEvaluative inp3.releasedPromptlyOnceRiskCeased
            "Art5_1c:sva_art5_3_not_released_promptly_once_risk_ceased"
            (.custom "Art5_1c:sva_art5_3_early_release_consistency")
        let vPosture :=
          match inp3.posture with
          | .releasedEarlyBeforeJudicialReviewNeeded =>
            if inp3.secondLimb.remandContinuedBeyondInitialAppearance then
              Verdict.mkViol "Art5_1c:sva_preventive_detention_inconsistent_with_continued_remand"
            else
              Verdict.mkSat
          | .detentionContinuingWithoutReview =>
            match inp3.hoursBeforeOfficer with
            | some h =>
              if h ≤ 24 then
                Verdict.mkOpenTexture (.custom "Art5_1c:sva_unreleased_preventive_detention_pending_risk_cessation")
              else
                Verdict.mkViol "Art5_1c:sva_unreleased_preventive_detention_without_judicial_purpose"
            | none =>
              Verdict.mkOpenTexture (.custom "Art5_1c:sva_unreleased_preventive_detention_pending_risk_cessation")
          | .broughtBeforeJudge => Verdict.mkSat
        Verdict.allOf [vHours, vReleased, vPosture]
      | _, _ => Verdict.mkSat
    | _ => Verdict.mkSat
  | _ => Verdict.mkSat

/-- Full Art. 5 § 1 evaluation: Art. 15 derogation (when explicitly covering Art. 5 § 1)
    can ONLY excuse a derogable ground shortfall (`evalArt5_1Ground` and *S., V. and A.*
    preventive early-release posture consistency); lawfulness, foreseeability, and *Saadi*
    non-arbitrariness remain intact (*Alparslan Altan*).
    Art. 18 is evaluated separately via `evalArt5WithArt18`. -/
def evalArt5_1 (r : Article5Reading) (c : Article5Case) : Verdict :=
  let vGround := (evalArt5_1Ground r c.ground).and
    (evalArt5_1PreventivePostureConsistency r c.ground c.art5_3)
  let vGroundAfterDerog := applyArt15Derogation vGround c.derogation c.derogation.derogatesArt5_1
  let vLaw := evalArt5_1Lawfulness c.ground c.lawfulness
  vGroundAfterDerog.and vLaw

/-- Evaluate Art. 5 § 2: prompt notification of reasons for arrest and charge in an
    understood language. -/
def evalArt5_2 (inp : Art5_2Input) : Verdict :=
  Verdict.allOf [
    Verdict.requireFact inp.informedOfReasonsAndCharge
      "Art5_2:not_informed_of_reasons_for_arrest_or_charge"
      "Art5_2:reasons_notification_fact",
    Verdict.requireEvaluative inp.informedPromptly
      "Art5_2:reasons_not_given_promptly"
      (.custom "Art5_2:promptness_of_reasons"),
    Verdict.requireFact inp.languageUnderstood
      "Art5_2:not_informed_in_understood_language"
      "Art5_2:language_understood_fact"
  ]

/-- Predicate: does this Art. 5 § 1 ground engage Art. 5 § 3?
    Art. 5 § 3 applies strictly to persons arrested or detained under Art. 5 § 1(c). -/
def isGroundC : Art5Ground → Bool
  | .groundC_criminalSuspicionOrPrevention _ => true
  | _ => false

/-- Art. 5 § 1(c) sub-ground regime governing Art. 5 § 3 promptness scrutiny
    (*Guide on Article 5* § 186; *S., V. and A. v. Denmark* [GC] §§ 133–134). -/
inductive Art5_3PromptnessRegime where
  /-- Criminal suspicion or post-offence flight under Art. 5 § 1(c): standard *Brogan* / *McKay*
      ceiling (`<= 48h` prima facie prompt, `49..96h` evaluative under standard reading, `> 96h`
      or `> 48h` strict prima facie excessive). -/
  | criminalSuspicion
  /-- Non-criminal preventive detention under Art. 5 § 1(c) second limb (*S., V. and A.* [GC],
      *Guide Art. 5* § 186): strictly shorter promptness scrutiny (`<= 12h` prima facie prompt,
      `13..24h` evaluative under standard reading, `> 24h` — or `> 12h` under strict reading —
      prima facie excessive, defeasible only by *Rigopoulos* material impossibility). -/
  | nonCriminalPreventive
  deriving DecidableEq, Repr

/-- Map an Art. 5 § 1(c) ground specification to its Art. 5 § 3 promptness regime. -/
def art5_3PromptnessRegimeOf (p : GroundCParams) : Art5_3PromptnessRegime :=
  match p.limb with
  | .reasonableSuspicionOfOffence => .criminalSuspicion
  | .preventFleeingAfterOffence   => .criminalSuspicion
  | .preventConcreteOffence       => .nonCriminalPreventive
  | .generalPreventiveDetention   => .nonCriminalPreventive

/-- Evaluate Art. 5 § 3 promptness of appearance or early release, parameterized by the
    Art. 5 § 1(c) sub-ground regime (`criminalSuspicion` vs. `nonCriminalPreventive`):
    - Criminal suspicion: `<= 48h` prima facie prompt, `49..96h` evaluative under standard
      reading, `> 96h` (or `> 48h` strict) prima facie violation defeasible ONLY by
      *Rigopoulos* wholly exceptional material impossibility.
    - Non-criminal preventive detention (*Guide Art. 5* § 186; *S., V. and A.* [GC]):
      strictly shorter promptness threshold — `<= 12h` prima facie prompt, `13..24h`
      evaluative under standard reading, `> 24h` (or `> 12h` strict) prima facie violation
      defeasible ONLY by *Rigopoulos* material impossibility.
    - Across all windows: unjustified avoidable delay violates Art. 5 § 3 even below the
      promptness threshold, and borderline avoidable delay yields evaluative open texture. -/
def evalArt5_3Promptness (r : Article5Reading) (regime : Art5_3PromptnessRegime)
    (hours : Option Nat)
    (intermediateEval : TriBool)
    (unjustifiedAvoidableDelay : TriBool)
    (whollyExceptionalMaterialImpossibility : TriBool) : Verdict :=
  let vDelay :=
    match unjustifiedAvoidableDelay with
    | .no => Verdict.mkSat
    | .yes => Verdict.mkViol "Art5_3:unjustified_avoidable_delay_before_judicial_officer"
    | .unknown => Verdict.mkOpenTexture (.custom "Art5_3:avoidable_delay_promptness_assessment")
  match hours with
  | none =>
    (Verdict.mkMissing "Art5_3:hours_before_judicial_officer_fact").and vDelay
  | some h =>
    let vCeiling :=
      match regime with
      | .criminalSuspicion =>
        match r.promptnessThreshold with
        | .standardFourDayCeiling =>
          if h ≤ 48 then
            Verdict.mkSat
          else if h ≤ 96 then
            Verdict.requireEvaluative intermediateEval
              "Art5_3:not_brought_promptly_in_intermediate_window"
              (.custom "Art5_3:promptness_49_to_96h_window")
          else
            Verdict.requireEvaluative whollyExceptionalMaterialImpossibility
              "Art5_3:exceeded_four_day_brogan_mckay_limit"
              (.custom "Art5_3:rigopoulos_wholly_exceptional_material_impossibility")
        | .strictFortyEightHourCeiling =>
          if h ≤ 48 then
            Verdict.mkSat
          else
            Verdict.requireEvaluative whollyExceptionalMaterialImpossibility
              "Art5_3:exceeded_strict_48h_promptness_limit"
              (.custom "Art5_3:rigopoulos_wholly_exceptional_material_impossibility")
      | .nonCriminalPreventive =>
        match r.promptnessThreshold with
        | .standardFourDayCeiling =>
          if h ≤ 12 then
            Verdict.mkSat
          else if h ≤ 24 then
            Verdict.requireEvaluative intermediateEval
              "Art5_3:preventive_detention_not_prompt_in_13_to_24h_window"
              (.custom "Art5_3:preventive_promptness_13_to_24h_window")
          else
            Verdict.requireEvaluative whollyExceptionalMaterialImpossibility
              "Art5_3:preventive_detention_exceeded_24h_promptness_limit_guide_186"
              (.custom "Art5_3:rigopoulos_wholly_exceptional_material_impossibility")
        | .strictFortyEightHourCeiling =>
          if h ≤ 12 then
            Verdict.mkSat
          else
            Verdict.requireEvaluative whollyExceptionalMaterialImpossibility
              "Art5_3:preventive_detention_exceeded_strict_12h_promptness_limit"
              (.custom "Art5_3:rigopoulos_wholly_exceptional_material_impossibility")
    vCeiling.and vDelay

/-- Evaluate judicial-officer qualification under Art. 5 § 3 first limb. -/
def evalArt5_3Officer : Art5_3OfficerKind → Verdict
  | .judge => Verdict.mkSat
  | .independentJudicialOfficer => Verdict.mkSat
  | .prosecutorWhoMayLaterProsecute =>
    Verdict.mkViol "Art5_3:prosecutor_who_may_later_prosecute_lacks_judicial_independence"
  | .executiveOrPoliceOfficer =>
    Verdict.mkViol "Art5_3:executive_or_police_officer_not_judicial_power"
  | .noneBrought =>
    Verdict.mkViol "Art5_3:never_brought_before_judge_or_judicial_officer"

/-- Evaluate the NON-DEROGABLE structural/substantive guarantees of Art. 5 § 3 first limb:
    judicial-officer independence (NEVER a prosecutor who may later prosecute), automatic
    review, in-person hearing, substantive merits review for and against detention, and
    binding release power (*Schiesser*, *Huber*, *McKay* [GC]).
    NEVER excused by `applyArt15Derogation`!
    Under `.detentionContinuingWithoutReview`, no officer has yet reviewed the detention,
    so promptness alone is evaluated via `evalArt5_3Promptness` (no premature `.viol`
    before the promptness window expires). -/
def evalArt5_3FirstLimbOfficerAndMerits (inp : Art5_3Input) : Verdict :=
  match inp.posture with
  | .broughtBeforeJudge =>
    Verdict.allOf [
      evalArt5_3Officer inp.officer,
      Verdict.requireFact inp.automaticReviewWithoutDetaineeApplication
        "Art5_3:judicial_review_not_automatic_mckay"
        "Art5_3:automatic_review_fact",
      Verdict.requireFact inp.officerHeardDetaineeInPerson
        "Art5_3:officer_did_not_hear_detainee_in_person"
        "Art5_3:in_person_hearing_fact",
      Verdict.requireEvaluative inp.reviewedLawfulnessAndMeritsForAndAgainst
        "Art5_3:officer_did_not_review_lawfulness_and_merits_mckay_schiesser"
        (.custom "Art5_3:substantive_merits_review_for_and_against"),
      Verdict.requireFact inp.officerHasPowerToOrderRelease
        "Art5_3:officer_lacks_binding_power_to_order_release"
        "Art5_3:power_to_order_release_fact",
      Verdict.requireFact inp.independentOfExecutiveAndParties
        "Art5_3:officer_not_independent_of_executive_and_parties"
        "Art5_3:officer_independence_fact"
    ]
  | .releasedEarlyBeforeJudicialReviewNeeded =>
    let vNoContinuedRemand :=
      if inp.secondLimb.remandContinuedBeyondInitialAppearance then
        Verdict.mkViol "Art5_3:inconsistent_early_release_with_continued_remand"
      else
        Verdict.mkSat
    Verdict.allOf [
      Verdict.requireEvaluative inp.releasedPromptlyOnceRiskCeased
        "Art5_3:not_released_promptly_once_risk_ceased_sva"
        (.custom "Art5_3:early_release_once_risk_ceased"),
      vNoContinuedRemand
    ]
  | .detentionContinuingWithoutReview =>
    Verdict.mkSat

/-- Evaluate Art. 5 § 3 first limb prior to any Art. 15 derogation layer. -/
def evalArt5_3FirstLimb (r : Article5Reading) (regime : Art5_3PromptnessRegime)
    (inp : Art5_3Input) : Verdict :=
  let vOfficerAndMerits := evalArt5_3FirstLimbOfficerAndMerits inp
  let vPromptness := evalArt5_3Promptness r regime inp.hoursBeforeOfficer
    inp.promptnessInIntermediateWindow
    inp.unjustifiedAvoidableDelay
    inp.whollyExceptionalMaterialImpossibility
  vOfficerAndMerits.and vPromptness

/-- Evaluate Art. 5 § 3 second limb: trial within a reasonable time or release pending
    trial, requiring relevant and sufficient reasons from the first remand decision
    (*Buzadji v. Moldova* [GC]). -/
def evalArt5_3SecondLimb (inp : Art5_3SecondLimb) : Verdict :=
  if !inp.remandContinuedBeyondInitialAppearance then
    Verdict.mkSat
  else
    Verdict.allOf [
      Verdict.requireEvaluative inp.reasonableSuspicionPersists
        "Art5_3:reasonable_suspicion_ceased_during_remand"
        .reasonableSuspicionArt5,
      Verdict.requireEvaluative inp.relevantAndSufficientReasons
        "Art5_3:lacks_relevant_and_sufficient_reasons_buzadji"
        (.custom "Art5_3:relevant_and_sufficient_reasons_buzadji"),
      Verdict.requireEvaluative inp.specialDiligenceInProceedings
        "Art5_3:remand_exceeded_reasonable_time_or_lacked_special_diligence"
        (.custom "Art5_3:reasonable_time_and_special_diligence"),
      Verdict.requireEvaluative inp.consideredAlternativeMeasures
        "Art5_3:alternative_guarantees_to_appear_not_considered"
        (.custom "Art5_3:alternative_bail_guarantees")
    ]

/-- Full Art. 5 § 3 evaluation (engaged specifically for Art. 5 § 1(c) detainees).
    Splits first-limb review into:
    - `vOfficerAndMerits`: judicial-officer independence (never a prosecutor who may later
      prosecute), automatic review, in-person hearing, substantive merits review, and binding
      release power — NEVER excused by `applyArt15Derogation`!
    - `vPromptness`: timing delay under `evalArt5_3Promptness` (sub-ground-scoped) — ONLY
      `vPromptness` is eligible for `applyArt15Derogation` when `derogatesArt5_3 = true`
      (*Brannigan and McBride v. UK*). -/
def evalArt5_3 (r : Article5Reading) (c : Article5Case) : Verdict :=
  match c.ground with
  | .groundC_criminalSuspicionOrPrevention p =>
    let regime := art5_3PromptnessRegimeOf p
    let vOfficerAndMerits := evalArt5_3FirstLimbOfficerAndMerits c.art5_3
    let vPromptnessRaw := evalArt5_3Promptness r regime c.art5_3.hoursBeforeOfficer
      c.art5_3.promptnessInIntermediateWindow
      c.art5_3.unjustifiedAvoidableDelay
      c.art5_3.whollyExceptionalMaterialImpossibility
    let vPromptness := applyArt15Derogation vPromptnessRaw c.derogation c.derogation.derogatesArt5_3
    let vSecond := evalArt5_3SecondLimb c.art5_3.secondLimb
    (vOfficerAndMerits.and vPromptness).and vSecond
  | _ => Verdict.mkSat

/-- Predicate: does *De Wilde* incorporated judicial review satisfy Art. 5 § 4?
    Applies ONLY when the Art. 5 § 1(a) conviction by a competent court AND sufficient
    causal link actually hold, the sentence is fixed-term, and no new lawfulness issues
    have arisen. -/
def isDeWildeIncorporatedReview (r : Article5Reading) (g : Art5Ground)
    (inp4 : Art5_4Input) : Bool :=
  match r.art5_4Review, g with
  | .deWildeIncorporatedForFixedSentence, .groundA_conviction p =>
    p.fixedTermSentence &&
    p.competentCourtConviction == .yes &&
    p.sufficientCausalLink == .yes &&
    !inp4.newLawfulnessIssuesArisen
  | _, _ => false

/-- Evaluate Art. 5 § 4: habeas corpus — accessible, adversarial (equality of arms),
    speedy judicial review of lawfulness with binding power to order release. -/
def evalArt5_4 (r : Article5Reading) (c : Article5Case) : Verdict :=
  if isDeWildeIncorporatedReview r c.ground c.art5_4 then
    Verdict.mkSat
  else
    Verdict.allOf [
      Verdict.requireFact c.art5_4.accessibleJudicialCourt
        "Art5_4:no_accessible_independent_court_for_habeas_corpus"
        "Art5_4:accessible_court_fact",
      Verdict.requireEvaluative c.art5_4.reviewCoversLawfulnessSubstantively
        "Art5_4:review_scope_insufficient_for_lawfulness"
        (.custom "Art5_4:substantive_lawfulness_review_scope"),
      Verdict.requireEvaluative c.art5_4.adversarialAndEqualityOfArms
        "Art5_4:proceedings_not_adversarial_or_lack_equality_of_arms"
        (.custom "Art5_4:adversarial_equality_of_arms"),
      Verdict.requireFact c.art5_4.powerToOrderBindingRelease
        "Art5_4:court_lacks_power_to_order_release"
        "Art5_4:binding_release_power_fact",
      Verdict.requireEvaluative c.art5_4.decidedSpeedily
        "Art5_4:lawfulness_not_decided_speedily"
        (.custom "Art5_4:speediness_of_review"),
      Verdict.requireEvaluative c.art5_4.periodicReviewWhenGroundMayChange
        "Art5_4:no_periodic_review_for_evolving_detention_ground"
        (.custom "Art5_4:periodic_review_interval")
    ]

/-- Evaluate Art. 5 § 5: enforceable domestic right to compensation triggered strictly by
    Art. 5 §§ 1–4 contravention. Preserves `.conf` collisions (never coerces `.conf` to
    `.sat`) and emits a single distinct Art. 5 § 5 dependency item (preserving `.openTexture`
    when `v1to4` has open texture) when `v1to4` is `.undet` and compensation is absent or
    unknown — NEVER re-returning `v1to4.uncertain` so `evalArticle5` never duplicates items. -/
def evalArt5_5 (v1to4 : Verdict) (inp5 : Art5_5Input) : Verdict :=
  match v1to4.status with
  | .conf =>
    if inp5.domesticBreachAcknowledged then
      v1to4.and (Verdict.requireFact inp5.enforceableCompensationRemedyExists
        "Art5_5:no_enforceable_right_to_compensation"
        "Art5_5:domestic_compensation_remedy_fact")
    else
      v1to4
  | .viol =>
    Verdict.requireFact inp5.enforceableCompensationRemedyExists
      "Art5_5:no_enforceable_right_to_compensation"
      "Art5_5:domestic_compensation_remedy_fact"
  | .sat =>
    if inp5.domesticBreachAcknowledged then
      Verdict.requireFact inp5.enforceableCompensationRemedyExists
        "Art5_5:no_enforceable_right_to_compensation"
        "Art5_5:domestic_compensation_remedy_fact"
    else
      Verdict.mkSat
  | .undet =>
    if inp5.domesticBreachAcknowledged then
      Verdict.requireFact inp5.enforceableCompensationRemedyExists
        "Art5_5:no_enforceable_right_to_compensation"
        "Art5_5:domestic_compensation_remedy_fact"
    else
      let depItem : UncertaintyItem :=
        if v1to4.hasOpenTexture then
          .openTexture (.custom "Art5_5:compensation_dependency_on_art5_1_to_4_outcome")
        else
          .missingFact "Art5_5:compensation_dependency_on_art5_1_to_4_outcome"
      match inp5.enforceableCompensationRemedyExists with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkUndet depItem
      | .unknown =>
        Verdict.mkUndet depItem [.missingFact "Art5_5:domestic_compensation_remedy_fact"]

/-- Order-preserving structurally recursive list deduplication. -/
private def dedupAux {α : Type} [BEq α] : List α → List α → List α
  | [], acc => acc.reverse
  | x :: xs, acc =>
    if acc.contains x then dedupAux xs acc else dedupAux xs (x :: acc)

private def dedupList {α : Type} [BEq α] (l : List α) : List α :=
  dedupAux l []

private theorem dedupAux_ne_nil {α : Type} [BEq α] (ys : List α) :
    ∀ acc : List α, acc ≠ [] → dedupAux ys acc ≠ [] := by
  induction ys with
  | nil =>
    intro acc hacc
    simpa [dedupAux] using hacc
  | cons y ys ih =>
    intro acc hacc
    unfold dedupAux
    split
    · exact ih acc hacc
    · exact ih (y :: acc) (List.cons_ne_nil _ _)

private theorem dedupList_ne_nil {α : Type} [BEq α] {l : List α} (h : l ≠ []) :
    dedupList l ≠ [] := by
  cases l with
  | nil => exact absurd rfl h
  | cons x xs =>
    unfold dedupList dedupAux
    simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
    exact dedupAux_ne_nil xs [x] (List.cons_ne_nil _ _)

/-- Proof-carrying deduplication of violation and uncertainty lists, preserving `status`
    and `WellFormedFields` so shared Art. 15 derogation reasons across Art. 5 §§ 1 and 3
    never duplicate in combined verdicts. -/
def dedupVerdict (v : Verdict) : Verdict :=
  let vs := dedupList v.violations
  let us := dedupList v.uncertain
  have hwf : WellFormedFields v.status vs us v.collisions := by
    rcases v with ⟨st, viols, undets, cols, hw⟩
    cases st <;> simp only [WellFormedFields] at hw ⊢
    · rcases hw with ⟨hv, hu, hc⟩
      exact ⟨by simp [vs, hv, dedupList, dedupAux], by simp [us, hu, dedupList, dedupAux], hc⟩
    · exact ⟨dedupList_ne_nil hw.1, hw.2⟩
    · exact ⟨by simp [vs, hw.1, dedupList, dedupAux], dedupList_ne_nil hw.2.1, hw.2.2⟩
    · exact hw
  ⟨v.status, vs, us, v.collisions, hwf⟩

/-- Combined evaluation of Art. 5 §§ 1–4 strictly (excluding Art. 18, assuming deprivation),
    with deduplicated violation and uncertainty lists. -/
def evalArt5_1To4 (r : Article5Reading) (c : Article5Case) : Verdict :=
  dedupVerdict <| Verdict.allOf [
    evalArt5_1 r c,
    evalArt5_2 c.art5_2,
    evalArt5_3 r c,
    evalArt5_4 r c
  ]

/-- End-to-end Article 5 evaluation integrating threshold classification with Art. 5 §§ 1–5
    (strictly Art. 5; Art. 18 is evaluated separately via `evalArt5WithArt18`),
    with deduplicated violation and uncertainty lists. -/
def evalArticle5 (r : Article5Reading) (c : Article5Case) : Verdict :=
  match classifyLibertyDeprivation r c.measure c.validConsent with
  | .noRestrictionValidConsent => Verdict.mkSat
  | .restrictionOnMovementP4Art2 => Verdict.mkSat
  | .undetermined item => Verdict.mkUndet item
  | .deprivationArt5 =>
    let v1to4 := evalArt5_1To4 r c
    let v5 := evalArt5_5 v1to4 c.art5_5
    dedupVerdict (v1to4.and v5)

/-- Combined Art. 5 + Art. 18 (*Merabishvili v. Georgia* [GC]) evaluation: keeps Art. 18
    cleanly separate from Art. 5 §§ 1–4 and Art. 5 § 5, and is never excused by Art. 15. -/
def evalArt5WithArt18 (r : Article5Reading) (c : Article5Case) : Verdict :=
  match classifyLibertyDeprivation r c.measure c.validConsent with
  | .noRestrictionValidConsent => Verdict.mkSat
  | .restrictionOnMovementP4Art2 => Verdict.mkSat
  | .undetermined item => Verdict.mkUndet item
  | .deprivationArt5 =>
    (evalArticle5 r c).and (evalArt18Guard c.art18Purpose)

/-! ### 6. Internal Proof Helpers (Conflict-Freedom & Violation Propagation) -/

private theorem statusTag_and_ne_conf {a b : StatusTag} (ha : a ≠ .conf) (hb : b ≠ .conf) :
    StatusTag.and a b ≠ .conf := by
  cases a <;> cases b <;> simp [StatusTag.and] at ha hb ⊢

private theorem statusTag_or_ne_conf {a b : StatusTag} (ha : a ≠ .conf) (hb : b ≠ .conf) :
    StatusTag.or a b ≠ .conf := by
  cases a <;> cases b <;> simp [StatusTag.or] at ha hb ⊢

private theorem verdict_and_ne_conf {v1 v2 : Verdict}
    (h1 : v1.status ≠ .conf) (h2 : v2.status ≠ .conf) :
    (v1.and v2).status ≠ .conf :=
  statusTag_and_ne_conf h1 h2

private theorem verdict_or_ne_conf {v1 v2 : Verdict}
    (h1 : v1.status ≠ .conf) (h2 : v2.status ≠ .conf) :
    (v1.or v2).status ≠ .conf := by
  rw [verdict_or_status]
  exact statusTag_or_ne_conf h1 h2

private theorem verdict_and_viol_left {v1 v2 : Verdict}
    (h1 : v1.status = .viol) (h2 : v2.status ≠ .conf) :
    (v1.and v2).status = .viol := by
  rw [verdict_and_status, h1]
  cases h : v2.status with
  | conf => exact absurd h h2
  | sat | viol | undet => rfl

private theorem verdict_and_viol_right {v1 v2 : Verdict}
    (h1 : v1.status ≠ .conf) (h2 : v2.status = .viol) :
    (v1.and v2).status = .viol := by
  rw [verdict_and_status, h2]
  cases h : v1.status with
  | conf => exact absurd h h1
  | sat | viol | undet => rfl

private theorem requireFact_ne_conf (tb : TriBool) (vc ml : String) :
    (Verdict.requireFact tb vc ml).status ≠ .conf := by
  cases tb <;> simp [Verdict.requireFact, Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]

private theorem requireEvaluative_ne_conf (tb : TriBool) (vc : String) (reason : OpenTextureReason) :
    (Verdict.requireEvaluative tb vc reason).status ≠ .conf := by
  cases tb <;> simp [Verdict.requireEvaluative, Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]

private theorem verdict_allOf_ne_conf : ∀ (vs : List Verdict),
    (∀ v ∈ vs, v.status ≠ .conf) → (Verdict.allOf vs).status ≠ .conf
  | [], _ => by simp [Verdict.allOf, Verdict.mkSat]
  | [v], h => h v (by simp)
  | v :: v' :: rest, h => by
    simp only [Verdict.allOf]
    apply verdict_and_ne_conf
    · exact h v (by simp)
    · exact verdict_allOf_ne_conf (v' :: rest) (fun x hx => h x (by simp [hx]))

private theorem evalArt5_1Ground_ne_conf (r : Article5Reading) (g : Art5Ground) :
    (evalArt5_1Ground r g).status ≠ .conf := by
  cases g with
  | outsideClosedList _ => simp [evalArt5_1Ground, Verdict.mkViol]
  | groundA_conviction p =>
    unfold evalArt5_1Ground
    apply verdict_allOf_ne_conf
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact requireFact_ne_conf _ _ _
    · exact requireEvaluative_ne_conf _ _ _
  | groundB_courtOrderOrObligation limb =>
    unfold evalArt5_1Ground
    cases limb with
    | courtOrderNonCompliance p =>
      apply verdict_allOf_ne_conf
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact requireFact_ne_conf _ _ _
      · exact requireFact_ne_conf _ _ _
      · exact requireFact_ne_conf _ _ _
      · exact requireEvaluative_ne_conf _ _ _
    | statutoryObligationFulfilment p =>
      apply verdict_allOf_ne_conf
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact requireFact_ne_conf _ _ _
      · exact requireFact_ne_conf _ _ _
      · exact requireFact_ne_conf _ _ _
      · exact requireEvaluative_ne_conf _ _ _
  | groundC_criminalSuspicionOrPrevention p =>
    rcases p with ⟨limb, pba, rs, cso, sn, rpr, dnp⟩
    cases limb with
    | generalPreventiveDetention => simp [evalArt5_1Ground, Verdict.mkViol]
    | reasonableSuspicionOfOffence =>
      unfold evalArt5_1Ground
      apply verdict_allOf_ne_conf
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact requireFact_ne_conf _ _ _
      · exact requireEvaluative_ne_conf _ _ _
    | preventConcreteOffence =>
      rcases r with ⟨k, po, t, rev⟩
      have hCore : (Verdict.allOf [
        Verdict.requireFact cso
          "Art5_1c:offence_not_concrete_and_specific"
          "Art5_1c:concrete_specific_offence_fact",
        Verdict.requireEvaluative sn
          "Art5_1c:preventive_detention_not_strictly_necessary"
          (.custom "Art5_1c:preventive_necessity_sva_denmark")
      ]).status ≠ .conf := by
        apply verdict_allOf_ne_conf
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact requireFact_ne_conf _ _ _
        · exact requireEvaluative_ne_conf _ _ _
      have hSva : (Verdict.allOf [
        Verdict.requireFact rpr
          "Art5_1c:sva_preventive_detention_not_released_early_once_risk_ceased"
          "Art5_1c:sva_early_release_fact",
        Verdict.requireEvaluative dnp
          "Art5_1c:sva_preventive_detention_prolonged_beyond_short_risk_window"
          (.custom "Art5_1c:sva_short_preventive_duration_limit")
      ]).status ≠ .conf := by
        apply verdict_allOf_ne_conf
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact requireFact_ne_conf _ _ _
        · exact requireEvaluative_ne_conf _ _ _
      cases po with
      | svaDenmarkStrictSpecific =>
        cases pba with
        | yes => simpa [evalArt5_1Ground] using hCore
        | no => exact verdict_and_ne_conf hCore hSva
        | unknown =>
          exact verdict_and_ne_conf hCore
            (verdict_or_ne_conf (by simp [Verdict.mkMissing, Verdict.mkUndet]) hSva)
      | classicLawlessCriminalProceedings =>
        exact verdict_and_ne_conf hCore (requireFact_ne_conf _ _ _)
    | preventFleeingAfterOffence =>
      unfold evalArt5_1Ground
      apply verdict_allOf_ne_conf
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact requireFact_ne_conf _ _ _
      · exact requireEvaluative_ne_conf _ _ _
      · exact requireEvaluative_ne_conf _ _ _
  | groundD_minor p =>
    rcases p with ⟨im, limb, lo, aef, sip⟩
    have hBase : (Verdict.allOf [
      Verdict.requireFact im "Art5_1d:detainee_is_not_a_minor" "Art5_1d:minor_age_fact",
      Verdict.requireFact lo "Art5_1d:no_lawful_order" "Art5_1d:lawful_order_fact"
    ]).status ≠ .conf := by
      apply verdict_allOf_ne_conf
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact requireFact_ne_conf _ _ _
    cases limb with
    | bringBeforeCompetentAuthority => simpa [evalArt5_1Ground] using hBase
    | educationalSupervision =>
      exact verdict_and_ne_conf hBase
        (verdict_or_ne_conf (requireFact_ne_conf _ _ _) (requireEvaluative_ne_conf _ _ _))
  | groundE_socialMedical cat =>
    unfold evalArt5_1Ground
    cases cat with
    | infectiousDisease s l =>
      apply verdict_allOf_ne_conf
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact requireFact_ne_conf _ _ _
      · exact requireEvaluative_ne_conf _ _ _
    | unsoundMind p =>
      rcases p with ⟨st, m, d, per, em⟩
      cases st with
      | emergencyAdmission =>
        apply verdict_allOf_ne_conf
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact verdict_or_ne_conf (requireFact_ne_conf _ _ _) (requireEvaluative_ne_conf _ _ _)
        · exact requireEvaluative_ne_conf _ _ _
      | continuedDetention =>
        apply verdict_allOf_ne_conf
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact requireFact_ne_conf _ _ _
        · exact requireEvaluative_ne_conf _ _ _
        · exact requireFact_ne_conf _ _ _
    | alcoholicOrDrugAddict d l =>
      apply verdict_allOf_ne_conf
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact requireFact_ne_conf _ _ _
      · exact requireEvaluative_ne_conf _ _ _
    | vagrant v => exact requireFact_ne_conf _ _ _
  | groundF_immigrationExtradition limb =>
    unfold evalArt5_1Ground
    cases limb with
    | preventUnauthorisedEntry e => exact requireFact_ne_conf _ _ _
    | deportationOrExtradition d p =>
      apply verdict_allOf_ne_conf
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact requireFact_ne_conf _ _ _

private theorem evalArt5_1UniversalLawfulness_ne_conf (law : Art5_1Lawfulness) :
    (evalArt5_1UniversalLawfulness law).status ≠ .conf := by
  unfold evalArt5_1UniversalLawfulness
  apply verdict_allOf_ne_conf
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact requireFact_ne_conf _ _ _
  · exact requireEvaluative_ne_conf _ _ _
  · exact requireFact_ne_conf _ _ _
  · exact requireEvaluative_ne_conf _ _ _
  · exact requireFact_ne_conf _ _ _

private theorem evalArt5_1GroundScopedSaadi_ne_conf (g : Art5Ground) (s : SaadiNonArbitrariness) :
    (evalArt5_1GroundScopedSaadi g s).status ≠ .conf := by
  unfold evalArt5_1GroundScopedSaadi
  cases g with
  | groundA_conviction _ => simp [Verdict.mkSat]
  | groundC_criminalSuspicionOrPrevention _ => simp [Verdict.mkSat]
  | groundF_immigrationExtradition _ => exact requireEvaluative_ne_conf _ _ _
  | outsideClosedList _ => exact requireEvaluative_ne_conf _ _ _
  | groundB_courtOrderOrObligation _ | groundD_minor _ | groundE_socialMedical _ =>
    apply verdict_allOf_ne_conf
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact requireEvaluative_ne_conf _ _ _

private theorem evalArt5_1Lawfulness_ne_conf (g : Art5Ground) (law : Art5_1Lawfulness) :
    (evalArt5_1Lawfulness g law).status ≠ .conf :=
  verdict_and_ne_conf (evalArt5_1UniversalLawfulness_ne_conf law)
    (evalArt5_1GroundScopedSaadi_ne_conf g law.saadi)

private theorem evalArt18Guard_ne_conf (u : Art18PurposeProfile) :
    (evalArt18Guard u).status ≠ .conf := by
  cases u <;> simp [evalArt18Guard, Verdict.mkSat, Verdict.mkViol,
    Verdict.mkOpenTexture, Verdict.mkMissing, Verdict.mkUndet]

private theorem evalArt15Validity_ne_conf (d : Art15DerogationContext) :
    (evalArt15Validity d).status ≠ .conf := by
  unfold evalArt15Validity
  split
  · simp [Verdict.mkViol]
  · apply verdict_allOf_ne_conf
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact requireFact_ne_conf _ _ _
    · exact requireEvaluative_ne_conf _ _ _
    · exact requireFact_ne_conf _ _ _
    · exact requireFact_ne_conf _ _ _
    · exact requireEvaluative_ne_conf _ _ _

private theorem applyArt15Derogation_ne_conf (v : Verdict) (d : Art15DerogationContext)
    (cov : Bool) (hv : v.status ≠ .conf) :
    (applyArt15Derogation v d cov).status ≠ .conf := by
  unfold applyArt15Derogation
  split
  · exact hv
  · have hd := evalArt15Validity_ne_conf d
    split
    · exact hv
    · exact hv
    · dsimp only
      split
      · simp [Verdict.mkSat]
      · exact verdict_and_ne_conf hv hd
      · split
        · exact hv
        · simp [Verdict.mkUndet]
      · exact verdict_and_ne_conf hv hd
    · dsimp only
      split
      · simp [Verdict.mkSat]
      · exact hv
      · exact verdict_and_ne_conf hv hd
      · exact verdict_and_ne_conf hv hd

private theorem evalArt5_1PreventivePostureConsistency_ne_conf (r : Article5Reading)
    (g : Art5Ground) (inp3 : Art5_3Input) :
    (evalArt5_1PreventivePostureConsistency r g inp3).status ≠ .conf := by
  rcases r with ⟨k, po, t, rev⟩
  unfold evalArt5_1PreventivePostureConsistency
  cases g with
  | groundC_criminalSuspicionOrPrevention p =>
    rcases p with ⟨limb, pba, rs, cso, sn, rpr, dnp⟩
    cases limb with
    | preventConcreteOffence =>
      cases po with
      | svaDenmarkStrictSpecific =>
        cases pba with
        | no =>
          simp only
          apply verdict_allOf_ne_conf
          intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · split
            · simp [Verdict.mkMissing, Verdict.mkUndet]
            · split <;> simp [Verdict.mkSat, Verdict.mkViol]
          · exact requireEvaluative_ne_conf _ _ _
          · split
            · split <;> simp [Verdict.mkViol, Verdict.mkSat]
            · split
              · split <;> simp [Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.mkViol]
              · simp [Verdict.mkOpenTexture, Verdict.mkUndet]
            · simp [Verdict.mkSat]
        | yes | unknown => simp [Verdict.mkSat]
      | classicLawlessCriminalProceedings => simp [Verdict.mkSat]
    | reasonableSuspicionOfOffence | preventFleeingAfterOffence | generalPreventiveDetention =>
      simp [Verdict.mkSat]
  | groundA_conviction _ | groundB_courtOrderOrObligation _ | groundD_minor _
    | groundE_socialMedical _ | groundF_immigrationExtradition _ | outsideClosedList _ =>
    simp [Verdict.mkSat]

private theorem evalArt5_1_ne_conf (r : Article5Reading) (c : Article5Case) :
    (evalArt5_1 r c).status ≠ .conf :=
  verdict_and_ne_conf
    (applyArt15Derogation_ne_conf _ _ _
      (verdict_and_ne_conf (evalArt5_1Ground_ne_conf r c.ground)
        (evalArt5_1PreventivePostureConsistency_ne_conf r c.ground c.art5_3)))
    (evalArt5_1Lawfulness_ne_conf c.ground c.lawfulness)

private theorem evalArt5_2_ne_conf (inp : Art5_2Input) :
    (evalArt5_2 inp).status ≠ .conf := by
  unfold evalArt5_2
  apply verdict_allOf_ne_conf
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact requireFact_ne_conf _ _ _
  · exact requireEvaluative_ne_conf _ _ _
  · exact requireFact_ne_conf _ _ _

private theorem evalArt5_3Officer_ne_conf (o : Art5_3OfficerKind) :
    (evalArt5_3Officer o).status ≠ .conf := by
  cases o <;> simp [evalArt5_3Officer, Verdict.mkSat, Verdict.mkViol]

private theorem evalArt5_3Promptness_ne_conf (r : Article5Reading) (reg : Art5_3PromptnessRegime)
    (h : Option Nat) (ie ud imp : TriBool) :
    (evalArt5_3Promptness r reg h ie ud imp).status ≠ .conf := by
  rcases r with ⟨k, p, t, rev⟩
  unfold evalArt5_3Promptness
  have hDelay : (match ud with
    | .no => Verdict.mkSat
    | .yes => Verdict.mkViol "Art5_3:unjustified_avoidable_delay_before_judicial_officer"
    | .unknown => Verdict.mkOpenTexture (.custom "Art5_3:avoidable_delay_promptness_assessment")).status ≠ .conf := by
    cases ud <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]
  cases h with
  | none =>
    exact verdict_and_ne_conf (by simp [Verdict.mkMissing, Verdict.mkUndet]) hDelay
  | some n =>
    apply verdict_and_ne_conf _ hDelay
    cases reg with
    | criminalSuspicion =>
      cases t with
      | standardFourDayCeiling =>
        simp only
        split
        · simp [Verdict.mkSat]
        · split
          · exact requireEvaluative_ne_conf _ _ _
          · exact requireEvaluative_ne_conf _ _ _
      | strictFortyEightHourCeiling =>
        simp only
        split
        · simp [Verdict.mkSat]
        · exact requireEvaluative_ne_conf _ _ _
    | nonCriminalPreventive =>
      cases t with
      | standardFourDayCeiling =>
        simp only
        split
        · simp [Verdict.mkSat]
        · split
          · exact requireEvaluative_ne_conf _ _ _
          · exact requireEvaluative_ne_conf _ _ _
      | strictFortyEightHourCeiling =>
        simp only
        split
        · simp [Verdict.mkSat]
        · exact requireEvaluative_ne_conf _ _ _

private theorem evalArt5_3FirstLimbOfficerAndMerits_ne_conf (inp : Art5_3Input) :
    (evalArt5_3FirstLimbOfficerAndMerits inp).status ≠ .conf := by
  unfold evalArt5_3FirstLimbOfficerAndMerits
  cases inp.posture with
  | broughtBeforeJudge =>
    apply verdict_allOf_ne_conf
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact evalArt5_3Officer_ne_conf _
    · exact requireFact_ne_conf _ _ _
    · exact requireFact_ne_conf _ _ _
    · exact requireEvaluative_ne_conf _ _ _
    · exact requireFact_ne_conf _ _ _
    · exact requireFact_ne_conf _ _ _
  | releasedEarlyBeforeJudicialReviewNeeded =>
    apply verdict_allOf_ne_conf
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact requireEvaluative_ne_conf _ _ _
    · split <;> simp [Verdict.mkViol, Verdict.mkSat]
  | detentionContinuingWithoutReview =>
    simp [Verdict.mkSat]

private theorem evalArt5_3SecondLimb_ne_conf (inp : Art5_3SecondLimb) :
    (evalArt5_3SecondLimb inp).status ≠ .conf := by
  unfold evalArt5_3SecondLimb
  split
  · simp [Verdict.mkSat]
  · apply verdict_allOf_ne_conf
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact requireEvaluative_ne_conf _ _ _

private theorem evalArt5_3_ne_conf (r : Article5Reading) (c : Article5Case) :
    (evalArt5_3 r c).status ≠ .conf := by
  unfold evalArt5_3
  cases c.ground with
  | groundC_criminalSuspicionOrPrevention p =>
    exact verdict_and_ne_conf
      (verdict_and_ne_conf
        (evalArt5_3FirstLimbOfficerAndMerits_ne_conf c.art5_3)
        (applyArt15Derogation_ne_conf _ _ _ (evalArt5_3Promptness_ne_conf r _ _ _ _ _)))
      (evalArt5_3SecondLimb_ne_conf c.art5_3.secondLimb)
  | groundA_conviction _ | groundB_courtOrderOrObligation _ | groundD_minor _
    | groundE_socialMedical _ | groundF_immigrationExtradition _ | outsideClosedList _ =>
    simp [Verdict.mkSat]

private theorem evalArt5_4_ne_conf (r : Article5Reading) (c : Article5Case) :
    (evalArt5_4 r c).status ≠ .conf := by
  unfold evalArt5_4
  split
  · simp [Verdict.mkSat]
  · apply verdict_allOf_ne_conf
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact requireFact_ne_conf _ _ _
    · exact requireEvaluative_ne_conf _ _ _
    · exact requireEvaluative_ne_conf _ _ _
    · exact requireFact_ne_conf _ _ _
    · exact requireEvaluative_ne_conf _ _ _
    · exact requireEvaluative_ne_conf _ _ _

private theorem evalArt5_1To4_ne_conf (r : Article5Reading) (c : Article5Case) :
    (evalArt5_1To4 r c).status ≠ .conf := by
  unfold evalArt5_1To4
  apply verdict_allOf_ne_conf
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact evalArt5_1_ne_conf r c
  · exact evalArt5_2_ne_conf c.art5_2
  · exact evalArt5_3_ne_conf r c
  · exact evalArt5_4_ne_conf r c

private theorem evalArt5_5_ne_conf (v1to4 : Verdict) (inp5 : Art5_5Input)
    (hv : v1to4.status ≠ .conf) :
    (evalArt5_5 v1to4 inp5).status ≠ .conf := by
  unfold evalArt5_5
  cases hst : v1to4.status with
  | conf => exact absurd hst hv
  | viol =>
    simp only
    exact requireFact_ne_conf _ _ _
  | sat =>
    simp only
    split
    · exact requireFact_ne_conf _ _ _
    · simp [Verdict.mkSat]
  | undet =>
    simp only
    split
    · exact requireFact_ne_conf _ _ _
    · cases inp5.enforceableCompensationRemedyExists with
      | yes => simp [Verdict.mkSat]
      | no => simp [Verdict.mkUndet]
      | unknown => simp [Verdict.mkUndet]

private theorem evalArticle5_ne_conf (r : Article5Reading) (c : Article5Case) :
    (evalArticle5 r c).status ≠ .conf := by
  unfold evalArticle5
  cases classifyLibertyDeprivation r c.measure c.validConsent with
  | noRestrictionValidConsent => simp [Verdict.mkSat]
  | restrictionOnMovementP4Art2 => simp [Verdict.mkSat]
  | undetermined _ => simp [Verdict.mkUndet]
  | deprivationArt5 =>
    have h14 := evalArt5_1To4_ne_conf r c
    exact verdict_and_ne_conf h14 (evalArt5_5_ne_conf _ c.art5_5 h14)

/-! ### 7. Canonical Helper Constructors & Landmark ECtHR Scenarios -/

/-- Baseline lawful & non-arbitrary Art. 5 § 1 compliance record. -/
def fullyLawfulArt5_1 : Art5_1Lawfulness :=
  { procedurePrescribedByLaw := .yes
    qualityOfLawForeseeable  := .yes
    saadi :=
      { goodFaithNoDeception           := .yes
        closelyConnectedToGround       := .yes
        appropriatePlaceAndConditions  := .yes
        reasonableDurationForPurpose   := .yes
        strictNecessityProportionality := .yes } }

/-- Baseline compliant Art. 5 § 2 record. -/
def compliantArt5_2 : Art5_2Input :=
  { informedOfReasonsAndCharge := .yes
    informedPromptly           := .yes
    languageUnderstood         := .yes }

/-- Baseline compliant Art. 5 § 3 record (brought in 24h before independent judge). -/
def compliantArt5_3 : Art5_3Input :=
  { posture                                   := .broughtBeforeJudge
    officer                                   := .judge
    hoursBeforeOfficer                        := some 24
    promptnessInIntermediateWindow            := .yes
    unjustifiedAvoidableDelay                 := .no
    whollyExceptionalMaterialImpossibility    := .no
    releasedPromptlyOnceRiskCeased            := .yes
    automaticReviewWithoutDetaineeApplication := .yes
    officerHeardDetaineeInPerson              := .yes
    reviewedLawfulnessAndMeritsForAndAgainst  := .yes
    officerHasPowerToOrderRelease             := .yes
    independentOfExecutiveAndParties          := .yes
    secondLimb                                := { remandContinuedBeyondInitialAppearance := false } }

/-- Baseline compliant Art. 5 § 4 habeas corpus record. -/
def compliantArt5_4 : Art5_4Input :=
  { newLawfulnessIssuesArisen           := false
    accessibleJudicialCourt             := .yes
    reviewCoversLawfulnessSubstantively := .yes
    adversarialAndEqualityOfArms        := .yes
    powerToOrderBindingRelease          := .yes
    decidedSpeedily                     := .yes
    periodicReviewWhenGroundMayChange   := .yes }

/-- Baseline compliant Art. 5 § 5 compensation remedy record. -/
def compliantArt5_5 : Art5_5Input :=
  { domesticBreachAcknowledged          := false
    enforceableCompensationRemedyExists := .yes }

/-- Landmark scenario: *Austin and Others v. UK* [GC] (2012) — 7-hour Oxford Circus
    police public-order cordon carried out in good faith, strictly necessary, least intrusive. -/
def austinKettlingCase : Article5Case :=
  { measure      := .kettlingPublicOrderCordon .yes .clearDeprivation
    validConsent := .no
    ground       := .outsideClosedList "public_order_crowd_control_cordon"
    lawfulness   := fullyLawfulArt5_1
    art5_2       := compliantArt5_2
    art5_3       := compliantArt5_3
    art5_4       := compliantArt5_4
    art5_5       := compliantArt5_5 }

/-- Landmark scenario: *Brogan and Others v. UK* [Plenary] (1988) — Art. 5 § 1(c) arrest
    detained 4 days 6 hours (102 hours) without being brought before a judge, no Art. 15 derogation. -/
def broganCase : Article5Case :=
  { measure      := .clearDeprivation
    validConsent := .no
    ground       := .groundC_criminalSuspicionOrPrevention
      { limb                               := .reasonableSuspicionOfOffence
        purposeBringBeforeAuthority        := .yes
        reasonableSuspicion                := .yes
        concreteAndSpecificOffence         := .yes
        strictlyNecessaryAndLeastIntrusive := .yes }
    lawfulness   := fullyLawfulArt5_1
    derogation   := noDerogation
    art5_2       := compliantArt5_2
    art5_3       :=
      { posture                                   := .detentionContinuingWithoutReview
        officer                                   := .noneBrought
        hoursBeforeOfficer                        := some 102
        promptnessInIntermediateWindow            := .no
        unjustifiedAvoidableDelay                 := .yes
        whollyExceptionalMaterialImpossibility    := .no
        releasedPromptlyOnceRiskCeased            := .no
        automaticReviewWithoutDetaineeApplication := .no
        officerHeardDetaineeInPerson              := .no
        reviewedLawfulnessAndMeritsForAndAgainst  := .no
        officerHasPowerToOrderRelease             := .no
        independentOfExecutiveAndParties          := .no
        secondLimb                                := { remandContinuedBeyondInitialAppearance := false } }
    art5_4       := compliantArt5_4
    art5_5       := { domesticBreachAcknowledged := false, enforceableCompensationRemedyExists := .no } }

/-- Landmark scenario: *McKay v. UK* [GC] (2006) — Art. 5 § 1(c) detainee brought within
    40 hours before independent magistrate with automatic review, merits scrutiny, and
    binding power to order release. -/
def mckayCase : Article5Case :=
  { measure      := .clearDeprivation
    validConsent := .no
    ground       := .groundC_criminalSuspicionOrPrevention
      { limb                               := .reasonableSuspicionOfOffence
        purposeBringBeforeAuthority        := .yes
        reasonableSuspicion                := .yes
        concreteAndSpecificOffence         := .yes
        strictlyNecessaryAndLeastIntrusive := .yes }
    lawfulness   := fullyLawfulArt5_1
    derogation   := noDerogation
    art5_2       := compliantArt5_2
    art5_3       :=
      { posture                                   := .broughtBeforeJudge
        officer                                   := .judge
        hoursBeforeOfficer                        := some 40
        promptnessInIntermediateWindow            := .yes
        unjustifiedAvoidableDelay                 := .no
        whollyExceptionalMaterialImpossibility    := .no
        releasedPromptlyOnceRiskCeased            := .yes
        automaticReviewWithoutDetaineeApplication := .yes
        officerHeardDetaineeInPerson              := .yes
        reviewedLawfulnessAndMeritsForAndAgainst  := .yes
        officerHasPowerToOrderRelease             := .yes
        independentOfExecutiveAndParties          := .yes
        secondLimb :=
          { remandContinuedBeyondInitialAppearance := true
            reasonableSuspicionPersists            := .yes
            relevantAndSufficientReasons           := .yes
            specialDiligenceInProceedings          := .yes
            consideredAlternativeMeasures          := .yes } }
    art5_4       := compliantArt5_4
    art5_5       := compliantArt5_5 }

/-- Landmark scenario: *Buzadji v. Moldova* [GC] (2016) — Art. 5 § 1(c) pre-trial detention
    ordered on reasonable suspicion alone without relevant and sufficient reasons. -/
def buzadjiCase : Article5Case :=
  { measure      := .clearDeprivation
    validConsent := .no
    ground       := .groundC_criminalSuspicionOrPrevention
      { limb                               := .reasonableSuspicionOfOffence
        purposeBringBeforeAuthority        := .yes
        reasonableSuspicion                := .yes
        concreteAndSpecificOffence         := .yes
        strictlyNecessaryAndLeastIntrusive := .yes }
    lawfulness   := fullyLawfulArt5_1
    derogation   := noDerogation
    art5_2       := compliantArt5_2
    art5_3       :=
      { posture                                   := .broughtBeforeJudge
        officer                                   := .judge
        hoursBeforeOfficer                        := some 24
        promptnessInIntermediateWindow            := .yes
        unjustifiedAvoidableDelay                 := .no
        whollyExceptionalMaterialImpossibility    := .no
        releasedPromptlyOnceRiskCeased            := .yes
        automaticReviewWithoutDetaineeApplication := .yes
        officerHeardDetaineeInPerson              := .yes
        reviewedLawfulnessAndMeritsForAndAgainst  := .yes
        officerHasPowerToOrderRelease             := .yes
        independentOfExecutiveAndParties          := .yes
        secondLimb :=
          { remandContinuedBeyondInitialAppearance := true
            reasonableSuspicionPersists            := .yes
            relevantAndSufficientReasons           := .no
            specialDiligenceInProceedings          := .yes
            consideredAlternativeMeasures          := .no } }
    art5_4       := compliantArt5_4
    art5_5       := compliantArt5_5 }

/-- Landmark scenario: *Rigopoulos v. Spain* (dec., 1999) — 16 days (384 hours) at sea
    following high-seas narcotics interception 5,500 km from port: wholly exceptional
    material impossibility defeats the prima facie promptness presumption when the
    detainee is brought promptly before a judge upon arrival with no avoidable delay. -/
def rigopoulosCase : Article5Case :=
  { measure      := .clearDeprivation
    validConsent := .no
    ground       := .groundC_criminalSuspicionOrPrevention
      { limb                               := .reasonableSuspicionOfOffence
        purposeBringBeforeAuthority        := .yes
        reasonableSuspicion                := .yes
        concreteAndSpecificOffence         := .yes
        strictlyNecessaryAndLeastIntrusive := .yes }
    lawfulness   := fullyLawfulArt5_1
    derogation   := noDerogation
    art5_2       := compliantArt5_2
    art5_3       :=
      { posture                                   := .broughtBeforeJudge
        officer                                   := .judge
        hoursBeforeOfficer                        := some 384
        promptnessInIntermediateWindow            := .yes
        unjustifiedAvoidableDelay                 := .no
        whollyExceptionalMaterialImpossibility    := .yes
        releasedPromptlyOnceRiskCeased            := .yes
        automaticReviewWithoutDetaineeApplication := .yes
        officerHeardDetaineeInPerson              := .yes
        reviewedLawfulnessAndMeritsForAndAgainst  := .yes
        officerHasPowerToOrderRelease             := .yes
        independentOfExecutiveAndParties          := .yes
        secondLimb                                := { remandContinuedBeyondInitialAppearance := false } }
    art5_4       := compliantArt5_4
    art5_5       := compliantArt5_5 }

/-- Landmark scenario: authentic *Winterwerp v. the Netherlands* (1979) §§ 52, 60–67 —
    psychiatric confinement supported by objective medical evidence satisfied Art. 5 § 1(e)
    (`.sat`), while the lack of adversarial, accessible judicial review violated Art. 5 § 4
    (`.viol`). -/
def winterwerpCase : Article5Case :=
  { measure      := .clearDeprivation
    validConsent := .no
    ground       := .groundE_socialMedical (.unsoundMind
      { stage                                            := .continuedDetention
        reliableObjectiveMedicalExpertise                := .yes
        kindOrDegreeWarrantingCompulsoryConfinement      := .yes
        persistenceOfDisorder                            := .yes
        urgentEmergencyAdmissionPendingPromptMedicalExam := .no })
    lawfulness   := fullyLawfulArt5_1
    derogation   := noDerogation
    art5_2       := compliantArt5_2
    art5_3       := compliantArt5_3
    art5_4       :=
      { newLawfulnessIssuesArisen           := true
        accessibleJudicialCourt             := .no
        reviewCoversLawfulnessSubstantively := .no
        adversarialAndEqualityOfArms        := .no
        powerToOrderBindingRelease          := .yes
        decidedSpeedily                     := .yes
        periodicReviewWhenGroundMayChange   := .no }
    art5_5       := compliantArt5_5 }

/-- Hypothetical psychiatric confinement failing the three cumulative *Winterwerp* criteria
    (continued detention without reliable objective medical expertise or persisting disorder). -/
def hypotheticalUnverifiedPsychiatricDetentionCase : Article5Case :=
  { measure      := .clearDeprivation
    validConsent := .no
    ground       := .groundE_socialMedical (.unsoundMind
      { stage                                            := .continuedDetention
        reliableObjectiveMedicalExpertise                := .no
        kindOrDegreeWarrantingCompulsoryConfinement      := .yes
        persistenceOfDisorder                            := .no
        urgentEmergencyAdmissionPendingPromptMedicalExam := .no })
    lawfulness   := fullyLawfulArt5_1
    derogation   := noDerogation
    art5_2       := compliantArt5_2
    art5_3       := compliantArt5_3
    art5_4       := compliantArt5_4
    art5_5       := compliantArt5_5 }

/-- Landmark scenario: *M. v. Germany* (2009) — retroactive extension of preventive detention
    (*Sicherungsverwahrung*) beyond the statutory 10-year limit breaks the causal link with
    the original Art. 5 § 1(a) conviction. -/
def mVGermanyCase : Article5Case :=
  { measure      := .clearDeprivation
    validConsent := .no
    ground       := .groundA_conviction
      { competentCourtConviction := .yes
        sufficientCausalLink     := .no
        fixedTermSentence        := false }
    lawfulness   := fullyLawfulArt5_1
    derogation   := noDerogation
    art5_2       := compliantArt5_2
    art5_3       := compliantArt5_3
    art5_4       := compliantArt5_4
    art5_5       := compliantArt5_5 }

/-- Landmark scenario: *Saadi v. UK* [GC] (2008) — 7-day fast-track asylum detention under
    Art. 5 § 1(f) first limb (entry not yet authorised): Art. 5 § 1(f) satisfied even without
    strict necessity (`strictNecessityProportionality := .no`, per *Saadi* [GC] §§ 72–74),
    while Art. 5 § 2 violated due to 76-hour delay in communicating reasons. -/
def saadiVUkCase : Article5Case :=
  { measure      := .clearDeprivation
    validConsent := .no
    ground       := .groundF_immigrationExtradition (.preventUnauthorisedEntry .yes)
    lawfulness   :=
      { procedurePrescribedByLaw := .yes
        qualityOfLawForeseeable  := .yes
        saadi :=
          { goodFaithNoDeception           := .yes
            closelyConnectedToGround       := .yes
            appropriatePlaceAndConditions  := .yes
            reasonableDurationForPurpose   := .yes
            strictNecessityProportionality := .no } }
    derogation   := noDerogation
    art5_2       :=
      { informedOfReasonsAndCharge := .yes
        informedPromptly           := .no
        languageUnderstood         := .yes }
    art5_3       := compliantArt5_3
    art5_4       := compliantArt5_4
    art5_5       := compliantArt5_5 }

/-- Landmark scenario: *S., V. and A. v. Denmark* [GC] (2018) §§ 118–126, 133–134 —
    authentic 8-hour preventive detention of football spectators to avert a concrete
    imminent brawl, with genuine early release once the danger ceased (NOT brought before
    a judge). Satisfies BOTH Art. 5 § 1(c) AND Art. 5 § 3 under `.svaDenmarkStrictSpecific`. -/
def svaDenmarkCase : Article5Case :=
  { measure      := .clearDeprivation
    validConsent := .no
    ground       := .groundC_criminalSuspicionOrPrevention
      { limb                               := .preventConcreteOffence
        purposeBringBeforeAuthority        := .no
        reasonableSuspicion                := .no
        concreteAndSpecificOffence         := .yes
        strictlyNecessaryAndLeastIntrusive := .yes
        releasedPromptlyOnceRiskCeased     := .yes
        detentionNotProlongedBeyondRisk    := .yes }
    lawfulness   := fullyLawfulArt5_1
    derogation   := noDerogation
    art5_2       := compliantArt5_2
    art5_3       :=
      { posture                                   := .releasedEarlyBeforeJudicialReviewNeeded
        officer                                   := .noneBrought
        hoursBeforeOfficer                        := some 8
        promptnessInIntermediateWindow            := .yes
        unjustifiedAvoidableDelay                 := .no
        whollyExceptionalMaterialImpossibility    := .no
        releasedPromptlyOnceRiskCeased            := .yes
        automaticReviewWithoutDetaineeApplication := .no
        officerHeardDetaineeInPerson              := .no
        reviewedLawfulnessAndMeritsForAndAgainst  := .no
        officerHasPowerToOrderRelease             := .no
        independentOfExecutiveAndParties          := .no
        secondLimb                                := { remandContinuedBeyondInitialAppearance := false } }
    art5_4       := compliantArt5_4
    art5_5       := compliantArt5_5 }

/-- Landmark scenario: *A. and Others v. UK* [GC] (2009) — Belmarsh indefinite executive
    detention of non-nationals who cannot be deported (no realistic prospect of removal;
    Art. 15 derogation covering § 1 fails because discriminatory / not strictly required). -/
def aAndOthersVUkCase : Article5Case :=
  { measure      := .clearDeprivation
    validConsent := .no
    ground       := .groundF_immigrationExtradition (.deportationOrExtradition .no .no)
    lawfulness   := fullyLawfulArt5_1
    derogation   :=
      { derogationInvoked                := true
        publicEmergencyThreateningNation := .yes
        strictlyRequiredByExigencies     := .no
        consistentWithOtherIntlLaw       := .yes
        formalNoticeArt15_3              := .yes
        safeguardsAgainstAbuse           := .yes
        derogatesArt5_1                  := true
        derogatesArt5_3                  := false }
    art5_2       := compliantArt5_2
    art5_3       := compliantArt5_3
    art5_4       := compliantArt5_4
    art5_5       := compliantArt5_5 }

/-- Landmark scenario: *Lawless v. Ireland (no. 3)* (1961) — executive internment outside
    Art. 5 § 1(a)–(f), lawful under domestic statute and non-arbitrary, validly excused by
    an explicit Art. 15 derogation covering Art. 5 § 1. -/
def lawlessCase : Article5Case :=
  { measure      := .clearDeprivation
    validConsent := .no
    ground       := .outsideClosedList "executive_internment_under_offences_against_state_act"
    lawfulness   := fullyLawfulArt5_1
    derogation   :=
      { derogationInvoked                := true
        publicEmergencyThreateningNation := .yes
        strictlyRequiredByExigencies     := .yes
        consistentWithOtherIntlLaw       := .yes
        formalNoticeArt15_3              := .yes
        safeguardsAgainstAbuse           := .yes
        derogatesArt5_1                  := true
        derogatesArt5_3                  := false }
    art5_2       := compliantArt5_2
    art5_3       := compliantArt5_3
    art5_4       := compliantArt5_4
    art5_5       := compliantArt5_5 }

/-- Reference case for NC14: preventive detention outside the closed list with no Art. 15 derogation. -/
def preventiveDetentionOutsideClosedListCase : Article5Case :=
  { measure      := .clearDeprivation
    validConsent := .no
    ground       := .outsideClosedList "general_national_security_preventive_detention"
    lawfulness   := fullyLawfulArt5_1
    derogation   := noDerogation
    art5_2       := compliantArt5_2
    art5_3       := compliantArt5_3
    art5_4       := compliantArt5_4
    art5_5       := compliantArt5_5 }

/-- Reference case for NC15: Art. 5 § 1(c) detainee brought within 24 hours before a public
    prosecutor who may later prosecute the case (*Huber v. Switzerland*). -/
def prosecutorSubstitutesForJudgeCase : Article5Case :=
  { measure      := .clearDeprivation
    validConsent := .no
    ground       := .groundC_criminalSuspicionOrPrevention
      { limb                               := .reasonableSuspicionOfOffence
        purposeBringBeforeAuthority        := .yes
        reasonableSuspicion                := .yes
        concreteAndSpecificOffence         := .yes
        strictlyNecessaryAndLeastIntrusive := .yes }
    lawfulness   := fullyLawfulArt5_1
    derogation   := noDerogation
    art5_2       := compliantArt5_2
    art5_3       :=
      { posture                                   := .broughtBeforeJudge
        officer                                   := .prosecutorWhoMayLaterProsecute
        hoursBeforeOfficer                        := some 24
        promptnessInIntermediateWindow            := .yes
        unjustifiedAvoidableDelay                 := .no
        whollyExceptionalMaterialImpossibility    := .no
        releasedPromptlyOnceRiskCeased            := .yes
        automaticReviewWithoutDetaineeApplication := .yes
        officerHeardDetaineeInPerson              := .yes
        reviewedLawfulnessAndMeritsForAndAgainst  := .yes
        officerHasPowerToOrderRelease             := .yes
        independentOfExecutiveAndParties          := .yes
        secondLimb                                := { remandContinuedBeyondInitialAppearance := false } }
    art5_4       := compliantArt5_4
    art5_5       := compliantArt5_5 }

/-! ### 8. Machine-Checked Theorems (58 Named Public Theorems) -/

/-! #### 8.1 Interpretive Coordinate Space & Corpus Alignment -/

/-- Theorem 1: The interpretive space contains exactly 16 readings (`2^4`). -/
theorem allReadings_count_is_16 : allReadings.length = 16 := by
  decide

/-- Theorem 2: All 16 interpretive readings are pairwise distinct. -/
theorem allReadings_no_duplicates : allReadings.eraseDups.length = 16 := by
  decide

/-- Theorem 3: Every `Article5Reading` belongs to `allReadings`. -/
theorem allReadings_complete (r : Article5Reading) : r ∈ allReadings := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 4: Corpus alignment — Art. 5 is registered in the Convention corpus as
    `.limitedClosedExceptions` and `.derogableUnderArt15`, alongside Protocol 4 Art. 2
    (`.qualifiedRight`) and structural Arts. 15 and 18 (`.derogationOrAbuseGuard`). -/
theorem corpus_art5_limited_closed_and_derogable :
    (lookupArticle "Art.5").map (fun a => (a.instrument, a.number, a.category, a.derogation)) =
      some (.convention, 5, .limitedClosedExceptions, .derogableUnderArt15) ∧
    (lookupArticle "P4-Art.2").map (fun a => (a.instrument, a.category, a.derogation)) =
      some (.protocol4, .qualifiedRight, .derogableUnderArt15) ∧
    (lookupArticle "Art.15").map (·.category) = some .derogationOrAbuseGuard ∧
    (lookupArticle "Art.18").map (·.category) = some .derogationOrAbuseGuard := by
  decide

/-! #### 8.2 Deprivation of Liberty vs. Protocol 4 Art. 2 vs. Valid Consent -/

/-- Theorem 5: Valid uncoerced consent falls outside BOTH Art. 5 and Protocol 4 Art. 2
    (*Storck v. Germany*), strictly distinct from `.restrictionOnMovementP4Art2`. -/
theorem valid_consent_precludes_art5_and_p4_art2 (r : Article5Reading) (m : LibertyMeasureKind) :
    classifyLibertyDeprivation r m .yes = .noRestrictionValidConsent ∧
    classifyLibertyDeprivation r m .yes ≠ .restrictionOnMovementP4Art2 := by
  constructor <;> simp [classifyLibertyDeprivation]

/-- Theorem 6: Mere movement restrictions route to Protocol 4 Art. 2 and do not violate Art. 5. -/
theorem mere_movement_restriction_routes_to_protocol4_art2 (r : Article5Reading)
    (c : Article5Case) (hm : c.measure = .mereMovementRestriction) (hc : c.validConsent = .no) :
    classifyLibertyDeprivation r c.measure c.validConsent = .restrictionOnMovementP4Art2 ∧
    (evalArticle5 r c).status = .sat := by
  simp [evalArticle5, classifyLibertyDeprivation, hm, hc, Verdict.mkSat]

/-- Theorem 7: Borderline *Guzzardi* intensity threshold yields open-texture uncertainty
    across all 16 readings (never silently coerced to `.sat` or `.viol`). -/
theorem borderline_guzzardi_threshold_yields_openTexture (r : Article5Reading)
    (c : Article5Case) (hm : c.measure = .borderlineGuzzardiIntensity) (hc : c.validConsent = .no) :
    (evalArticle5 r c).status = .undet ∧ (evalArticle5 r c).hasOpenTexture = true := by
  simp [evalArticle5, classifyLibertyDeprivation, hm, hc, Verdict.mkUndet, Verdict.hasOpenTexture]

/-- Theorem 8: *Austin and Others v. UK* [GC] diverges sharply across the kettling axis:
    `.austinContextSensitive` routes to Protocol 4 Art. 2 (`.sat`), whereas
    `.strictGuzzardiObjective` classifies it via *Guzzardi* as deprivation outside `(a)-(f)` (`.viol`). -/
theorem austin_kettling_diverges_across_kettling_axis (r : Article5Reading) :
    (r.kettlingContext = .austinContextSensitive →
      (evalArticle5 r austinKettlingCase).status = .sat) ∧
    (r.kettlingContext = .strictGuzzardiObjective →
      (evalArticle5 r austinKettlingCase).status = .viol) := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 9: When *Austin* crowd-control conditions fail (`austinConditionsMet = .no`),
    classification falls back to the concrete *Guzzardi* intensity/duration/manner assessment
    rather than hard-coding deprivation across all 16 readings. -/
theorem austin_failed_conditions_fall_back_to_guzzardi (r : Article5Reading)
    (fb : GuzzardiIntensityAssessment) :
    classifyLibertyDeprivation r (.kettlingPublicOrderCordon .no fb) .no = classifyGuzzardi fb := by
  cases r with
  | mk k _ _ _ => cases k <;> rfl

/-! #### 8.3 Art. 5 § 1 Closed List, Lawfulness, Art. 15 Non-Excusability & Ground Refinements -/

/-- Theorem 10: Any detention outside the exhaustive Art. 5 § 1(a)–(f) closed list without
    an active Art. 15 derogation covering Art. 5 § 1 unconditionally violates Art. 5 § 1. -/
theorem outside_closed_list_without_derogation_always_violates (r : Article5Reading)
    (c : Article5Case) (just : String)
    (hg : c.ground = .outsideClosedList just)
    (hd : c.derogation.derogationInvoked = false ∨ c.derogation.derogatesArt5_1 = false) :
    (evalArt5_1 r c).status = .viol := by
  unfold evalArt5_1 applyArt15Derogation
  rcases hd with hinv | hcov
  · simp only [hg, hinv, Bool.not_false, Bool.true_or, ↓reduceIte,
      evalArt5_1Ground, evalArt5_1PreventivePostureConsistency]
    exact verdict_and_viol_left (verdict_and_viol_left rfl (by simp [Verdict.mkSat]))
      (evalArt5_1Lawfulness_ne_conf _ _)
  · simp only [hg, hcov, Bool.not_false, Bool.or_true, ↓reduceIte,
      evalArt5_1Ground, evalArt5_1PreventivePostureConsistency]
    exact verdict_and_viol_left (verdict_and_viol_left rfl (by simp [Verdict.mkSat]))
      (evalArt5_1Lawfulness_ne_conf _ _)

/-- Theorem 11: General preventive detention claimed under Art. 5 § 1(c) without an active
    Art. 15 derogation covering § 1 unconditionally violates Art. 5 § 1 across all 16 readings. -/
theorem general_preventive_detention_under_1c_without_derogation_always_violates
    (r : Article5Reading) (c : Article5Case) (p : GroundCParams)
    (hg : c.ground = .groundC_criminalSuspicionOrPrevention p)
    (hl : p.limb = .generalPreventiveDetention)
    (hd : c.derogation.derogationInvoked = false ∨ c.derogation.derogatesArt5_1 = false) :
    (evalArt5_1 r c).status = .viol := by
  unfold evalArt5_1 applyArt15Derogation
  rcases hd with hinv | hcov
  · simp only [hg, hinv, Bool.not_false, Bool.true_or, ↓reduceIte,
      evalArt5_1Ground, evalArt5_1PreventivePostureConsistency, hl]
    exact verdict_and_viol_left (verdict_and_viol_left rfl (by simp [Verdict.mkSat]))
      (evalArt5_1Lawfulness_ne_conf _ _)
  · simp only [hg, hcov, Bool.not_false, Bool.or_true, ↓reduceIte,
      evalArt5_1Ground, evalArt5_1PreventivePostureConsistency, hl]
    exact verdict_and_viol_left (verdict_and_viol_left rfl (by simp [Verdict.mkSat]))
      (evalArt5_1Lawfulness_ne_conf _ _)

/-- Theorem 12: Failure to follow a "procedure prescribed by law" unconditionally violates
    Art. 5 § 1 EVEN UNDER AN ACTIVE, VALID Art. 15 DEROGATION (*Alparslan Altan v. Turkey*). -/
theorem art15_never_excuses_unlawful_domestic_procedure (r : Article5Reading)
    (c : Article5Case)
    (hproc : c.lawfulness.procedurePrescribedByLaw = .no) :
    (evalArt5_1 r c).status = .viol := by
  unfold evalArt5_1
  apply verdict_and_viol_right
    (applyArt15Derogation_ne_conf _ _ _
      (verdict_and_ne_conf (evalArt5_1Ground_ne_conf r c.ground)
        (evalArt5_1PreventivePostureConsistency_ne_conf r c.ground c.art5_3)))
  unfold evalArt5_1Lawfulness
  apply verdict_and_viol_left _ (evalArt5_1GroundScopedSaadi_ne_conf c.ground c.lawfulness.saadi)
  unfold evalArt5_1UniversalLawfulness
  simp only [Verdict.allOf, hproc]
  apply verdict_and_viol_left rfl
  exact verdict_and_ne_conf (requireEvaluative_ne_conf _ _ _)
    (verdict_and_ne_conf (requireFact_ne_conf _ _ _)
      (verdict_and_ne_conf (requireEvaluative_ne_conf _ _ _)
        (requireFact_ne_conf _ _ _)))

/-- Theorem 13: Unforeseeable or imprecise domestic law unconditionally violates Art. 5 § 1
    EVEN UNDER AN ACTIVE, VALID Art. 15 DEROGATION (*Alparslan Altan*, *Akgül*). -/
theorem art15_never_excuses_unforeseeable_law (r : Article5Reading)
    (c : Article5Case)
    (hfor : c.lawfulness.qualityOfLawForeseeable = .no) :
    (evalArt5_1 r c).status = .viol := by
  unfold evalArt5_1
  apply verdict_and_viol_right
    (applyArt15Derogation_ne_conf _ _ _
      (verdict_and_ne_conf (evalArt5_1Ground_ne_conf r c.ground)
        (evalArt5_1PreventivePostureConsistency_ne_conf r c.ground c.art5_3)))
  unfold evalArt5_1Lawfulness
  apply verdict_and_viol_left _ (evalArt5_1GroundScopedSaadi_ne_conf c.ground c.lawfulness.saadi)
  unfold evalArt5_1UniversalLawfulness
  simp only [Verdict.allOf, hfor]
  apply verdict_and_viol_right (requireFact_ne_conf _ _ _)
  apply verdict_and_viol_left rfl
  exact verdict_and_ne_conf (requireFact_ne_conf _ _ _)
    (verdict_and_ne_conf (requireEvaluative_ne_conf _ _ _)
      (requireFact_ne_conf _ _ _))

/-- Theorem 14: Bad faith or deception (*Saadi v. UK* [GC] Principle 1) unconditionally
    violates Art. 5 § 1 EVEN UNDER AN ACTIVE, VALID Art. 15 DEROGATION. -/
theorem art15_never_excuses_bad_faith_or_deception (r : Article5Reading)
    (c : Article5Case)
    (hbf : c.lawfulness.saadi.goodFaithNoDeception = .no) :
    (evalArt5_1 r c).status = .viol := by
  unfold evalArt5_1
  apply verdict_and_viol_right
    (applyArt15Derogation_ne_conf _ _ _
      (verdict_and_ne_conf (evalArt5_1Ground_ne_conf r c.ground)
        (evalArt5_1PreventivePostureConsistency_ne_conf r c.ground c.art5_3)))
  unfold evalArt5_1Lawfulness
  apply verdict_and_viol_left _ (evalArt5_1GroundScopedSaadi_ne_conf c.ground c.lawfulness.saadi)
  unfold evalArt5_1UniversalLawfulness
  simp only [Verdict.allOf, hbf]
  apply verdict_and_viol_right (requireFact_ne_conf _ _ _)
  apply verdict_and_viol_right (requireEvaluative_ne_conf _ _ _)
  apply verdict_and_viol_left rfl
  exact verdict_and_ne_conf (requireEvaluative_ne_conf _ _ _)
    (requireFact_ne_conf _ _ _)

/-- Theorem 15: Inappropriate place or conditions of detention (*Saadi v. UK* [GC] Principle 3)
    unconditionally violates Art. 5 § 1 EVEN UNDER AN ACTIVE Art. 15 DEROGATION. -/
theorem saadi_inappropriate_place_or_conditions_always_violates_art5_1 (r : Article5Reading)
    (c : Article5Case)
    (hpl : c.lawfulness.saadi.appropriatePlaceAndConditions = .no) :
    (evalArt5_1 r c).status = .viol := by
  unfold evalArt5_1
  apply verdict_and_viol_right
    (applyArt15Derogation_ne_conf _ _ _
      (verdict_and_ne_conf (evalArt5_1Ground_ne_conf r c.ground)
        (evalArt5_1PreventivePostureConsistency_ne_conf r c.ground c.art5_3)))
  unfold evalArt5_1Lawfulness
  apply verdict_and_viol_left _ (evalArt5_1GroundScopedSaadi_ne_conf c.ground c.lawfulness.saadi)
  unfold evalArt5_1UniversalLawfulness
  simp only [Verdict.allOf, hpl, Verdict.requireFact]
  apply verdict_and_viol_right (requireFact_ne_conf _ _ _)
  apply verdict_and_viol_right (requireEvaluative_ne_conf _ _ _)
  apply verdict_and_viol_right (requireFact_ne_conf _ _ _)
  exact verdict_and_viol_right (requireEvaluative_ne_conf _ _ _) rfl

/-- Theorem 16: Explicit Art. 15 scope separation — default derogation scopes are `false`,
    and a valid Art. 15 derogation covering Art. 5 § 1 alone (`derogatesArt5_3 = false`)
    NEVER silently excuses an Art. 5 § 3 violation (and vice versa). -/
theorem art15_scope_defaults_false_and_separates_5_1_from_5_3 (r : Article5Reading) :
    noDerogation.derogatesArt5_1 = false ∧
    noDerogation.derogatesArt5_3 = false ∧
    (evalArt5_3 r { broganCase with
      derogation :=
        { derogationInvoked                := true
          publicEmergencyThreateningNation := .yes
          strictlyRequiredByExigencies     := .yes
          consistentWithOtherIntlLaw       := .yes
          formalNoticeArt15_3              := .yes
          safeguardsAgainstAbuse           := .yes
          derogatesArt5_1                  := true
          derogatesArt5_3                  := false } }).status = .viol := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 17: When Art. 15 notice or abuse-safeguard compliance is `.unknown`,
    `applyArt15Derogation` preserves the underlying outside-closed-list violation context
    and reports distinct `OpenTextureReason.custom "art15_safeguards_against_abuse"`
    for abuse-safeguard uncertainty. -/
theorem art15_unknown_notice_or_safeguards_preserves_underlying_context :
    let vRaw := evalArt5_1Ground defaultReading (.outsideClosedList "emergency_internment")
    let dNoticeUnknown : Art15DerogationContext :=
      { derogationInvoked                := true
        publicEmergencyThreateningNation := .yes
        strictlyRequiredByExigencies     := .yes
        consistentWithOtherIntlLaw       := .yes
        formalNoticeArt15_3              := .unknown
        safeguardsAgainstAbuse           := .yes
        derogatesArt5_1                  := true }
    let dSafeguardUnknown : Art15DerogationContext :=
      { dNoticeUnknown with
        formalNoticeArt15_3    := .yes
        safeguardsAgainstAbuse := .unknown }
    let vN := applyArt15Derogation vRaw dNoticeUnknown true
    let vS := applyArt15Derogation vRaw dSafeguardUnknown true
    vN.status = .undet ∧
    (.missingFact "Art15_3:formal_notice_fact" ∈ vN.uncertain) ∧
    (.missingFact "Art15_pending_excusal_of:Art5_1:detention_outside_exhaustive_closed_list" ∈ vN.uncertain) ∧
    vS.status = .undet ∧
    (.openTexture (.custom "art15_safeguards_against_abuse") ∈ vS.uncertain) ∧
    (.openTexture (.custom "Art15_pending_excusal_of:Art5_1:detention_outside_exhaustive_closed_list") ∈ vS.uncertain) := by
  decide

/-- Theorem 18: Under Art. 5 § 1(a), a broken causal link between the original conviction
    and continued detention (*M. v. Germany*) unconditionally violates Art. 5 § 1. -/
theorem groundA_broken_causal_link_always_violates_art5_1 (r : Article5Reading)
    (c : Article5Case) (p : GroundAConvictionParams)
    (hg : c.ground = .groundA_conviction p)
    (hlink : p.sufficientCausalLink = .no)
    (hd : c.derogation.derogationInvoked = false) :
    (evalArt5_1 r c).status = .viol := by
  unfold evalArt5_1 applyArt15Derogation
  simp only [hg, hd, Bool.not_false, Bool.true_or, ↓reduceIte,
    evalArt5_1PreventivePostureConsistency]
  apply verdict_and_viol_left _ (evalArt5_1Lawfulness_ne_conf _ _)
  apply verdict_and_viol_left _ (by simp [Verdict.mkSat])
  unfold evalArt5_1Ground
  simp only [Verdict.allOf, hlink, Verdict.requireEvaluative]
  exact verdict_and_viol_right (requireFact_ne_conf _ _ _) rfl

/-- Theorem 19: Art. 5 § 1(b) evaluates two genuinely distinct limbs:
    - Limb 1 (`courtOrderNonCompliance`): fails without due notification of a lawful court order.
    - Limb 2 (`statutoryObligationFulfilment`): fails if the statutory obligation is already
      fulfilled or detention does not cease upon fulfilment. -/
theorem groundB_two_distinct_limbs_violate_on_distinct_conditions (r : Article5Reading) :
    (evalArt5_1Ground r (.groundB_courtOrderOrObligation
      (.courtOrderNonCompliance ⟨.yes, .no, .yes, .yes⟩))).status = .viol ∧
    (evalArt5_1Ground r (.groundB_courtOrderOrObligation
      (.courtOrderNonCompliance ⟨.yes, .yes, .yes, .yes⟩))).status = .sat ∧
    (evalArt5_1Ground r (.groundB_courtOrderOrObligation
      (.statutoryObligationFulfilment ⟨.yes, .no, .yes, .yes⟩))).status = .viol ∧
    (evalArt5_1Ground r (.groundB_courtOrderOrObligation
      (.statutoryObligationFulfilment ⟨.yes, .yes, .no, .yes⟩))).status = .viol ∧
    (evalArt5_1Ground r (.groundB_courtOrderOrObligation
      (.statutoryObligationFulfilment ⟨.yes, .yes, .yes, .yes⟩))).status = .sat := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 20: Under Art. 5 § 1(c) first limb, evaluative uncertainty regarding reasonable
    suspicion yields `.undet` with `OpenTextureReason.reasonableSuspicionArt5` (never coerced). -/
theorem groundC_unknown_reasonable_suspicion_yields_openTexture (r : Article5Reading)
    (c : Article5Case) (p : GroundCParams)
    (hg : c.ground = .groundC_criminalSuspicionOrPrevention p)
    (hl : p.limb = .reasonableSuspicionOfOffence)
    (hp : p.purposeBringBeforeAuthority = .yes)
    (hs : p.reasonableSuspicion = .unknown)
    (hlaw : c.lawfulness = fullyLawfulArt5_1)
    (hd : c.derogation.derogationInvoked = false) :
    (evalArt5_1 r c).status = .undet ∧
    (evalArt5_1 r c).uncertain = [.openTexture .reasonableSuspicionArt5] := by
  unfold evalArt5_1 applyArt15Derogation
  simp [hg, hl, hp, hs, hlaw, hd, fullyLawfulArt5_1, evalArt5_1Ground,
    evalArt5_1PreventivePostureConsistency,
    evalArt5_1Lawfulness, evalArt5_1UniversalLawfulness, evalArt5_1GroundScopedSaadi,
    Verdict.requireFact, Verdict.requireEvaluative, Verdict.allOf, Verdict.and, Verdict.mkSat,
    Verdict.mkOpenTexture, Verdict.mkUndet, StatusTag.and]

/-- Theorem 21: Under Art. 5 § 1(d) (*Bouamar*, *D.G. v. Ireland*), short interim detention
    immediately preparatory to educational supervision is permissible (`.sat`), whereas
    detention without an educational facility and without preparatory placement violates § 1(d). -/
theorem groundD_short_interim_preparatory_vs_bouamar (r : Article5Reading) :
    (evalArt5_1Ground r (.groundD_minor
      ⟨.yes, .educationalSupervision, .yes, .no, .yes⟩)).status = .sat ∧
    (evalArt5_1Ground r (.groundD_minor
      ⟨.yes, .educationalSupervision, .yes, .no, .no⟩)).status = .viol := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 22: Under Art. 5 § 1(e) (*Winterwerp* § 39), for continued psychiatric detention,
    failing ANY of the three cumulative criteria unconditionally violates Art. 5 § 1 EVEN IF
    `urgentEmergencyAdmissionPendingPromptMedicalExam = .yes`. -/
theorem groundE_winterwerp_continued_detention_any_missing_criterion_violates
    (r : Article5Reading) (c : Article5Case) (p : UnsoundMindParams)
    (hg : c.ground = .groundE_socialMedical (.unsoundMind p))
    (hst : p.stage = .continuedDetention)
    (hfail : p.reliableObjectiveMedicalExpertise = .no ∨
             p.kindOrDegreeWarrantingCompulsoryConfinement = .no ∨
             p.persistenceOfDisorder = .no)
    (hd : c.derogation.derogationInvoked = false) :
    (evalArt5_1 r c).status = .viol := by
  unfold evalArt5_1 applyArt15Derogation
  simp only [hg, hd, Bool.not_false, Bool.true_or, ↓reduceIte,
    evalArt5_1PreventivePostureConsistency]
  apply verdict_and_viol_left _ (evalArt5_1Lawfulness_ne_conf _ _)
  apply verdict_and_viol_left _ (by simp [Verdict.mkSat])
  unfold evalArt5_1Ground
  simp only [hst, Verdict.allOf]
  rcases hfail with h1 | h2 | h3
  · rw [h1]
    exact verdict_and_viol_left rfl
      (verdict_and_ne_conf (requireEvaluative_ne_conf _ _ _) (requireFact_ne_conf _ _ _))
  · rw [h2]
    exact verdict_and_viol_right (requireFact_ne_conf _ _ _)
      (verdict_and_viol_left rfl (requireFact_ne_conf _ _ _))
  · rw [h3]
    exact verdict_and_viol_right (requireFact_ne_conf _ _ _)
      (verdict_and_viol_right (requireEvaluative_ne_conf _ _ _) rfl)

/-- Theorem 23: Under *Winterwerp v. the Netherlands* § 39, urgent emergency psychiatric
    admission pending prompt objective medical examination satisfies Art. 5 § 1(e) at the
    `.emergencyAdmission` stage, but NEVER excuses missing medical proof in `.continuedDetention`. -/
theorem groundE_winterwerp_emergency_admission_exception (r : Article5Reading) :
    (evalArt5_1Ground r (.groundE_socialMedical (.unsoundMind
      { stage                                            := .emergencyAdmission
        reliableObjectiveMedicalExpertise                := .no
        kindOrDegreeWarrantingCompulsoryConfinement      := .yes
        persistenceOfDisorder                            := .unknown
        urgentEmergencyAdmissionPendingPromptMedicalExam := .yes }))).status = .sat ∧
    (evalArt5_1Ground r (.groundE_socialMedical (.unsoundMind
      { stage                                            := .continuedDetention
        reliableObjectiveMedicalExpertise                := .no
        kindOrDegreeWarrantingCompulsoryConfinement      := .yes
        persistenceOfDisorder                            := .yes
        urgentEmergencyAdmissionPendingPromptMedicalExam := .yes }))).status = .viol := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 24: Under Art. 5 § 1(f) first limb (*Saadi* § 65, *Suso Musa*), once entry has
    already been authorised (`entryNotYetAuthorised = .no`), detention violates Art. 5 § 1(f). -/
theorem groundF_entry_already_authorised_violates_art5_1f (r : Article5Reading)
    (c : Article5Case)
    (hg : c.ground = .groundF_immigrationExtradition (.preventUnauthorisedEntry .no))
    (hd : c.derogation.derogationInvoked = false) :
    (evalArt5_1 r c).status = .viol := by
  unfold evalArt5_1 applyArt15Derogation
  simp only [hg, hd, Bool.not_false, Bool.true_or, ↓reduceIte,
    evalArt5_1Ground, evalArt5_1PreventivePostureConsistency]
  exact verdict_and_viol_left (verdict_and_viol_left rfl (by simp [Verdict.mkSat]))
    (evalArt5_1Lawfulness_ne_conf _ _)

/-- Theorem 25: Under Art. 5 § 1(f) second limb (*Chahal* / *A. and Others* [GC]), lack of
    due diligence OR lack of a realistic prospect of removal unconditionally violates Art. 5 § 1. -/
theorem groundF_no_realistic_prospect_or_diligence_always_violates (r : Article5Reading)
    (c : Article5Case) (dil prosp : TriBool)
    (hg : c.ground = .groundF_immigrationExtradition (.deportationOrExtradition dil prosp))
    (hfail : dil = .no ∨ prosp = .no)
    (hd : c.derogation.derogationInvoked = false) :
    (evalArt5_1 r c).status = .viol := by
  unfold evalArt5_1 applyArt15Derogation
  simp only [hg, hd, Bool.not_false, Bool.true_or, ↓reduceIte,
    evalArt5_1PreventivePostureConsistency]
  apply verdict_and_viol_left _ (evalArt5_1Lawfulness_ne_conf _ _)
  apply verdict_and_viol_left _ (by simp [Verdict.mkSat])
  unfold evalArt5_1Ground
  simp only [Verdict.allOf]
  rcases hfail with rfl | rfl
  · exact verdict_and_viol_left rfl (requireFact_ne_conf _ _ _)
  · exact verdict_and_viol_right (requireFact_ne_conf _ _ _) rfl

/-- Theorem 26: Ground-scoped *Saadi* [GC] §§ 70–74 proportionality: omitting strict
    necessity (`strictNecessityProportionality = .no`) does NOT violate Art. 5 § 1(f)
    when duration is reasonable, whereas it DOES violate Art. 5 § 1(e). -/
theorem saadi_ground_scoping_necessity_groundF_vs_groundE :
    let lawNoNecessity : Art5_1Lawfulness :=
      { procedurePrescribedByLaw := .yes
        qualityOfLawForeseeable  := .yes
        saadi :=
          { goodFaithNoDeception           := .yes
            closelyConnectedToGround       := .yes
            appropriatePlaceAndConditions  := .yes
            reasonableDurationForPurpose   := .yes
            strictNecessityProportionality := .no } }
    (evalArt5_1Lawfulness (.groundF_immigrationExtradition (.preventUnauthorisedEntry .yes))
      lawNoNecessity).status = .sat ∧
    (evalArt5_1Lawfulness (.groundE_socialMedical (.vagrant .yes))
      lawNoNecessity).status = .viol := by
  decide

/-! #### 8.4 Art. 18 *Merabishvili* Predominant Purpose & Art. 5 § 5 Separation -/

/-- Theorem 27: Under *Merabishvili v. Georgia* [GC]:
    (a) A secondary non-predominant ulterior purpose (`pluralityLegitimatePredominant`)
        yields `.sat` under both `evalArt18Guard` and `evalArt5WithArt18`.
    (b) `pluralityPredominanceContested` yields `openTexture .ulteriorPurposeProofArt18`.
    (c) Predominant or single ulterior purpose violates `evalArt5WithArt18` EVEN WHEN
        a valid Art. 15 emergency derogation is active.
    (d) `evalArt5_5` depends strictly on Art. 5 §§ 1–4 and is NEVER triggered solely by Art. 18. -/
theorem art18_merabishvili_predominance_and_art5_5_separation (r : Article5Reading) :
    (evalArt18Guard .pluralityLegitimatePredominant).status = .sat ∧
    (evalArt18Guard .pluralityPredominanceContested).status = .undet ∧
    (evalArt18Guard .pluralityPredominanceContested).uncertain =
      [.openTexture .ulteriorPurposeProofArt18] ∧
    (evalArt5WithArt18 r { mckayCase with art18Purpose := .pluralityLegitimatePredominant }).status = .sat ∧
    (evalArt5WithArt18 r { lawlessCase with art18Purpose := .pluralityUlteriorPredominant }).status = .viol ∧
    (evalArt5_5 (evalArt5_1To4 r { mckayCase with
        art18Purpose := .pluralityUlteriorPredominant
        art5_5       := { domesticBreachAcknowledged := false, enforceableCompensationRemedyExists := .no } })
      { domesticBreachAcknowledged := false, enforceableCompensationRemedyExists := .no }).status = .sat := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 28: Universal Art. 18 non-derogability — for any Art. 5 deprivation of liberty,
    a single or predominant ulterior purpose ALWAYS violates `evalArt5WithArt18`, even with
    an active Art. 15 derogation. -/
theorem art18_predominant_ulterior_purpose_always_violates_even_with_derogation
    (r : Article5Reading) (c : Article5Case)
    (hdep : classifyLibertyDeprivation r c.measure c.validConsent = .deprivationArt5)
    (hu : c.art18Purpose = .singleUlterior ∨ c.art18Purpose = .pluralityUlteriorPredominant) :
    (evalArt5WithArt18 r c).status = .viol := by
  unfold evalArt5WithArt18
  rw [hdep]
  apply verdict_and_viol_right (evalArticle5_ne_conf r c)
  rcases hu with h | h <;> simp [evalArt18Guard, h, Verdict.mkViol]

/-! #### 8.5 Universal Theorems for Art. 5 §§ 2, 3, 4, 5 -/

/-- Theorem 29: Failing to inform an arrestee of reasons/charge OR failing to use a language
    understood unconditionally violates Art. 5 § 2. -/
theorem art5_2_no_reasons_or_unintelligible_language_always_violates (inp : Art5_2Input)
    (hfail : inp.informedOfReasonsAndCharge = .no ∨ inp.languageUnderstood = .no) :
    (evalArt5_2 inp).status = .viol := by
  unfold evalArt5_2
  simp only [Verdict.allOf]
  rcases hfail with h1 | h2
  · rw [h1]
    exact verdict_and_viol_left rfl
      (verdict_and_ne_conf (requireEvaluative_ne_conf _ _ _) (requireFact_ne_conf _ _ _))
  · rw [h2]
    exact verdict_and_viol_right (requireFact_ne_conf _ _ _)
      (verdict_and_viol_right (requireEvaluative_ne_conf _ _ _) rfl)

/-- Theorem 30: Art. 5 § 3 applies specifically to Art. 5 § 1(c) detainees and does not impose
    a violation on non-`1(c)` grounds `(a)`, `(b)`, `(d)`, `(e)`, `(f)`. -/
theorem art5_3_inapplicable_to_non_1c_grounds (r : Article5Reading) (c : Article5Case)
    (hnc : isGroundC c.ground = false) :
    (evalArt5_3 r c).status = .sat := by
  unfold evalArt5_3
  cases hg : c.ground with
  | groundC_criminalSuspicionOrPrevention _ =>
    simp [hg, isGroundC] at hnc
  | groundA_conviction _ | groundB_courtOrderOrObligation _ | groundD_minor _
    | groundE_socialMedical _ | groundF_immigrationExtradition _ | outsideClosedList _ =>
    simp [Verdict.mkSat]

/-- Theorem 31: Under Art. 5 § 3 first limb (*Huber v. Switzerland*, *Schiesser*), a public
    prosecutor who may later prosecute NEVER qualifies as a judicial officer across all 16
    readings — EVEN UNDER AN ACTIVE, VALID Art. 15 DEROGATION COVERING Art. 5 § 3! -/
theorem art5_3_prosecutor_never_qualifies_as_judge (r : Article5Reading) (c : Article5Case)
    (p : GroundCParams)
    (hg : c.ground = .groundC_criminalSuspicionOrPrevention p)
    (hpos : c.art5_3.posture = .broughtBeforeJudge)
    (ho : c.art5_3.officer = .prosecutorWhoMayLaterProsecute) :
    (evalArt5_3 r c).status = .viol := by
  unfold evalArt5_3
  simp only [hg]
  apply verdict_and_viol_left _ (evalArt5_3SecondLimb_ne_conf _)
  apply verdict_and_viol_left _
    (applyArt15Derogation_ne_conf _ _ _ (evalArt5_3Promptness_ne_conf r _ _ _ _ _))
  unfold evalArt5_3FirstLimbOfficerAndMerits
  simp only [hpos, ho, evalArt5_3Officer, Verdict.allOf]
  apply verdict_and_viol_left rfl
  exact verdict_and_ne_conf (requireFact_ne_conf _ _ _)
    (verdict_and_ne_conf (requireFact_ne_conf _ _ _)
      (verdict_and_ne_conf (requireEvaluative_ne_conf _ _ _)
        (verdict_and_ne_conf (requireFact_ne_conf _ _ _)
          (requireFact_ne_conf _ _ _))))

/-- Theorem 32: An executive or police officer NEVER qualifies as a judicial officer under
    Art. 5 § 3 first limb across all 16 readings — EVEN UNDER AN Art. 15 DEROGATION! -/
theorem art5_3_executive_officer_never_qualifies_as_judge (r : Article5Reading) (c : Article5Case)
    (p : GroundCParams)
    (hg : c.ground = .groundC_criminalSuspicionOrPrevention p)
    (hpos : c.art5_3.posture = .broughtBeforeJudge)
    (ho : c.art5_3.officer = .executiveOrPoliceOfficer) :
    (evalArt5_3 r c).status = .viol := by
  unfold evalArt5_3
  simp only [hg]
  apply verdict_and_viol_left _ (evalArt5_3SecondLimb_ne_conf _)
  apply verdict_and_viol_left _
    (applyArt15Derogation_ne_conf _ _ _ (evalArt5_3Promptness_ne_conf r _ _ _ _ _))
  unfold evalArt5_3FirstLimbOfficerAndMerits
  simp only [hpos, ho, evalArt5_3Officer, Verdict.allOf]
  apply verdict_and_viol_left rfl
  exact verdict_and_ne_conf (requireFact_ne_conf _ _ _)
    (verdict_and_ne_conf (requireFact_ne_conf _ _ _)
      (verdict_and_ne_conf (requireEvaluative_ne_conf _ _ _)
        (verdict_and_ne_conf (requireFact_ne_conf _ _ _)
          (requireFact_ne_conf _ _ _))))

/-- Theorem 33: Any delay strictly exceeding 96 hours (4 days) WITHOUT wholly exceptional
    material impossibility (`whollyExceptionalMaterialImpossibility = .no`) violates Art. 5 § 3
    across ALL 16 readings, ALL postures, and BOTH Art. 5 § 1(c) promptness regimes
    (*Brogan* / *McKay* [GC]), absent Art. 15 derogation. -/
theorem art5_3_over_96_hours_without_impossibility_violates_all_readings (r : Article5Reading)
    (c : Article5Case) (p : GroundCParams) (h : Nat)
    (hg : c.ground = .groundC_criminalSuspicionOrPrevention p)
    (hh : c.art5_3.hoursBeforeOfficer = some h)
    (hgt : h > 96)
    (hnoimp : c.art5_3.whollyExceptionalMaterialImpossibility = .no)
    (hd : c.derogation.derogationInvoked = false) :
    (evalArt5_3 r c).status = .viol := by
  unfold evalArt5_3 applyArt15Derogation
  simp only [hg, hd, Bool.not_false, Bool.true_or, ↓reduceIte]
  apply verdict_and_viol_left _ (evalArt5_3SecondLimb_ne_conf _)
  apply verdict_and_viol_right (evalArt5_3FirstLimbOfficerAndMerits_ne_conf c.art5_3)
  rw [hh, hnoimp]
  unfold evalArt5_3Promptness
  have h12 : ¬ h ≤ 12 := by omega
  have h24 : ¬ h ≤ 24 := by omega
  have h48 : ¬ h ≤ 48 := by omega
  have h96 : ¬ h ≤ 96 := by omega
  have hDelayNe : (match c.art5_3.unjustifiedAvoidableDelay with
    | .no => Verdict.mkSat
    | .yes => Verdict.mkViol "Art5_3:unjustified_avoidable_delay_before_judicial_officer"
    | .unknown => Verdict.mkOpenTexture (.custom "Art5_3:avoidable_delay_promptness_assessment")).status ≠ .conf := by
    cases c.art5_3.unjustifiedAvoidableDelay <;>
      simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]
  cases art5_3PromptnessRegimeOf p with
  | criminalSuspicion =>
    cases r.promptnessThreshold with
    | standardFourDayCeiling =>
      simp only [h48, h96, ↓reduceIte, Verdict.requireEvaluative]
      exact verdict_and_viol_left rfl hDelayNe
    | strictFortyEightHourCeiling =>
      simp only [h48, ↓reduceIte, Verdict.requireEvaluative]
      exact verdict_and_viol_left rfl hDelayNe
  | nonCriminalPreventive =>
    cases r.promptnessThreshold with
    | standardFourDayCeiling =>
      simp only [h12, h24, ↓reduceIte, Verdict.requireEvaluative]
      exact verdict_and_viol_left rfl hDelayNe
    | strictFortyEightHourCeiling =>
      simp only [h12, ↓reduceIte, Verdict.requireEvaluative]
      exact verdict_and_viol_left rfl hDelayNe

/-- Theorem 34: Unjustified avoidable delay violates Art. 5 § 3 EVEN BELOW 48 HOURS (for
    criminal suspicion), and borderline avoidable delay (`.unknown`) yields evaluative
    open texture rather than `.sat`. -/
theorem art5_3_unjustified_avoidable_delay_even_below_48h (r : Article5Reading) (h : Nat)
    (hle : h ≤ 48) :
    (evalArt5_3Promptness r .criminalSuspicion (some h) .yes .yes .no).status = .viol ∧
    (evalArt5_3Promptness r .criminalSuspicion (some h) .yes .unknown .no).status = .undet ∧
    (evalArt5_3Promptness r .criminalSuspicion (some h) .yes .unknown .no).hasOpenTexture = true := by
  cases r with
  | mk _ _ t _ =>
    cases t <;> simp [evalArt5_3Promptness, hle, Verdict.and, Verdict.mkSat, Verdict.mkViol,
      Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.hasOpenTexture, StatusTag.and]

/-- Theorem 35: Under *McKay v. UK* [GC], Art. 5 § 3 first-limb judicial control must be
    automatic; conditioning it on the detainee's application unconditionally violates Art. 5 § 3
    EVEN UNDER AN ACTIVE, VALID Art. 15 DEROGATION. -/
theorem art5_3_no_automatic_review_always_violates (r : Article5Reading) (c : Article5Case)
    (p : GroundCParams)
    (hg : c.ground = .groundC_criminalSuspicionOrPrevention p)
    (hpos : c.art5_3.posture = .broughtBeforeJudge)
    (hauto : c.art5_3.automaticReviewWithoutDetaineeApplication = .no) :
    (evalArt5_3 r c).status = .viol := by
  unfold evalArt5_3
  simp only [hg]
  apply verdict_and_viol_left _ (evalArt5_3SecondLimb_ne_conf _)
  apply verdict_and_viol_left _
    (applyArt15Derogation_ne_conf _ _ _ (evalArt5_3Promptness_ne_conf r _ _ _ _ _))
  unfold evalArt5_3FirstLimbOfficerAndMerits
  simp only [hpos, Verdict.allOf, hauto]
  apply verdict_and_viol_right (evalArt5_3Officer_ne_conf _)
  apply verdict_and_viol_left rfl
  exact verdict_and_ne_conf (requireFact_ne_conf _ _ _)
    (verdict_and_ne_conf (requireEvaluative_ne_conf _ _ _)
      (verdict_and_ne_conf (requireFact_ne_conf _ _ _)
        (requireFact_ne_conf _ _ _)))

/-- Theorem 36: Under *McKay v. UK* [GC], *Schiesser*, and *Huber*, failure of the judicial
    officer to review lawfulness and the substantive merits for and against detention
    unconditionally violates Art. 5 § 3 EVEN UNDER AN ACTIVE, VALID Art. 15 DEROGATION. -/
theorem art5_3_no_substantive_merits_review_always_violates (r : Article5Reading) (c : Article5Case)
    (p : GroundCParams)
    (hg : c.ground = .groundC_criminalSuspicionOrPrevention p)
    (hpos : c.art5_3.posture = .broughtBeforeJudge)
    (hmer : c.art5_3.reviewedLawfulnessAndMeritsForAndAgainst = .no) :
    (evalArt5_3 r c).status = .viol := by
  unfold evalArt5_3
  simp only [hg]
  apply verdict_and_viol_left _ (evalArt5_3SecondLimb_ne_conf _)
  apply verdict_and_viol_left _
    (applyArt15Derogation_ne_conf _ _ _ (evalArt5_3Promptness_ne_conf r _ _ _ _ _))
  unfold evalArt5_3FirstLimbOfficerAndMerits
  simp only [hpos, Verdict.allOf, hmer]
  apply verdict_and_viol_right (evalArt5_3Officer_ne_conf _)
  apply verdict_and_viol_right (requireFact_ne_conf _ _ _)
  apply verdict_and_viol_right (requireFact_ne_conf _ _ _)
  apply verdict_and_viol_left rfl
  exact verdict_and_ne_conf (requireFact_ne_conf _ _ _) (requireFact_ne_conf _ _ _)

/-- Theorem 37: Under *McKay v. UK* [GC], an officer without binding power to order release
    unconditionally violates Art. 5 § 3 EVEN UNDER AN ACTIVE, VALID Art. 15 DEROGATION. -/
theorem art5_3_no_power_to_order_release_always_violates (r : Article5Reading) (c : Article5Case)
    (p : GroundCParams)
    (hg : c.ground = .groundC_criminalSuspicionOrPrevention p)
    (hpos : c.art5_3.posture = .broughtBeforeJudge)
    (hrel : c.art5_3.officerHasPowerToOrderRelease = .no) :
    (evalArt5_3 r c).status = .viol := by
  unfold evalArt5_3
  simp only [hg]
  apply verdict_and_viol_left _ (evalArt5_3SecondLimb_ne_conf _)
  apply verdict_and_viol_left _
    (applyArt15Derogation_ne_conf _ _ _ (evalArt5_3Promptness_ne_conf r _ _ _ _ _))
  unfold evalArt5_3FirstLimbOfficerAndMerits
  simp only [hpos, Verdict.allOf, hrel, Verdict.requireFact]
  apply verdict_and_viol_right (evalArt5_3Officer_ne_conf _)
  apply verdict_and_viol_right (requireFact_ne_conf _ _ _)
  apply verdict_and_viol_right (requireFact_ne_conf _ _ _)
  apply verdict_and_viol_right (requireEvaluative_ne_conf _ _ _)
  exact verdict_and_viol_left rfl (requireFact_ne_conf _ _ _)

/-- Theorem 38: Under *Buzadji v. Moldova* [GC], continued pre-trial remand without relevant
    and sufficient reasons violates Art. 5 § 3 even when reasonable suspicion persists, AND
    omitting second-limb evaluative fields defaults safely to `.unknown` (`.undet`), never `.sat`. -/
theorem art5_3_buzadji_reasons_and_safe_unknown_defaults (r : Article5Reading)
    (c : Article5Case) (p : GroundCParams)
    (hg : c.ground = .groundC_criminalSuspicionOrPrevention p)
    (hrem : c.art5_3.secondLimb.remandContinuedBeyondInitialAppearance = true)
    (hreas : c.art5_3.secondLimb.relevantAndSufficientReasons = .no) :
    (evalArt5_3 r c).status = .viol ∧
    (evalArt5_3SecondLimb { remandContinuedBeyondInitialAppearance := true }).status = .undet := by
  constructor
  · unfold evalArt5_3
    simp only [hg]
    apply verdict_and_viol_right
      (verdict_and_ne_conf
        (evalArt5_3FirstLimbOfficerAndMerits_ne_conf c.art5_3)
        (applyArt15Derogation_ne_conf _ _ _ (evalArt5_3Promptness_ne_conf r _ _ _ _ _)))
    unfold evalArt5_3SecondLimb
    simp only [hrem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Verdict.allOf, hreas,
      Verdict.requireEvaluative]
    apply verdict_and_viol_right (requireEvaluative_ne_conf _ _ _)
    apply verdict_and_viol_left rfl
    exact verdict_and_ne_conf (requireEvaluative_ne_conf _ _ _) (requireEvaluative_ne_conf _ _ _)
  · decide

/-- Theorem 39: A 72-hour criminal-suspicion delay (with no avoidable delay and no *Rigopoulos*
    impossibility) diverges across the promptness axis: open-texture `.undet` under
    `.standardFourDayCeiling` vs. `.viol` under `.strictFortyEightHourCeiling`. -/
theorem art5_3_intermediate_72h_diverges_across_promptness_axis (r : Article5Reading) :
    (r.promptnessThreshold = .standardFourDayCeiling →
      (evalArt5_3Promptness r .criminalSuspicion (some 72) .unknown .no .no).status = .undet) ∧
    (r.promptnessThreshold = .strictFortyEightHourCeiling →
      (evalArt5_3Promptness r .criminalSuspicion (some 72) .unknown .no .no).status = .viol) := by
  cases r with
  | mk _ _ t _ =>
    cases t <;> simp [evalArt5_3Promptness, Verdict.requireEvaluative, Verdict.and,
      Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.mkViol, StatusTag.and]

/-- Theorem 40: Outside *De Wilde* incorporated review, lacking EITHER binding power to order
    release OR adversarial proceedings with equality of arms unconditionally violates Art. 5 § 4. -/
theorem art5_4_no_release_power_or_adversarial_violates_non_incorporated (r : Article5Reading)
    (c : Article5Case)
    (hni : isDeWildeIncorporatedReview r c.ground c.art5_4 = false)
    (hfail : c.art5_4.powerToOrderBindingRelease = .no ∨
             c.art5_4.adversarialAndEqualityOfArms = .no) :
    (evalArt5_4 r c).status = .viol := by
  unfold evalArt5_4
  simp only [hni, Bool.false_eq_true, ↓reduceIte, Verdict.allOf]
  rcases hfail with hrel | hadv
  · rw [hrel]
    apply verdict_and_viol_right (requireFact_ne_conf _ _ _)
    apply verdict_and_viol_right (requireEvaluative_ne_conf _ _ _)
    apply verdict_and_viol_right (requireEvaluative_ne_conf _ _ _)
    apply verdict_and_viol_left rfl
    exact verdict_and_ne_conf (requireEvaluative_ne_conf _ _ _) (requireEvaluative_ne_conf _ _ _)
  · rw [hadv]
    apply verdict_and_viol_right (requireFact_ne_conf _ _ _)
    apply verdict_and_viol_right (requireEvaluative_ne_conf _ _ _)
    apply verdict_and_viol_left rfl
    exact verdict_and_ne_conf (requireFact_ne_conf _ _ _)
      (verdict_and_ne_conf (requireEvaluative_ne_conf _ _ _) (requireEvaluative_ne_conf _ _ _))

/-- Theorem 41: *De Wilde* incorporated review diverges across the Art. 5 § 4 axis for a valid
    fixed-term Art. 5 § 1(a) conviction with causal link, and NEVER applies when the conviction
    by a competent court or causal link does not hold. -/
theorem art5_4_deWilde_requires_valid_conviction_and_causal_link (r : Article5Reading) :
    let fixedConvictionNoSeparateReview : Article5Case :=
      { measure      := .clearDeprivation
        validConsent := .no
        ground       := .groundA_conviction ⟨.yes, .yes, true⟩
        lawfulness   := fullyLawfulArt5_1
        art5_2       := compliantArt5_2
        art5_3       := compliantArt5_3
        art5_4       := ⟨false, .no, .no, .no, .no, .no, .no⟩
        art5_5       := compliantArt5_5 }
    (r.art5_4Review = .deWildeIncorporatedForFixedSentence →
      (evalArt5_4 r fixedConvictionNoSeparateReview).status = .sat) ∧
    (r.art5_4Review = .continuousIndependentReview →
      (evalArt5_4 r fixedConvictionNoSeparateReview).status = .viol) ∧
    isDeWildeIncorporatedReview r (.groundA_conviction ⟨.no, .yes, true⟩)
      fixedConvictionNoSeparateReview.art5_4 = false ∧
    isDeWildeIncorporatedReview r (.groundA_conviction ⟨.yes, .no, true⟩)
      fixedConvictionNoSeparateReview.art5_4 = false := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 42: Art. 5 § 5 compensation semantics:
    (a) Triggers on any Art. 5 §§ 1–4 `.viol` (`.viol` if remedy `.no`).
    (b) Yields `.sat` when `v1to4 = .sat` and no domestic breach is acknowledged.
    (c) Preserves `.conf` collisions (NEVER converts `.conf` into `.sat`).
    (d) Preserves `.openTexture` uncertainty when `v1to4 = .undet` (NEVER converts
        `.openTexture` into pure `.missingFact`). -/
theorem art5_5_triggers_on_viol_and_preserves_conf_and_openTexture
    (v1to4 : Verdict) (inp5 : Art5_5Input) :
    (v1to4.status = .viol → inp5.enforceableCompensationRemedyExists = .no →
      (evalArt5_5 v1to4 inp5).status = .viol) ∧
    (v1to4.status = .sat → inp5.domesticBreachAcknowledged = false →
      (evalArt5_5 v1to4 inp5).status = .sat) ∧
    (v1to4.status = .conf →
      (evalArt5_5 v1to4 inp5).status = .conf) ∧
    (v1to4.status = .undet → v1to4.hasOpenTexture = true →
      inp5.domesticBreachAcknowledged = false →
      inp5.enforceableCompensationRemedyExists ≠ .yes →
      (evalArt5_5 v1to4 inp5).status = .undet ∧
      (evalArt5_5 v1to4 inp5).hasOpenTexture = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hv hno
    simp [evalArt5_5, hv, hno, Verdict.requireFact, Verdict.mkViol]
  · intro hs hda
    simp [evalArt5_5, hs, hda, Verdict.mkSat]
  · intro hc
    unfold evalArt5_5
    simp only [hc]
    split
    · rw [verdict_and_status, hc]
      rfl
    · exact hc
  · intro hu hot hda hne
    unfold evalArt5_5
    simp only [hu, hda, hot, Bool.false_eq_true, ↓reduceIte]
    cases hrem : inp5.enforceableCompensationRemedyExists with
    | yes => exact absurd hrem hne
    | no => simp [Verdict.mkUndet, Verdict.hasOpenTexture]
    | unknown => simp [Verdict.mkUndet, Verdict.hasOpenTexture]

/-! #### 8.6 Landmark Grand Chamber & Plenary Case Theorems -/

/-- Theorem 43: *Brogan and Others v. UK* [Plenary] — 102 hours (4 days 6 hours) without
    judicial appearance violates Art. 5 § 3 (and Art. 5 § 5) across ALL 16 readings. -/
theorem case_brogan_v_uk_violates_art5_3_all_readings (r : Article5Reading) :
    (evalArt5_3 r broganCase).status = .viol ∧
    (evalArticle5 r broganCase).status = .viol := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 44: *McKay v. UK* [GC] — 40-hour automatic appearance before an independent
    magistrate with merits scrutiny, power to release, and reasoned remand decision
    complies across ALL 16 readings. -/
theorem case_mckay_v_uk_gc_compliant_all_readings (r : Article5Reading) :
    (evalArt5_3 r mckayCase).status = .sat ∧
    (evalArticle5 r mckayCase).status = .sat := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 45: *Buzadji v. Moldova* [GC] — pre-trial detention lacking relevant and sufficient
    reasons violates Art. 5 § 3 across ALL 16 readings even though initial appearance was prompt. -/
theorem case_buzadji_v_moldova_gc_violates_art5_3_all_readings (r : Article5Reading) :
    (evalArt5_3 r buzadjiCase).status = .viol ∧
    (evalArticle5 r buzadjiCase).status = .viol := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 46: *Rigopoulos v. Spain* — 16 days (384 hours) at sea following high-seas
    narcotics interception satisfies Art. 5 § 3 across ALL 16 readings due to wholly
    exceptional material impossibility with no avoidable delay upon arrival. -/
theorem case_rigopoulos_v_spain_material_impossibility_satisfies_art5_3 (r : Article5Reading) :
    (evalArt5_3 r rigopoulosCase).status = .sat ∧
    (evalArticle5 r rigopoulosCase).status = .sat := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 47: Authentic *Winterwerp v. the Netherlands* (§§ 52, 60–67) — psychiatric
    confinement supported by objective medical proof satisfies Art. 5 § 1(e) (`.sat`),
    while the absence of accessible, adversarial Art. 5 § 4 review violates Art. 5 § 4 (`.viol`)
    across ALL 16 readings. -/
theorem case_winterwerp_v_netherlands_art5_1e_sat_and_art5_4_viol (r : Article5Reading) :
    (evalArt5_1 r winterwerpCase).status = .sat ∧
    (evalArt5_4 r winterwerpCase).status = .viol ∧
    (evalArticle5 r winterwerpCase).status = .viol := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 48: Hypothetical unverified psychiatric confinement failing the three cumulative
    *Winterwerp* criteria violates Art. 5 § 1(e) across ALL 16 readings. -/
theorem case_hypothetical_unverified_psychiatric_detention_violates_art5_1e (r : Article5Reading) :
    (evalArt5_1 r hypotheticalUnverifiedPsychiatricDetentionCase).status = .viol ∧
    (evalArticle5 r hypotheticalUnverifiedPsychiatricDetentionCase).status = .viol := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 49: *M. v. Germany* — retroactive extension of preventive detention breaks the
    causal link with the original conviction and violates Art. 5 § 1(a) across ALL 16 readings. -/
theorem case_m_v_germany_preventive_detention_violates_art5_1a (r : Article5Reading) :
    (evalArt5_1 r mVGermanyCase).status = .viol ∧
    (evalArticle5 r mVGermanyCase).status = .viol := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 50: *Saadi v. UK* [GC] — exact Grand Chamber split: 7-day Oakington entry
    detention satisfies Art. 5 § 1(f) (`.sat`, even without strict necessity per §§ 72–74),
    while the 76-hour delay in communicating reasons violates Art. 5 § 2 (`.viol`)
    across ALL 16 readings. -/
theorem case_saadi_v_uk_gc_split_art5_1f_sat_art5_2_viol (r : Article5Reading) :
    (evalArt5_1 r saadiVUkCase).status = .sat ∧
    (evalArt5_2 saadiVUkCase.art5_2).status = .viol ∧
    (evalArticle5 r saadiVUkCase).status = .viol := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 51: *S., V. and A. v. Denmark* [GC] (§§ 118–126, 133–134) — authentic 8-hour
    preventive detention with genuine early release once the concrete risk ceased:
    under `.svaDenmarkStrictSpecific`, BOTH Art. 5 § 1(c) AND Art. 5 § 3 (and overall
    Art. 5) are `.sat`; under `.classicLawlessCriminalProceedings`, Art. 5 § 1(c) is `.viol`. -/
theorem case_sva_v_denmark_gc_8h_early_release_art5_1_and_5_3 (r : Article5Reading) :
    (r.preventiveObligation = .svaDenmarkStrictSpecific →
      (evalArt5_1 r svaDenmarkCase).status = .sat ∧
      (evalArt5_3 r svaDenmarkCase).status = .sat ∧
      (evalArticle5 r svaDenmarkCase).status = .sat) ∧
    (r.preventiveObligation = .classicLawlessCriminalProceedings →
      (evalArt5_1 r svaDenmarkCase).status = .viol) := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 52: *A. and Others v. UK* [GC] and *Lawless v. Ireland (no. 3)* —
    invalid Art. 15 derogation fails to save Belmarsh detention (`.viol`), whereas a valid
    Art. 15 derogation covering Art. 5 § 1 excuses lawful executive internment (`.sat`),
    while raw `evalArt5_1Core` remains `.viol`. -/
theorem case_a_and_others_vs_lawless_art15_derogation (r : Article5Reading) :
    (evalArt5_1 r aAndOthersVUkCase).status = .viol ∧
    (evalArticle5 r aAndOthersVUkCase).status = .viol ∧
    (evalArt5_1Core r lawlessCase.ground lawlessCase.lawfulness).status = .viol ∧
    (evalArt5_1 r lawlessCase).status = .sat := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-! #### 8.7 Rev 3 Closure Theorems (Art. 5 § 3 Derogation Boundary, SVA Early Release,
    Preventive Promptness, Art. 18 Temporal Shift, Continuing Detention, Non-Duplication) -/

/-- Theorem 53 (B1): A valid Art. 15 derogation covering Art. 5 § 3 (`derogatesArt5_3 = true`)
    ONLY excuses promptness timing delay (*Brannigan and McBride*); it NEVER excuses
    substituting a prosecutor for an independent judge (NC15) OR failing substantive merits
    review (`reviewedLawfulnessAndMeritsForAndAgainst = .no`) across ALL 16 readings! -/
theorem art15_derogation_art5_3_never_excuses_prosecutor_or_non_merits_review
    (r : Article5Reading) :
    let validArt5_3Derog : Art15DerogationContext :=
      { derogationInvoked                := true
        publicEmergencyThreateningNation := .yes
        strictlyRequiredByExigencies     := .yes
        consistentWithOtherIntlLaw       := .yes
        formalNoticeArt15_3              := .yes
        safeguardsAgainstAbuse           := .yes
        derogatesArt5_1                  := false
        derogatesArt5_3                  := true }
    let nc15WithDerog : Article5Case :=
      { prosecutorSubstitutesForJudgeCase with derogation := validArt5_3Derog }
    let noMeritsWithDerog : Article5Case :=
      { mckayCase with
        derogation := validArt5_3Derog
        art5_3     := { mckayCase.art5_3 with reviewedLawfulnessAndMeritsForAndAgainst := .no } }
    let branniganTimingDelayWithDerog : Article5Case :=
      { broganCase with derogation := validArt5_3Derog }
    (evalArt5_3 r nc15WithDerog).status = .viol ∧
    (evalArticle5 r nc15WithDerog).status = .viol ∧
    (evalArt5_3 r noMeritsWithDerog).status = .viol ∧
    (evalArticle5 r noMeritsWithDerog).status = .viol ∧
    (evalArt5_3 r branniganTimingDelayWithDerog).status = .sat := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 54 (B4): Under *S., V. and A. v. Denmark* [GC], pure preventive detention
    (`purposeBringBeforeAuthority = .no`) requires actual short early release once the concrete
    risk ceased. A 120-hour unreleased preventive detention yields `.viol` under BOTH
    Art. 5 § 1(c) AND Art. 5 § 3 across ALL 16 readings (including `.svaDenmarkStrictSpecific`),
    and `evalArt5_1Ground` itself rejects unexcused/prolonged pure preventive detention
    (`.viol` when `.no`, `.undet` when `.unknown`, never unconditionally `.sat`). -/
theorem sva_120h_unreleased_preventive_detention_violates_art5_1c_and_5_3
    (r : Article5Reading) :
    let unreleased120hCase : Article5Case :=
      { svaDenmarkCase with
        art5_3 :=
          { svaDenmarkCase.art5_3 with
            posture                        := .detentionContinuingWithoutReview
            hoursBeforeOfficer             := some 120
            releasedPromptlyOnceRiskCeased := .no } }
    let groundNoEarlyRelease : Art5Ground :=
      .groundC_criminalSuspicionOrPrevention
        { limb                               := .preventConcreteOffence
          purposeBringBeforeAuthority        := .no
          reasonableSuspicion                := .no
          concreteAndSpecificOffence         := .yes
          strictlyNecessaryAndLeastIntrusive := .yes
          releasedPromptlyOnceRiskCeased     := .no
          detentionNotProlongedBeyondRisk    := .no }
    let groundUnknownEarlyRelease : Art5Ground :=
      .groundC_criminalSuspicionOrPrevention
        { limb                               := .preventConcreteOffence
          purposeBringBeforeAuthority        := .no
          reasonableSuspicion                := .no
          concreteAndSpecificOffence         := .yes
          strictlyNecessaryAndLeastIntrusive := .yes }
    (evalArt5_1 r unreleased120hCase).status = .viol ∧
    (evalArt5_3 r unreleased120hCase).status = .viol ∧
    (evalArticle5 r unreleased120hCase).status = .viol ∧
    (evalArt5_1Ground r groundNoEarlyRelease).status = .viol ∧
    (evalArt5_1Ground defaultReading groundUnknownEarlyRelease).status = .undet := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 55 (B5): Non-criminal preventive detention under Art. 5 § 1(c) second limb
    (*Guide Art. 5* § 186; *S., V. and A.* [GC]) attracts a strictly shorter promptness
    threshold than criminal-suspicion detention:
    - 8-hour early release is `.sat` across all 16 readings.
    - 18-hour preventive detention with unknown intermediate promptness yields open-texture
      `.undet` under `.standardFourDayCeiling` and `.viol` under `.strictFortyEightHourCeiling`.
    - 48-hour and 96-hour preventive detention (without *Rigopoulos* impossibility) yield `.viol`
      across ALL 16 readings (NEVER `.sat`, unlike 48-hour criminal suspicion!). -/
theorem art5_3_non_criminal_preventive_shorter_promptness_threshold (r : Article5Reading) :
    (evalArt5_3Promptness r .nonCriminalPreventive (some 8) .yes .no .no).status = .sat ∧
    (r.promptnessThreshold = .standardFourDayCeiling →
      (evalArt5_3Promptness r .nonCriminalPreventive (some 18) .unknown .no .no).status = .undet ∧
      (evalArt5_3Promptness r .nonCriminalPreventive (some 18) .unknown .no .no).hasOpenTexture = true) ∧
    (r.promptnessThreshold = .strictFortyEightHourCeiling →
      (evalArt5_3Promptness r .nonCriminalPreventive (some 18) .unknown .no .no).status = .viol) ∧
    (evalArt5_3Promptness r .nonCriminalPreventive (some 48) .yes .no .no).status = .viol ∧
    (evalArt5_3Promptness r .nonCriminalPreventive (some 96) .yes .no .no).status = .viol ∧
    (evalArt5_3Promptness r .criminalSuspicion (some 48) .yes .no .no).status = .sat := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 56 (B2): Art. 18 temporal shift of predominant purpose (*Merabishvili v. Georgia*
    [GC] §§ 308, 353; *Guide Art. 18* § 53) — detention initially pursuing a legitimate aim
    whose predominant purpose later shifts to an ulterior purpose during continued detention
    violates `evalArt18Guard` (with exact violation code) and unconditionally violates
    `evalArt5WithArt18` across ALL 16 readings even under an active valid Art. 15 derogation,
    while remaining cleanly separated from Art. 5 § 5. -/
theorem art18_temporal_shift_to_ulterior_predominant_always_violates
    (r : Article5Reading) (c : Article5Case)
    (hdep : classifyLibertyDeprivation r c.measure c.validConsent = .deprivationArt5)
    (hshift : c.art18Purpose = .shiftedFromLegitimateToUlteriorPredominant) :
    (evalArt18Guard .shiftedFromLegitimateToUlteriorPredominant).status = .viol ∧
    (evalArt18Guard .shiftedFromLegitimateToUlteriorPredominant).violations =
      ["Art5+Art18:predominant_purpose_shifted_to_ulterior_during_detention"] ∧
    (evalArt5WithArt18 r c).status = .viol ∧
    (evalArt5WithArt18 r { mckayCase with art18Purpose := .shiftedFromLegitimateToUlteriorPredominant }).status = .viol ∧
    (evalArt5WithArt18 r { lawlessCase with art18Purpose := .shiftedFromLegitimateToUlteriorPredominant }).status = .viol := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · unfold evalArt5WithArt18
    rw [hdep]
    apply verdict_and_viol_right (evalArticle5_ne_conf r c)
    simp [evalArt18Guard, hshift, Verdict.mkViol]
  · cases r with
    | mk k p t rev =>
      cases k <;> cases p <;> cases t <;> cases rev <;> decide
  · cases r with
    | mk k p t rev =>
      cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 57 (Regression 5): Under `.detentionContinuingWithoutReview`, detention within
    the promptness window (e.g., 0 hours with `unjustifiedAvoidableDelay = .no`) does NOT
    prematurely emit `.viol`; unresolved avoidable delay at 0h yields open-texture `.undet`,
    while avoidable delay at 0h or exceeding the promptness ceiling yields `.viol`. -/
theorem art5_3_continuing_without_review_within_window_not_premature_viol
    (r : Article5Reading) :
    let continuing0hClean : Article5Case :=
      { broganCase with
        art5_3 :=
          { broganCase.art5_3 with
            posture                                := .detentionContinuingWithoutReview
            hoursBeforeOfficer                     := some 0
            unjustifiedAvoidableDelay              := .no
            whollyExceptionalMaterialImpossibility := .no } }
    let continuing0hUnknownDelay : Article5Case :=
      { continuing0hClean with
        art5_3 := { continuing0hClean.art5_3 with unjustifiedAvoidableDelay := .unknown } }
    let continuing0hAvoidableDelay : Article5Case :=
      { continuing0hClean with
        art5_3 := { continuing0hClean.art5_3 with unjustifiedAvoidableDelay := .yes } }
    (evalArt5_3 r continuing0hClean).status = .sat ∧
    (evalArt5_3 r continuing0hUnknownDelay).status = .undet ∧
    (evalArt5_3 r continuing0hUnknownDelay).hasOpenTexture = true ∧
    (evalArt5_3 r continuing0hAvoidableDelay).status = .viol ∧
    (evalArt5_3 r broganCase).status = .viol := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 58 (Regression 6): `evalArticle5` NEVER duplicates `v1to4`'s uncertainty items
    when combining with `evalArt5_5` — when Art. 15 formal notice (or abuse safeguards) is
    `.unknown` and domestic compensation is `.no`, every uncertainty item in `evalArticle5`
    is strictly unique (`uncertain.eraseDups = uncertain`) across ALL 16 readings. -/
theorem evalArticle5_no_duplicate_uncertainties_unknown_derogation_no_compensation
    (r : Article5Reading) :
    let noticeUnknownNoComp : Article5Case :=
      { lawlessCase with
        derogation := { lawlessCase.derogation with formalNoticeArt15_3 := .unknown }
        art5_5     := { domesticBreachAcknowledged := false, enforceableCompensationRemedyExists := .no } }
    let safeguardUnknownNoComp : Article5Case :=
      { lawlessCase with
        derogation := { lawlessCase.derogation with safeguardsAgainstAbuse := .unknown }
        art5_5     := { domesticBreachAcknowledged := false, enforceableCompensationRemedyExists := .no } }
    let vNotice := evalArticle5 r noticeUnknownNoComp
    let vSafeguard := evalArticle5 r safeguardUnknownNoComp
    vNotice.status = .undet ∧
    vNotice.uncertain.eraseDups = vNotice.uncertain ∧
    vNotice.uncertain.length = 3 ∧
    vSafeguard.status = .undet ∧
    vSafeguard.hasOpenTexture = true ∧
    vSafeguard.uncertain.eraseDups = vSafeguard.uncertain ∧
    vSafeguard.uncertain.length = 3 := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Theorem 59 (Regression 6 dual-paragraph derogation): When an Art. 15 derogation covers
    BOTH Art. 5 § 1 AND Art. 5 § 3 (e.g., lack of reasonable suspicion + 102h detention with
    `formalNoticeArt15_3 = .unknown`), `evalArticle5` and `evalArt5_1To4` deduplicate shared
    derogation uncertainty items (`Art15_3:formal_notice_fact` appears once, `eraseDups = id`)
    across ALL 16 readings. -/
theorem evalArticle5_dual_derogation_no_duplicate_formal_notice
    (r : Article5Reading) :
    let dualDerogCase : Article5Case :=
      { broganCase with
        ground := .groundC_criminalSuspicionOrPrevention
          { limb := .reasonableSuspicionOfOffence
            purposeBringBeforeAuthority := .yes
            reasonableSuspicion := .no
            concreteAndSpecificOffence := .no
            strictlyNecessaryAndLeastIntrusive := .no }
        derogation :=
          { lawlessCase.derogation with
            derogatesArt5_1 := true
            derogatesArt5_3 := true
            formalNoticeArt15_3 := .unknown }
        art5_5 := { domesticBreachAcknowledged := false, enforceableCompensationRemedyExists := .no } }
    let v14 := evalArt5_1To4 r dualDerogCase
    let vFull := evalArticle5 r dualDerogCase
    v14.status = .undet ∧
    v14.uncertain.eraseDups = v14.uncertain ∧
    vFull.status = .undet ∧
    vFull.uncertain.eraseDups = vFull.uncertain ∧
    (vFull.uncertain.filter (· == .missingFact "Art15_3:formal_notice_fact")).length = 1 := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-! ### Objective-Only Non-Circular Evaluator (Article 5 Judicial Balancing Locked to `.unknown`) -/

/-- Strip all evaluative judicial-assessment fields from `Art5Ground`, locking them
    to `.unknown` so callers cannot pre-supply proportionality, reasonable suspicion,
    causal link, or last-resort conclusions. -/
def stripEvaluativeArt5Ground : Art5Ground → Art5Ground
  | .groundA_conviction p =>
    .groundA_conviction { p with sufficientCausalLink := .unknown }
  | .groundB_courtOrderOrObligation (.courtOrderNonCompliance p) =>
    .groundB_courtOrderOrObligation (.courtOrderNonCompliance { p with proportionalityAndOpportunity := .unknown })
  | .groundB_courtOrderOrObligation (.statutoryObligationFulfilment p) =>
    .groundB_courtOrderOrObligation (.statutoryObligationFulfilment { p with necessityAndFairBalance := .unknown })
  | .groundC_criminalSuspicionOrPrevention p =>
    .groundC_criminalSuspicionOrPrevention
      { p with
        reasonableSuspicion := .unknown
        strictlyNecessaryAndLeastIntrusive := .unknown
        detentionNotProlongedBeyondRisk := .unknown }
  | .groundD_minor p =>
    .groundD_minor { p with shortInterimPreparatoryToEducationalPlace := .unknown }
  | .groundE_socialMedical (.infectiousDisease d _) =>
    .groundE_socialMedical (.infectiousDisease d .unknown)
  | .groundE_socialMedical (.unsoundMind p) =>
    .groundE_socialMedical (.unsoundMind
      { p with
        kindOrDegreeWarrantingCompulsoryConfinement := .unknown
        urgentEmergencyAdmissionPendingPromptMedicalExam := .unknown })
  | .groundE_socialMedical (.alcoholicOrDrugAddict d _) =>
    .groundE_socialMedical (.alcoholicOrDrugAddict d .unknown)
  | .groundE_socialMedical (.vagrant v) =>
    .groundE_socialMedical (.vagrant v)
  | .groundF_immigrationExtradition limb => .groundF_immigrationExtradition limb
  | .outsideClosedList s => .outsideClosedList s

/-- Strip evaluative threshold conditions (`Austin` kettling necessity/least-intrusive
    assessment) so callers cannot smuggle `austinMet := .yes` to force `.sat` in
    objective-only mode. -/
def stripEvaluativeArt5Measure : LibertyMeasureKind → LibertyMeasureKind
  | .kettlingPublicOrderCordon _ fb => .kettlingPublicOrderCordon .unknown fb
  | other => other

/-- Strip all evaluative judicial-assessment fields from `Article5Case` across Art. 5 §§ 1–4,
    threshold *Austin* kettling / consent smuggling, and Art. 15 derogation exigencies,
    preserving every objective statutory/treaty gate (closed ground list, domestic procedure
    prescribed by law, judicial officer kind, 96h promptness ceiling when no material
    impossibility is claimed, automatic review, hearing in person, binding release power,
    structural independence, formal Art. 15 notice, and Art. 5 § 5 compensation). -/
def stripEvaluativeArt5 (c : Article5Case) : Article5Case :=
  let cleanedConsent :=
    match c.validConsent with
    | .yes => .unknown
    | other => other
  let cleanedRigopoulos :=
    match c.art5_3.whollyExceptionalMaterialImpossibility with
    | .yes => .unknown
    | other => other
  { c with
    measure := stripEvaluativeArt5Measure c.measure
    validConsent := cleanedConsent
    ground := stripEvaluativeArt5Ground c.ground
    lawfulness :=
      { c.lawfulness with
        qualityOfLawForeseeable := .unknown
        saadi :=
          { c.lawfulness.saadi with
            closelyConnectedToGround := .unknown
            reasonableDurationForPurpose := .unknown
            strictNecessityProportionality := .unknown } }
    derogation :=
      { c.derogation with
        strictlyRequiredByExigencies := .unknown
        safeguardsAgainstAbuse := .unknown }
    art5_2 := { c.art5_2 with informedPromptly := .unknown }
    art5_3 :=
      { c.art5_3 with
        promptnessInIntermediateWindow := .unknown
        unjustifiedAvoidableDelay := .unknown
        whollyExceptionalMaterialImpossibility := cleanedRigopoulos
        releasedPromptlyOnceRiskCeased := .unknown
        reviewedLawfulnessAndMeritsForAndAgainst := .unknown
        secondLimb :=
          { c.art5_3.secondLimb with
            reasonableSuspicionPersists := .unknown
            relevantAndSufficientReasons := .unknown
            specialDiligenceInProceedings := .unknown
            consideredAlternativeMeasures := .unknown } }
    art5_4 :=
      { c.art5_4 with
        reviewCoversLawfulnessSubstantively := .unknown
        adversarialAndEqualityOfArms := .unknown
        decidedSpeedily := .unknown
        periodicReviewWhenGroundMayChange := .unknown } }

/-- Non-circular objective-only Art. 5 evaluator: checks all objective treaty bars
    while locking every evaluative judicial-balancing field to `.unknown`. -/
def evalArt5ObjectiveOnly (r : Article5Reading) (c : Article5Case) : Verdict :=
  evalArticle5 r (stripEvaluativeArt5 c)

/-- **Universal Non-Circularity Theorem (Art. 5)**: `evalArt5ObjectiveOnly` is
    mathematically invariant to caller-supplied evaluative fields (`qualityOfLawForeseeable`,
    `reasonableDurationForPurpose`, `strictNecessityProportionality`, `unjustifiedAvoidableDelay`,
    `relevantAndSufficientReasons`, `decidedSpeedily`, `strictlyRequiredByExigencies`). -/
theorem evalArt5ObjectiveOnly_ignores_supplied_evaluative
    (r : Article5Reading) (c : Article5Case)
    (q1 q2 d1 d2 s1 s2 u1 u2 r1 r2 sp1 sp2 ex1 ex2 : TriBool) :
    evalArt5ObjectiveOnly r
      { c with
        lawfulness :=
          { c.lawfulness with
            qualityOfLawForeseeable := q1
            saadi := { c.lawfulness.saadi with
              reasonableDurationForPurpose := d1
              strictNecessityProportionality := s1 } }
        derogation := { c.derogation with strictlyRequiredByExigencies := ex1 }
        art5_3 :=
          { c.art5_3 with
            unjustifiedAvoidableDelay := u1
            secondLimb := { c.art5_3.secondLimb with relevantAndSufficientReasons := r1 } }
        art5_4 := { c.art5_4 with decidedSpeedily := sp1 } } =
    evalArt5ObjectiveOnly r
      { c with
        lawfulness :=
          { c.lawfulness with
            qualityOfLawForeseeable := q2
            saadi := { c.lawfulness.saadi with
              reasonableDurationForPurpose := d2
              strictNecessityProportionality := s2 } }
        derogation := { c.derogation with strictlyRequiredByExigencies := ex2 }
        art5_3 :=
          { c.art5_3 with
            unjustifiedAvoidableDelay := u2
            secondLimb := { c.art5_3.secondLimb with relevantAndSufficientReasons := r2 } }
        art5_4 := { c.art5_4 with decidedSpeedily := sp2 } } := by
  rfl

/-- Concrete Art. 5 objective-only witness: even with every evaluative field locked to
    `.unknown`, a public prosecutor who may later prosecute (*Schiesser*/*Medvedyev* [GC])
    still yields `.viol` across all 16 readings. -/
theorem evalArt5ObjectiveOnly_catches_prosecutor_violation (r : Article5Reading) :
    (evalArt5ObjectiveOnly r
      { broganCase with
        art5_3 := { broganCase.art5_3 with
          posture := .broughtBeforeJudge
          officer := .prosecutorWhoMayLaterProsecute
          hoursBeforeOfficer := some 24 } }).status = .viol := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

/-- Concrete Art. 5 objective-only witness: (a) smuggling `austinMet := .yes` on kettling
    never forces `.sat` in objective-only mode; (b) 102h *Brogan* detention with
    `whollyExceptionalMaterialImpossibility := .no` still yields `.viol` across all 16 readings. -/
theorem evalArt5ObjectiveOnly_blocks_austin_and_catches_brogan_102h (r : Article5Reading) :
    (evalArt5ObjectiveOnly r
      { broganCase with
        measure := .kettlingPublicOrderCordon .yes .clearDeprivation }).status ≠ .sat ∧
    (evalArt5ObjectiveOnly r broganCase).status = .viol := by
  cases r with
  | mk k p t rev =>
    cases k <;> cases p <;> cases t <;> cases rev <;> decide

end Echr.Reasoning.Article5Defeasible

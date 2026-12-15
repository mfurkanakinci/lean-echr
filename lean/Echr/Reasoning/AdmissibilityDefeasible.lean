/-
  Echr/Reasoning/AdmissibilityDefeasible.lean
  Module M2 of `lean-echr`: Defeasible formalization of ECHR admissibility criteria
  (Convention Articles 33, 34, and 35; Protocol No. 14 Arts. 12 & 20; Protocol No. 15
  Arts. 4, 5, and 8 § 3; Rules of Court Rule 47 §§ 4, 5.1, 6(a)-(b); and Grand Chamber
  admissibility jurisprudence).

  Design principles:
    - Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
    - Exact Gregorian calendar arithmetic via `Echr.Core.Date.SimpleDate`:
        * Separate `finalDecisionTakenDate` (governs the 6-month vs. 4-month regime under
          Protocol No. 15 Art. 8 § 3 & *Orhan v. Turkiye*) from `timeLimitStartDate`
          (service/notification date or one-off act / knowledge date where no effective
          domestic remedy exists).
        * 2020 ECtHR COVID-19 Presidential extensions (16 March & 9 April 2020): under
          `canonicalReading` (*Saakashvili v. Georgia* (dec.) §§ 46–59; *Kryuk v. Ukraine*
          § 20; *Hajili v. Azerbaijan* §§ 7–9), the total 3-month extension applies whenever
          EITHER the clock-start date OR the normal 6-month expiry falls within
          `2020-03-16 .. 2020-06-15`.
        * Corresponding-date rule with end-of-month clamping and no weekend/holiday rollover
          (*Sabri Gunes v. Turkey* [GC]).
        * Continuing situations with *Varnava* / *Mocanu* due-diligence checks enforced
          across ALL branches whenever `continuingSituation = .yes` (whether or not
          `situationEndDate` or `finalDecisionTakenDate` is present).
        * Universal calendar validity and chronological order guards
          (`finalDecisionTakenDate <= timeLimitStartDate <= effectiveIntroDate <= examinationDate`).
    - Art. 34 standing (natural person, NGO, group of individuals; governmental organisations
      excluded per *Radio France* § 26, *Islamic Republic of Iran Shipping Lines* §§ 80–81,
      and *Slovenia v. Croatia* [GC] §§ 61–64), safe `.unknown` defaults for contested
      public-law entity independence and *Roman Zakharov v. Russia* [GC] § 171 potential-victim
      criteria, *Scordino (no. 1)* [GC] dual-condition loss of victim status preserving both
      factual and evaluative uncertainties, and Respondent-State non-hindrance under Art. 34
      sentence 2 / Rule 39 (*Mamatkulov and Askarov* [GC]).
    - Art. 35 § 1 exhaustion (*Vuckovic and Others v. Serbia* [GC]) with explicit three-prong
      administrative-practice dispensation (repeated incompatible acts + official tolerance +
      resulting futility/ineffectiveness of remedies) and Kleene-monotonic short-circuiting
      when exhausted in substance and form.
    - Rule 47 formal compliance decoupled between § 5.1 (examination bar, evaluated
      independently so violations are never dropped when dates are missing) and § 6(a)-(b)
      (date-of-introduction interruption including Court § 6(b) discretion), temporally anchored
      to the `2014-01-01` Rule 47 reform.
    - Art. 35 § 2(a)-(b) anonymity vs. Rule 47 § 4 confidentiality, explicit substantial
      sameness (*Harkins v. UK* [GC]) defeated by relevant new information, and Art. 33
      inter-State exemption from Art. 35 §§ 2–3.
    - Art. 35 § 3(a) distinguishing factual missingness from evaluative open texture for
      incompatibility, manifestly ill-founded, and abuse of the right of application.
    - Art. 35 § 3(b) (*Korolev v. Russia* (dec.)) with Protocol No. 14 (`2010-06-01` &
      Art. 20 transitional protection), Safeguard 1 (always active), Safeguard 2 (pre-`2021-08-01`
      only, deleted by Protocol No. 15 Art. 5) short-circuiting unknown Safeguard 1, and a
      proven semantic bridge to `Echr.Core.Defeasible.computeGrounded` reinstatement.
    - 16-reading interpretive coordinate space (`AdmissibilityReading`, 4 orthogonal doctrinal
      axes) separating reading-invariant treaty rules from doctrinal boundary choices.
-/

import Echr.Core.Date
import Echr.Core.Verdict
import Echr.Core.Defeasible
import Echr.Core.AxisDecisiveness

namespace Echr.Reasoning.AdmissibilityDefeasible

open Echr.Core.Date
open Echr.Core.Verdict
open Echr.Core.Defeasible
open Echr.Core.AxisDecisiveness

/-! ### 1. Procedural Milestone & Interpretive Coordinate Space (`2^4 = 16` Readings) -/

/-- Entry into force of the strict Rule 47 reform (amended Rule 47 §§ 5.1 & 6(a)-(b)):
    1 January 2014. -/
def rule47StrictReformDate : SimpleDate := ⟨2014, 1, 1⟩

/-- Axis 1: Exhaustion of domestic remedies formalism under Art. 35 § 1. -/
inductive ExhaustionReading where
  /-- Canonical *Vuckovic and Others v. Serbia* [GC] standard: raising the complaint in
      substance suffices and excessive domestic procedural formalism does not bar access. -/
  | vuckovicFlexible
  /-- Strict formalist reading: failure to observe domestic procedural formalities bars
      exhaustion even where domestic courts acted with excessive formalism. -/
  | strictFormalist
  deriving DecidableEq, Repr

/-- Axis 2: Application of the 2020 ECtHR COVID-19 Presidential extensions
    (16 March 2020: +1 month for `2020-03-16..2020-04-15`;
     9 April 2020: +2 months for `2020-04-16..2020-06-15`). -/
inductive CovidExtensionReading where
  /-- Canonical ECtHR Presidential decisions as interpreted in *Saakashvili v. Georgia*
      (dec., §§ 46–59), *Kryuk v. Ukraine* (§ 20), and *Hajili v. Azerbaijan* (§§ 7–9):
      the total 3-month extension applies whenever EITHER the time-limit start date OR the
      normal 6-month expiry date falls within `2020-03-16..2020-06-15`. -/
  | cumulativeSaakashvili
  /-- Doctrinal counterfactual (explicitly distinct from *Saakashvili* §§ 46–59 and
      *Kryuk* § 20): applies extensions strictly to the normal 6-month expiry window by
      window (Window 1 `2020-03-16..2020-04-15` gets +1m chaining into Window 2 +2m = +3m;
      Window 2 alone `2020-04-16..2020-06-15` gets +2m; deadlines merely starting in the
      COVID window whose normal expiry falls after `2020-06-15` receive 0 extension). -/
  | counterfactualWindowedTwoMonth
  deriving DecidableEq, Repr

/-- Axis 3: Potential-victim standing under Art. 34. -/
inductive PotentialVictimReading where
  /-- Canonical *Klass v. Germany* / *Roman Zakharov v. Russia* [GC] (§ 171) standard:
      potential-victim status is recognized where the applicant satisfies the *Zakharov*
      criteria (legislative scope affecting the applicant and lack of effective domestic
      remedies against secret surveillance or chilling measures). -/
  | zakharovSecretSurveillance
  /-- Restrictive standing reading: rejects abstract potential-victim claims absent
      direct or indirect harm. -/
  | strictDirectHarmOnly
  deriving DecidableEq, Repr

/-- Axis 4: Rule 47 formal compliance strictness. -/
inductive Rule47StrictnessReading where
  /-- Canonical temporal Rule 47 regime anchored at `2014-01-01`:
      - Effective introduction date `< 2014-01-01`: pre-2014 flexible substantive-notice
        regime applies.
      - Effective introduction date `>= 2014-01-01`: strict post-2014 Rule 47 § 5.1
        (examination bar unless § 5.1(a)-(c)) and § 6(a)-(b) (complete form or Court
        § 6(b) decision required to interrupt the Art. 35 § 1 time-limit). -/
  | strictRule47Post2014
  /-- Doctrinal counterfactual flexible-notice reading: a summary letter identifying the
      applicant, respondent State, and substance of the complaint suffices even after
      `2014-01-01`. -/
  | flexibleSubstantiveNotice
  deriving DecidableEq, Repr

/-- Complete 4-axis interpretive coordinate tuple (`2^4 = 16` readings). -/
structure AdmissibilityReading where
  exhaustion      : ExhaustionReading
  covidExtension  : CovidExtensionReading
  potentialVictim : PotentialVictimReading
  rule47          : Rule47StrictnessReading
  deriving DecidableEq, Repr

/-- Canonical Strasbourg Grand Chamber admissibility reading. -/
def canonicalReading : AdmissibilityReading :=
  ⟨.vuckovicFlexible, .cumulativeSaakashvili, .zakharovSecretSurveillance, .strictRule47Post2014⟩

/-- Exhaustive enumeration of all 16 interpretive readings. -/
def allReadings : List AdmissibilityReading :=
  let exhs : List ExhaustionReading := [.vuckovicFlexible, .strictFormalist]
  let covs : List CovidExtensionReading := [.cumulativeSaakashvili, .counterfactualWindowedTwoMonth]
  let pvs  : List PotentialVictimReading := [.zakharovSecretSurveillance, .strictDirectHarmOnly]
  let r47s : List Rule47StrictnessReading := [.strictRule47Post2014, .flexibleSubstantiveNotice]
  exhs.flatMap fun e =>
    covs.flatMap fun c =>
      pvs.flatMap fun p =>
        r47s.map fun r => ⟨e, c, p, r⟩

/-! ### 2. Domain Data Structures (Arts. 33, 34, 35 & Rule 47) -/

/-- Convention application channel: Art. 34 individual vs. Art. 33 inter-State. -/
inductive ApplicationChannel where
  | individualArt34
  | interStateArt33
  deriving DecidableEq, Repr

/-- Applicant legal personality classification for Art. 34 standing. -/
inductive ApplicantKind where
  | naturalPerson
  | nonGovernmentalOrg
  | groupOfIndividuals
  /-- Governmental organisation exercising public authority or controlled by the State
      (*Radio France and Others v. France* (dec.) § 26; *Islamic Republic of Iran Shipping
      Lines v. Turkey* §§ 80–81; *Slovenia v. Croatia* [GC] §§ 61–64). Excluded from Art. 34. -/
  | governmentalOrg
  /-- Public-law or state-affiliated entity whose NGO status must be assessed under the
      *Radio France* § 26 criteria (legal status, prerogatives conferred, nature/context of
      activity, and institutional/operational independence from political authorities). -/
  | publicLawEntityContested
  deriving DecidableEq, Repr

/-- Victim status category under Art. 34. -/
inductive VictimCategory where
  | directVictim
  | indirectVictim
  | potentialVictim
  | actioPopularis
  deriving DecidableEq, Repr

/-- Respondent-State compliance with Art. 34 sentence 2 (non-hindrance of effective
    exercise of the right of individual petition, including Rule 39 interim measures). -/
structure Art34HindranceFacts where
  stateHinderedPetition        : TriBool := .no
  rule39InterimMeasureBreached : TriBool := .no
  deriving DecidableEq, Repr

/-- Structured factual and procedural record for ECHR admissibility assessment. -/
structure AdmissibilityCase where
  channel : ApplicationChannel := .individualArt34
  /-- For Art. 33 inter-State applications: is the applicant a High Contracting Party? -/
  isHighContractingParty : TriBool := .yes

  -- Art. 34 standing and victim status
  applicantKind : ApplicantKind := .naturalPerson
  /-- *Radio France* § 26 / *Islamic Republic of Iran Shipping Lines* §§ 80–81 /
      *Slovenia v. Croatia* [GC] §§ 61–64 institutional and operational independence of a
      contested public-law entity from political authorities. Safe default: `.unknown`. -/
  publicLawEntityIndependent : TriBool := .unknown
  victimCategory : VictimCategory := .directVictim
  /-- *Roman Zakharov v. Russia* [GC] § 171 potential-victim criteria: (i) scope of the
      secret surveillance or chilling legislation affecting the applicant, and (ii) lack of
      effective domestic remedies at national level. Safe default: `.unknown`. -/
  potentialVictimDemonstrated : TriBool := .unknown
  victimStatusSubstantiated : TriBool := .yes
  /-- *Scordino (no. 1)* [GC] prong 1: domestic authorities acknowledged the breach. -/
  domesticAcknowledgmentOfBreach : TriBool := .no
  /-- *Scordino (no. 1)* [GC] prong 2: domestic authorities afforded adequate redress. -/
  domesticAdequateRedress : TriBool := .no

  -- Art. 35 § 1 exhaustion of domestic remedies (*Vuckovic and Others v. Serbia* [GC])
  effectiveRemedyExists : TriBool := .yes
  structurallyIneffective : TriBool := .no
  /-- *Vuckovic* § 73 / *Georgia v. Russia (I)* [GC] administrative-practice prong 1:
      repetition of acts incompatible with the Convention. -/
  adminPracticeRepeatedActs : TriBool := .no
  /-- *Vuckovic* § 73 administrative-practice prong 2: official tolerance by State authorities. -/
  adminPracticeOfficialTolerance : TriBool := .no
  /-- *Vuckovic* § 73 administrative-practice prong 3: practice renders domestic remedies
      futile or ineffective in practice. -/
  adminPracticeRendersRemediesFutile : TriBool := .no
  specialCircumstancesDispensation : TriBool := .no
  exhaustedInSubstance : TriBool := .yes
  compliedWithFormalRules : TriBool := .yes
  excessiveFormalismByDomesticCourt : TriBool := .no

  -- Art. 35 § 1 time-limit, *Orhan v. Turkiye* date separation & continuing situation
  /-- Date on which the final domestic decision was TAKEN (selects the 6-month vs. 4-month
      regime relative to `2022-02-01` per Protocol No. 15 Art. 8 § 3 & *Orhan v. Turkiye*). -/
  finalDecisionTakenDate : Option SimpleDate := none
  /-- Date on which the Art. 35 § 1 clock begins to run:
      - Written decision service/notification date (may be later than `finalDecisionTakenDate`,
        as in *Orhan v. Turkiye*), OR
      - Event/knowledge date for a one-off act with no effective domestic remedy when
        `finalDecisionTakenDate = none` and `continuingSituation = .no`.
      When `finalDecisionTakenDate = some d` and `timeLimitStartDate = none`, the clock runs
      from `d` (e.g., oral pronouncement / same-day service). -/
  timeLimitStartDate : Option SimpleDate := none
  /-- Date on which the applicant sent the application to the Court. -/
  applicationDate : SimpleDate := ⟨2023, 5, 1⟩
  /-- Whether the complaint concerns a continuing situation without effective domestic remedy. -/
  continuingSituation : TriBool := .no
  /-- Date on which the continuing situation ended (valid only when `continuingSituation = .yes`). -/
  situationEndDate : Option SimpleDate := none
  /-- *Varnava* / *Mocanu* due-diligence requirement in disappearance or investigation cases. -/
  dueDiligenceRequired : Bool := false
  /-- Whether the applicant exercised *Varnava* due diligence (evaluated whenever
      `continuingSituation = .yes` and `dueDiligenceRequired = true`, regardless of
      whether `situationEndDate` is `none` or `some d`). -/
  dueDiligenceExercised : TriBool := .yes

  -- Rule 47 formal compliance (Art. 34 individual applications; Art. 33 uses Rule 46)
  rule47Complete : TriBool := .yes
  /-- Rule 47 § 5.1(a): applicant provided an adequate explanation for non-compliance. -/
  rule47AdequateExplanation : TriBool := .no
  /-- Rule 47 § 5.1(b): application concerns a Rule 39 interim-measure request. -/
  rule47InterimMeasureRequest : TriBool := .no
  /-- Rule 47 § 5.1(c): Court otherwise directed examination. -/
  rule47CourtDirectedOtherwise : TriBool := .no
  /-- Rule 47 § 6(b): Court exercised discretion to decide a different date of introduction. -/
  rule47CourtDecidedDifferentIntroDate : Option SimpleDate := none
  /-- Rule 47 § 6(b): Court considers interruption on `applicationDate` justified despite
      § 6(a) incompleteness. -/
  rule47Section6bDiscretion : TriBool := .no
  /-- Pre-2014 (or flexible counterfactual) substantive notice identifying applicant, State,
      and core complaint. -/
  rule47SubstantiveNoticeGiven : TriBool := .yes

  -- Art. 35 § 2(a)-(b) (Art. 34 individual applications only)
  /-- True anonymity where identity is undisclosed to the Court (Art. 35 § 2(a));
      distinct from Rule 47 § 4 confidentiality from the public. -/
  isAnonymousToCourt : TriBool := .no
  publicAnonymityRequestedRule47_4 : Bool := false
  alreadyExaminedByCourt : TriBool := .no
  submittedToOtherIntlProcedure : TriBool := .no
  /-- Art. 35 § 2(b) & *Harkins v. UK* [GC]: is the matter substantially the same
      (same parties, facts, and complaints)? -/
  matterSubstantiallySame : TriBool := .no
  containsRelevantNewInfo : TriBool := .no

  -- Art. 35 § 3(a) (Art. 34 individual applications only)
  /-- Factual/jurisdictional incompatibility (*ratione temporis/personae/loci*). -/
  incompatibleJurisdictional : TriBool := .no
  /-- Evaluative *ratione materiae* incompatibility with Convention scope. -/
  incompatibleRationeMateriae : TriBool := .no
  /-- Evaluative assessment whether the complaint is manifestly ill-founded. -/
  manifestlyIllFounded : TriBool := .no
  /-- Factual record of deceptive/forged submissions or concealment of core facts. -/
  abuseDeceptiveConductFact : TriBool := .no
  /-- Evaluative assessment whether applicant conduct crosses the Art. 35 § 3(a) abuse threshold. -/
  abuseEvaluativeThresholdMet : TriBool := .no

  -- Art. 35 § 3(b) (Art. 34 individual applications only)
  /-- Date on which the Court examines admissibility. Must satisfy
      `applicationDate <= examinationDate`. Governs Protocol No. 14 (`2010-06-01`) and
      Protocol No. 15 Art. 5 (`2021-08-01`) temporal applicability. -/
  examinationDate : SimpleDate := ⟨2023, 9, 1⟩
  /-- Protocol No. 14 Art. 20 § 2 transitional protection: application was declared
      admissible prior to `2010-06-01`, barring Art. 35 § 3(b) rejection. -/
  declaredAdmissibleBeforeProtocol14 : Bool := false
  sufferedSignificantDisadvantage : TriBool := .yes
  respectForHumanRightsRequiresMerits : TriBool := .no
  dulyConsideredByDomesticTribunal : TriBool := .yes
  deriving DecidableEq, Repr

/-! ### 3. Art. 35 § 1 Time-Limit, Protocol 14/15 & COVID-19 Calendar Calculus -/

/-- Protocol No. 15 Art. 4 & Art. 8 § 3 time-limit regime in months:
    - Final domestic decision taken `< 2022-02-01` -> 6 months.
    - Final domestic decision taken `>= 2022-02-01` -> 4 months. -/
def regimeMonthsForDecision (finalDecisionTakenDate : SimpleDate) : Nat :=
  if finalDecisionTakenDate.lt protocol15FourMonthCutoff then 6 else 4

/-- Apply the 2020 ECtHR COVID-19 Presidential extensions to a pre-Protocol 15 6-month period:
    - Under `cumulativeSaakashvili` (canonical *Saakashvili* §§ 46–59, *Kryuk* § 20,
      *Hajili* §§ 7–9): the total 3-month extension applies whenever EITHER `startDate`
      OR `rawSixMonthDeadline` falls within `2020-03-16..2020-06-15`.
    - Under `counterfactualWindowedTwoMonth` (doctrinal counterfactual distinct from
      *Saakashvili* and *Kryuk*): applies Window 1 (`+1m`, chaining into Window 2 `+2m` = `+3m`)
      and Window 2 (`+2m`) strictly to `rawSixMonthDeadline`. -/
def applyCovidExtension (cov : CovidExtensionReading)
    (startDate rawSixMonthDeadline : SimpleDate) : SimpleDate :=
  match cov with
  | .cumulativeSaakashvili =>
    if startDate.inRange covidExt1Start covidExt2End ||
        rawSixMonthDeadline.inRange covidExt1Start covidExt2End then
      rawSixMonthDeadline.addMonths 3
    else
      rawSixMonthDeadline
  | .counterfactualWindowedTwoMonth =>
    let afterWin1 :=
      if rawSixMonthDeadline.inRange covidExt1Start covidExt1End then
        rawSixMonthDeadline.addMonths 1
      else
        rawSixMonthDeadline
    if afterWin1.inRange covidExt2Start covidExt2End then
      afterWin1.addMonths 2
    else
      afterWin1

/-- Exact Art. 35 § 1 deadline computed from:
    - `regimeDate` (`finalDecisionTakenDate`, or `eventDate` for a no-remedy one-off act),
      which selects 6 months vs. 4 months via `regimeMonthsForDecision`, and
    - `startDate` (`timeLimitStartDate`, e.g. service/notification date per *Orhan v. Turkiye*),
      from which the calendar months run using `SimpleDate.addMonths` (*Sabri Gunes* [GC]). -/
def computeTimeLimitDeadline (r : AdmissibilityReading)
    (regimeDate startDate : SimpleDate) : SimpleDate :=
  let months := regimeMonthsForDecision regimeDate
  let rawDeadline := startDate.addMonths months
  if months == 6 then
    applyCovidExtension r.covidExtension startDate rawDeadline
  else
    rawDeadline

/-- Effective date of introduction for Art. 35 § 1 & Rule 47 temporal checks:
    Rule 47 § 6(b) Court-decided introduction date (if any for individual applications),
    otherwise `applicationDate`. -/
def effectiveIntroDate (c : AdmissibilityCase) : SimpleDate :=
  match c.channel with
  | .interStateArt33 => c.applicationDate
  | .individualArt34 => c.rule47CourtDecidedDifferentIntroDate.getD c.applicationDate

/-- Predicate: is Art. 35 § 3(b) applicable on `examinationDate` under Protocol No. 14
    (`2010-06-01`) and Protocol No. 14 Art. 20 § 2 transitional protection? -/
def isArt35_3bApplicable (c : AdmissibilityCase) : Bool :=
  !(c.examinationDate.lt protocol14EntryIntoForce) && !c.declaredAdmissibleBeforeProtocol14

/-- Predicate: is the Protocol No. 14 Art. 20 § 2 `declaredAdmissibleBeforeProtocol14`
    flag chronologically consistent with `effectiveIntroDate c`?
    An application introduced on or after `2010-06-01` cannot have been declared
    admissible prior to Protocol No. 14's entry into force (`2010-06-01`). -/
def isProtocol14AdmissibilityConsistent (c : AdmissibilityCase) : Bool :=
  !c.declaredAdmissibleBeforeProtocol14 || (effectiveIntroDate c).lt protocol14EntryIntoForce

/-- Predicate: is the pre-Protocol 15 Art. 35 § 3(b) domestic-tribunal safeguard (Safeguard 2)
    still in force on `examinationDate`?
    Deleted immediately upon Protocol No. 15 entry into force on `2021-08-01` (Art. 5). -/
def isSafeguard2Active (examinationDate : SimpleDate) : Bool :=
  examinationDate.lt protocol15EntryIntoForce

/-- Helper: calendar validity of an optional date. -/
def optDateValid : Option SimpleDate → Bool
  | none => true
  | some d => d.isValid

/-- Universal calendar validity check across all provided time-limit / introduction dates.
    For Art. 33 inter-State applications (governed by Rule 46 rather than Rule 47),
    `rule47CourtDecidedDifferentIntroDate` is skipped completely. -/
def allTimeLimitDatesValid (c : AdmissibilityCase) : Bool :=
  c.applicationDate.isValid &&
  optDateValid c.finalDecisionTakenDate &&
  optDateValid c.timeLimitStartDate &&
  optDateValid c.situationEndDate &&
  match c.channel with
  | .interStateArt33 => true
  | .individualArt34 => optDateValid c.rule47CourtDecidedDifferentIntroDate

/-- *Vuckovic and Others v. Serbia* [GC] (§ 73) three-prong administrative-practice
    dispensation: repeated incompatible acts AND official tolerance AND resulting
    futility/ineffectiveness of domestic remedies. -/
def hasAdministrativePracticeDispensation (c : AdmissibilityCase) : TriBool :=
  c.adminPracticeRepeatedActs.and
    (c.adminPracticeOfficialTolerance.and c.adminPracticeRendersRemediesFutile)

/-- Whether strict post-2014 Rule 47 formalism applies on `introDate` under reading `r`. -/
def isStrictRule47Active (r : AdmissibilityReading) (introDate : SimpleDate) : Bool :=
  match r.rule47 with
  | .strictRule47Post2014 => !(introDate.lt rule47StrictReformDate)
  | .flexibleSubstantiveNotice => false

/-! ### 4. Modular Defeasible Evaluators -/

/-- Chronology guard enforcing `applicationDate.isValid`, `examinationDate.isValid`,
    `applicationDate <= examinationDate`, (for Art. 34 individual applications)
    `introDate <= examinationDate`, and (whenever `situationEndDate = some endDate`)
    `endDate.isValid` and `endDate <= examinationDate`.
    Art. 33 inter-State applications skip `rule47CourtDecidedDifferentIntroDate` completely. -/
def evalChronology (c : AdmissibilityCase) : Verdict :=
  if !(c.applicationDate.isValid && c.examinationDate.isValid) then
    Verdict.mkMissing "Art35:invalid_application_or_examination_date"
  else if c.examinationDate.lt c.applicationDate then
    Verdict.mkMissing "Art35:chronology_examination_before_application"
  else
    let vIntro :=
      match c.channel with
      | .interStateArt33 => Verdict.mkSat
      | .individualArt34 =>
        match c.rule47CourtDecidedDifferentIntroDate with
        | none => Verdict.mkSat
        | some introDate =>
          if !introDate.isValid then
            Verdict.mkMissing "Rule47§6(b):invalid_court_decided_date"
          else if c.examinationDate.lt introDate then
            Verdict.mkMissing "Art35:chronology_examination_before_application"
          else
            Verdict.mkSat
    let vSitEnd :=
      match c.situationEndDate with
      | none => Verdict.mkSat
      | some endDate =>
        if !endDate.isValid then
          Verdict.mkMissing "Art35:invalid_situation_end_date"
        else if !(endDate.le c.examinationDate) then
          Verdict.mkMissing "Art35:chronology_situation_end_after_examination"
        else
          Verdict.mkSat
    vIntro.and vSitEnd

/-- Evaluate *Scordino (no. 1)* [GC] loss of victim status:
    An applicant loses victim status ONLY if domestic authorities have BOTH acknowledged
    the Convention breach AND afforded adequate redress.
    When both are `.unknown`, combines `missingFact` (acknowledgment) and `openTexture`
    (adequate redress) via `Verdict.and` so neither uncertainty is dropped. -/
def evalScordinoVictimRetention (acknowledged adequateRedress : TriBool) : Verdict :=
  match acknowledged, adequateRedress with
  | .yes, .yes => Verdict.mkViol "Art.34:loss_of_victim_status_scordino"
  | .no, _ => Verdict.mkSat
  | _, .no => Verdict.mkSat
  | .yes, .unknown => Verdict.mkOpenTexture (.custom "Art.34:scordino_adequate_redress_assessment")
  | .unknown, .yes => Verdict.mkMissing "Art.34:domestic_acknowledgment_fact"
  | .unknown, .unknown =>
    (Verdict.mkMissing "Art.34:domestic_acknowledgment_fact").and
      (Verdict.mkOpenTexture (.custom "Art.34:scordino_adequate_redress_assessment"))

/-- Evaluate Art. 34 standing and victim status (or Art. 33 High Contracting Party status
    for inter-State applications). -/
def evalArt34Standing (r : AdmissibilityReading) (c : AdmissibilityCase) : Verdict :=
  match c.channel with
  | .interStateArt33 =>
    Verdict.requireFact c.isHighContractingParty
      "Art.33:not_high_contracting_party"
      "Art.33:high_contracting_party_status_fact"
  | .individualArt34 =>
    let vStanding :=
      match c.applicantKind with
      | .naturalPerson | .nonGovernmentalOrg | .groupOfIndividuals => Verdict.mkSat
      | .governmentalOrg => Verdict.mkViol "Art.34:governmental_organisation_lacks_standing"
      | .publicLawEntityContested =>
        Verdict.requireEvaluative c.publicLawEntityIndependent
          "Art.34:public_law_entity_lacks_ngo_independence"
          (.custom "Art.34:radio_france_ngo_independence_assessment")
    let vVictimCat :=
      match c.victimCategory with
      | .directVictim | .indirectVictim => Verdict.mkSat
      | .actioPopularis => Verdict.mkViol "Art.34:actio_popularis_inadmissible"
      | .potentialVictim =>
        match r.potentialVictim with
        | .strictDirectHarmOnly =>
          Verdict.mkViol "Art.34:potential_victim_rejected_under_strict_reading"
        | .zakharovSecretSurveillance =>
          Verdict.requireEvaluative c.potentialVictimDemonstrated
            "Art.34:zakharov_potential_victim_criteria_not_met"
            (.custom "Art.34:zakharov_potential_victim_assessment")
    let vSubstantiated :=
      Verdict.requireFact c.victimStatusSubstantiated
        "Art.34:victim_status_not_established"
        "Art.34:victim_status_substantiation_fact"
    let vRetention :=
      evalScordinoVictimRetention c.domesticAcknowledgmentOfBreach c.domesticAdequateRedress
    Verdict.allOf [vStanding, vVictimCat, vSubstantiated, vRetention]

/-- Evaluate Respondent-State compliance with Art. 34 sentence 2 (non-hindrance of the
    effective exercise of the right of individual petition, including Rule 39 interim
    measures per *Mamatkulov and Askarov v. Turkey* [GC]).
    This assesses State compliance rather than applicant admissibility. -/
def evalArt34NonHindrance (h : Art34HindranceFacts) : Verdict :=
  let vHindrance :=
    match h.stateHinderedPetition with
    | .no => Verdict.mkSat
    | .yes => Verdict.mkViol "Art.34:state_hindered_effective_exercise_of_petition"
    | .unknown => Verdict.mkMissing "Art.34:state_hindrance_fact"
  let vRule39 :=
    match h.rule39InterimMeasureBreached with
    | .no => Verdict.mkSat
    | .yes => Verdict.mkViol "Art.34+Rule39:non_compliance_with_interim_measure"
    | .unknown => Verdict.mkMissing "Art.34+Rule39:interim_measure_compliance_fact"
  vHindrance.and vRule39

/-- Helper: has the applicant already satisfied exhaustion in substance and domestic form
    (under reading `r`), so that both `effectiveRemedyExists = .yes` and `.no` yield `.sat`? -/
def exhaustionAttemptSatisfied (r : AdmissibilityReading) (c : AdmissibilityCase) : Bool :=
  match c.exhaustedInSubstance, c.compliedWithFormalRules with
  | .yes, .yes => true
  | .yes, .no =>
    match r.exhaustion, c.excessiveFormalismByDomesticCourt with
    | .vuckovicFlexible, .yes => true
    | _, _ => false
  | _, _ => false

/-- Evaluate Art. 35 § 1 exhaustion of domestic remedies (*Vuckovic and Others v. Serbia* [GC]).
    Defeasibly excused if no effective remedy exists, or if structural ineffectiveness,
    three-prong administrative practice, or special circumstances dispense with exhaustion.
    Kleene-monotonically short-circuits to `.sat` when `effectiveRemedyExists = .unknown`
    and the applicant already exhausted in substance and form. -/
def evalExhaustion (r : AdmissibilityReading) (c : AdmissibilityCase) : Verdict :=
  let dispensed :=
    c.structurallyIneffective.or
      ((hasAdministrativePracticeDispensation c).or c.specialCircumstancesDispensation)
  match c.effectiveRemedyExists with
  | .no => Verdict.mkSat
  | .unknown =>
    if dispensed == .yes || exhaustionAttemptSatisfied r c then
      Verdict.mkSat
    else
      Verdict.mkMissing "Art.35§1:effective_domestic_remedy_existence_fact"
  | .yes =>
    match dispensed with
    | .yes => Verdict.mkSat
    | .no =>
      match c.exhaustedInSubstance with
      | .no => Verdict.mkViol "Art.35§1:domestic_remedies_not_exhausted"
      | .unknown => Verdict.mkMissing "Art.35§1:exhaustion_in_substance_fact"
      | .yes =>
        match c.compliedWithFormalRules with
        | .yes => Verdict.mkSat
        | .unknown => Verdict.mkMissing "Art.35§1:domestic_formal_compliance_fact"
        | .no =>
          match r.exhaustion with
          | .strictFormalist =>
            Verdict.mkViol "Art.35§1:domestic_formalities_not_observed"
          | .vuckovicFlexible =>
            match c.excessiveFormalismByDomesticCourt with
            | .yes => Verdict.mkSat
            | .no => Verdict.mkViol "Art.35§1:domestic_formalities_not_observed"
            | .unknown =>
              Verdict.mkOpenTexture (.custom "Art.35§1:excessive_formalism_assessment")
    | .unknown =>
      if exhaustionAttemptSatisfied r c then
        Verdict.mkSat
      else if c.exhaustedInSubstance == .yes && c.compliedWithFormalRules == .unknown then
        Verdict.mkMissing "Art.35§1:domestic_formal_compliance_fact"
      else
        Verdict.mkMissing "Art.35§1:exhaustion_dispensation_fact"

/-- Evaluate Rule 47 § 5.1 examination bar (Art. 34 individual applications; Art. 33 uses
    Rule 46). Evaluated independently in `evalAdmissibility` so Rule 47 violations are
    NEVER dropped when `timeLimitStartDate = none`. Tied cleanly to `2014-01-01`. -/
def evalRule47ExaminationBar (r : AdmissibilityReading) (c : AdmissibilityCase) : Verdict :=
  match c.channel with
  | .interStateArt33 => Verdict.mkSat
  | .individualArt34 =>
    let introDate := effectiveIntroDate c
    if !introDate.isValid then
      Verdict.mkMissing "Rule47§5.1:invalid_introduction_date"
    else
      let exception5_1 :=
        c.rule47AdequateExplanation.or
          (c.rule47InterimMeasureRequest.or c.rule47CourtDirectedOtherwise)
      if !isStrictRule47Active r introDate then
        match c.rule47Complete, c.rule47SubstantiveNoticeGiven with
        | .yes, _ => Verdict.mkSat
        | _, .yes => Verdict.mkSat
        | .no, .no => Verdict.mkViol "Rule47_5_1:no_substantive_notice_for_examination"
        | .no, .unknown => Verdict.mkMissing "Rule47_5_1:substantive_notice_fact"
        | .unknown, .no => Verdict.mkMissing "Rule47_5_1:completeness_fact"
        | .unknown, .unknown =>
          (Verdict.mkMissing "Rule47_5_1:completeness_fact").and
            (Verdict.mkMissing "Rule47_5_1:substantive_notice_fact")
      else
        match c.rule47Complete with
        | .yes => Verdict.mkSat
        | .no =>
          match exception5_1 with
          | .yes => Verdict.mkSat
          | .unknown => Verdict.mkMissing "Rule47§5.1:exception_justification_fact"
          | .no => Verdict.mkViol "Rule47§5.1:incomplete_application_not_examined"
        | .unknown =>
          match exception5_1 with
          | .yes => Verdict.mkSat
          | _ => Verdict.mkMissing "Rule47§5.1:completeness_fact"

/-- Evaluate Rule 47 § 6(a)-(b) date-of-introduction interruption of the Art. 35 § 1
    time-limit. Distinct from the Rule 47 § 5.1 examination bar:
    - Under § 6(b), the Court may designate a different date (`rule47CourtDecidedDifferentIntroDate`)
      or consider interruption justified (`rule47Section6bDiscretion`).
    - Otherwise, from `2014-01-01` onward under `strictRule47Post2014`, § 6(a) requires
      a Rule 47-complete application form to interrupt the Art. 35 § 1 time-limit. -/
def evalRule47DateOfIntroduction (r : AdmissibilityReading) (c : AdmissibilityCase) : Verdict :=
  match c.channel with
  | .interStateArt33 => Verdict.mkSat
  | .individualArt34 =>
    match c.rule47CourtDecidedDifferentIntroDate with
    | some d =>
      if !d.isValid then
        Verdict.mkMissing "Rule47§6(b):invalid_court_decided_date"
      else
        Verdict.mkSat
    | none =>
      if !c.applicationDate.isValid then
        Verdict.mkMissing "Rule47§6(a):invalid_application_date"
      else if !isStrictRule47Active r c.applicationDate then
        match c.rule47Complete, c.rule47SubstantiveNoticeGiven with
        | .yes, _ => Verdict.mkSat
        | _, .yes => Verdict.mkSat
        | .no, .no => Verdict.mkViol "Rule47_6:no_substantive_notice_for_date_of_introduction"
        | .no, .unknown => Verdict.mkMissing "Rule47_6:substantive_notice_fact"
        | .unknown, .no => Verdict.mkMissing "Rule47_6:completeness_fact"
        | .unknown, .unknown =>
          (Verdict.mkMissing "Rule47_6:completeness_fact").and
            (Verdict.mkMissing "Rule47_6:substantive_notice_fact")
      else
        match c.rule47Complete with
        | .yes => Verdict.mkSat
        | .no =>
          match c.rule47Section6bDiscretion with
          | .yes => Verdict.mkSat
          | .no => Verdict.mkViol "Rule47§6(a):incomplete_application_does_not_interrupt_time_limit"
          | .unknown => Verdict.mkOpenTexture (.custom "Rule47§6(b):discretion_different_date_assessment")
        | .unknown =>
          match c.rule47Section6bDiscretion with
          | .yes => Verdict.mkSat
          | _ => Verdict.mkMissing "Rule47§6(a):completeness_fact"

/-- Combined Rule 47 compliance (both § 5.1 examination bar and § 6(a)-(b) interruption). -/
def evalRule47Compliance (r : AdmissibilityReading) (c : AdmissibilityCase) : Verdict :=
  (evalRule47ExaminationBar r c).and (evalRule47DateOfIntroduction r c)

/-- Evaluate *Varnava* / *Mocanu* due diligence for continuing situations.
    Always evaluated whenever `continuingSituation = .yes` and `dueDiligenceRequired = true`,
    REGARDLESS of whether `situationEndDate` or `finalDecisionTakenDate` is present. -/
def evalVarnavaDueDiligence (c : AdmissibilityCase) : Verdict :=
  if !c.dueDiligenceRequired then
    Verdict.mkSat
  else
    match c.continuingSituation with
    | .no => Verdict.mkSat
    | .yes =>
      Verdict.requireEvaluative c.dueDiligenceExercised
        "Art.35§1:continuing_situation_lack_of_due_diligence"
        (.custom "Art.35§1:varnava_due_diligence_assessment")
    | .unknown =>
      match c.dueDiligenceExercised with
      | .yes => Verdict.mkSat
      | _ => Verdict.mkMissing "Art.35§1:continuing_situation_for_due_diligence_fact"

/-- Evaluate Art. 35 § 1 time-limit compliance:
    - Validates ALL provided date fields (rejecting invalid calendar dates even when
      `finalDecisionTakenDate = some _`).
    - Rejects contradictory `situationEndDate` when `continuingSituation = .no`.
    - Separates `finalDecisionTakenDate` (regime selector per Protocol 15 Art. 8 § 3 &
      *Orhan v. Turkiye*) from `timeLimitStartDate` (service date OR one-off no-remedy
      event/knowledge date).
    - Always enforces *Varnava* due diligence whenever `continuingSituation = .yes`,
      even when `situationEndDate = some d` or `finalDecisionTakenDate = some f`.
    - Always conjoins Rule 47 § 6(a)-(b) interruption so Rule 47 violations are never
      dropped when `timeLimitStartDate = none`. -/
def evalTimeLimit (r : AdmissibilityReading) (c : AdmissibilityCase) : Verdict :=
  let vRule47Intro := evalRule47DateOfIntroduction r c
  let vDueDiligence := evalVarnavaDueDiligence c
  let vDeadlineCore :=
    if !allTimeLimitDatesValid c then
      Verdict.mkMissing "Art.35§1:invalid_calendar_date"
    else if c.continuingSituation == .no && c.situationEndDate.isSome then
      Verdict.mkMissing "Art.35§1:contradictory_situation_end_date"
    else if c.continuingSituation == .unknown && c.situationEndDate.isSome then
      Verdict.mkMissing "Art.35§1:continuing_situation_fact"
    else if match c.situationEndDate with
        | some endDate => !c.examinationDate.isValid || !(endDate.le c.examinationDate)
        | none => false then
      Verdict.mkMissing "Art.35§1:chronology_situation_end_after_examination"
    else
      let introDate := effectiveIntroDate c
      match c.finalDecisionTakenDate with
      | some takenDate =>
        let startDate := c.timeLimitStartDate.getD takenDate
        if startDate.lt takenDate then
          Verdict.mkMissing "Art.35§1:chronology_start_before_decision"
        else if introDate.lt startDate then
          Verdict.mkMissing "Art.35§1:chronologically_inverted_dates"
        else
          let deadline := computeTimeLimitDeadline r takenDate startDate
          if introDate.le deadline then
            Verdict.mkSat
          else
            Verdict.mkViol "Art.35§1:time_limit_expired"
      | none =>
        match c.continuingSituation with
        | .no =>
          match c.timeLimitStartDate with
          | some eventDate =>
            if introDate.lt eventDate then
              Verdict.mkMissing "Art.35§1:chronologically_inverted_dates"
            else
              let deadline := computeTimeLimitDeadline r eventDate eventDate
              if introDate.le deadline then
                Verdict.mkSat
              else
                Verdict.mkViol "Art.35§1:time_limit_expired"
          | none =>
            Verdict.mkMissing "Art.35§1:time_limit_start_or_final_decision_date"
        | .yes =>
          match c.situationEndDate with
          | some endDate =>
            let clockStart := c.timeLimitStartDate.getD endDate
            if clockStart.lt endDate then
              Verdict.mkMissing "Art.35§1:chronology_start_before_situation_end"
            else if introDate.lt clockStart then
              Verdict.mkMissing "Art.35§1:chronologically_inverted_dates"
            else
              let deadline := computeTimeLimitDeadline r endDate clockStart
              if introDate.le deadline then
                Verdict.mkSat
              else
                Verdict.mkViol "Art.35§1:time_limit_expired"
          | none => Verdict.mkSat
        | .unknown =>
          Verdict.mkMissing "Art.35§1:continuing_situation_fact"
  Verdict.allOf [vRule47Intro, vDueDiligence, vDeadlineCore]

/-- Evaluate Art. 35 § 2(a)-(b):
    - § 2(a): anonymity to the Court (distinct from Rule 47 § 4 confidentiality from the public).
    - § 2(b) (*Harkins v. UK* [GC]): bar triggers ONLY when (i) already examined by the Court
      or submitted to another international procedure, AND (ii) `matterSubstantiallySame = .yes`,
      AND (iii) `containsRelevantNewInfo = .no`.
    Expressly inapplicable to Art. 33 inter-State applications. -/
def evalArt35_2 (c : AdmissibilityCase) : Verdict :=
  match c.channel with
  | .interStateArt33 => Verdict.mkSat
  | .individualArt34 =>
    let vAnon :=
      match c.isAnonymousToCourt with
      | .no => Verdict.mkSat
      | .yes => Verdict.mkViol "Art.35§2(a):anonymous_application"
      | .unknown => Verdict.mkMissing "Art.35§2(a):applicant_identity_fact"
    let priorOrOther := c.alreadyExaminedByCourt.or c.submittedToOtherIntlProcedure
    let vSameMatter :=
      if priorOrOther == .no || c.matterSubstantiallySame == .no ||
          c.containsRelevantNewInfo == .yes then
        Verdict.mkSat
      else if priorOrOther == .yes && c.matterSubstantiallySame == .yes &&
          c.containsRelevantNewInfo == .no then
        Verdict.mkViol "Art.35§2(b):substantially_same_matter_no_new_info"
      else
        let vPrior :=
          if priorOrOther == .unknown then
            Verdict.mkMissing "Art.35§2(b):prior_examination_or_intl_procedure_fact"
          else Verdict.mkSat
        let vSubst :=
          if c.matterSubstantiallySame == .unknown then
            Verdict.mkOpenTexture (.custom "Art.35§2(b):substantial_sameness_harkins_assessment")
          else Verdict.mkSat
        let vNewInfo :=
          if c.containsRelevantNewInfo == .unknown then
            Verdict.mkMissing "Art.35§2(b):relevant_new_information_fact"
          else Verdict.mkSat
        Verdict.allOf [vPrior, vSubst, vNewInfo]
    vAnon.and vSameMatter

/-- Evaluate Art. 35 § 3(a) abuse of the right of individual application
    (*Kruskovic v. Croatia* / *Gross v. Switzerland* [GC]):
    Factual deceptive/concealing conduct and the evaluative legal abuse threshold are
    conjunctively linked. An abuse rejection (`.viol`) requires BOTH established deceptive
    conduct AND the evaluative abuse threshold being met.
    - If `abuseEvaluativeThresholdMet = .no`, returns `.sat` even if factual irregularity occurred.
    - If `abuseDeceptiveConductFact = .no`, returns `.sat`.
    - If conduct is `.yes` and threshold is `.unknown`, yields evaluative `openTexture`.
    - If conduct is `.unknown` and threshold is `.yes`, yields factual `missingFact`.
    - If both are `.unknown`, combines both uncertainties via `Verdict.and`. -/
def evalArt35_3aAbuse (deceptiveConductFact evaluativeThresholdMet : TriBool) : Verdict :=
  match deceptiveConductFact, evaluativeThresholdMet with
  | .yes, .yes => Verdict.mkViol "Art.35§3(a):abuse_of_right_of_application"
  | .no, _ => Verdict.mkSat
  | _, .no => Verdict.mkSat
  | .yes, .unknown => Verdict.mkOpenTexture (.custom "art35_3a_abuse_of_right_threshold")
  | .unknown, .yes => Verdict.mkMissing "Art35_3a:abuse_deceptive_conduct_fact"
  | .unknown, .unknown =>
    (Verdict.mkMissing "Art35_3a:abuse_deceptive_conduct_fact").and
      (Verdict.mkOpenTexture (.custom "art35_3a_abuse_of_right_threshold"))

/-- Evaluate Art. 35 § 3(a), explicitly distinguishing factual missingness (`missingFact`)
    from evaluative open texture (`openTexture`) for incompatibility and abuse of right
    (linked per *Kruskovic v. Croatia*), as well as manifestly ill-founded (`openTexture`).
    Expressly inapplicable to Art. 33 inter-State applications. -/
def evalArt35_3a (c : AdmissibilityCase) : Verdict :=
  match c.channel with
  | .interStateArt33 => Verdict.mkSat
  | .individualArt34 =>
    let vCompatJuris :=
      match c.incompatibleJurisdictional with
      | .no => Verdict.mkSat
      | .yes => Verdict.mkViol "Art.35§3(a):incompatible_jurisdictionally"
      | .unknown => Verdict.mkMissing "Art.35§3(a):incompatibility_jurisdiction_fact"
    let vCompatMateriae :=
      match c.incompatibleRationeMateriae with
      | .no => Verdict.mkSat
      | .yes => Verdict.mkViol "Art.35§3(a):incompatible_ratione_materiae"
      | .unknown => Verdict.mkOpenTexture (.custom "Art.35§3(a):incompatibility_ratione_materiae_assessment")
    let vManifest :=
      match c.manifestlyIllFounded with
      | .no => Verdict.mkSat
      | .yes => Verdict.mkViol "Art.35§3(a):manifestly_ill_founded"
      | .unknown => Verdict.mkOpenTexture (.custom "Art.35§3(a):manifestly_ill_founded_assessment")
    let vAbuse := evalArt35_3aAbuse c.abuseDeceptiveConductFact c.abuseEvaluativeThresholdMet
    Verdict.allOf [vCompatJuris, vCompatMateriae, vManifest, vAbuse]

/-- Evaluate Art. 35 § 3(b): no significant disadvantage (*Korolev v. Russia* (dec.)) with:
    - Chronology guard: rejects `examinationDate < applicationDate` as
      `missingFact "Art35:chronology_examination_before_application"`, and rejects
      `declaredAdmissibleBeforeProtocol14 = true` for any application with
      `effectiveIntroDate >= 2010-06-01` as
      `missingFact "Art35:inconsistent_pre_protocol14_admissibility_for_post_2010_application"`.
    - Protocol No. 14 (`2010-06-01`) & Art. 20 § 2 transitional protection: inapplicable
      before `2010-06-01` or where declared admissible before Protocol No. 14 (for pre-2010
      applications).
    - Both Safeguard 1 (`respectForHumanRightsRequiresMerits = .yes`, always active) AND
      Safeguard 2 (`dulyConsideredByDomesticTribunal = .no`, pre-`2021-08-01` only) are
      checked BEFORE returning `.undet`, so pre-`2021-08-01` Safeguard 2 short-circuits
      to `.sat` even when Safeguard 1 is `.unknown`.
    Expressly inapplicable to Art. 33 inter-State applications. -/
def evalArt35_3b (c : AdmissibilityCase) : Verdict :=
  match c.channel with
  | .interStateArt33 => Verdict.mkSat
  | .individualArt34 =>
    if !(c.applicationDate.isValid && c.examinationDate.isValid) then
      Verdict.mkMissing "Art.35§3(b):invalid_calendar_date"
    else if c.examinationDate.lt c.applicationDate then
      Verdict.mkMissing "Art35:chronology_examination_before_application"
    else if !isProtocol14AdmissibilityConsistent c then
      Verdict.mkMissing "Art35:inconsistent_pre_protocol14_admissibility_for_post_2010_application"
    else if !isArt35_3bApplicable c then
      Verdict.mkSat
    else
      let sg2Active := isSafeguard2Active c.examinationDate
      if c.sufferedSignificantDisadvantage == .yes ||
          c.respectForHumanRightsRequiresMerits == .yes ||
          (sg2Active && c.dulyConsideredByDomesticTribunal == .no) then
        Verdict.mkSat
      else
        match c.sufferedSignificantDisadvantage, c.respectForHumanRightsRequiresMerits with
        | .no, .no =>
          if sg2Active then
            match c.dulyConsideredByDomesticTribunal with
            | .yes => Verdict.mkViol "Art.35§3(b):no_significant_disadvantage"
            | .unknown => Verdict.mkMissing "Art.35§3(b):domestic_tribunal_consideration_fact"
            | .no => Verdict.mkSat
          else
            Verdict.mkViol "Art.35§3(b):no_significant_disadvantage"
        | _, _ =>
          let vOpen := Verdict.mkOpenTexture .significantDisadvantageMerits
          if sg2Active && c.dulyConsideredByDomesticTribunal == .unknown then
            vOpen.and (Verdict.mkMissing "Art.35§3(b):domestic_tribunal_consideration_fact")
          else
            vOpen

/-- Full ECHR admissibility evaluator combining chronology, Arts. 34, 35 § 1 (exhaustion +
    Rule 47 § 5.1 independent examination bar + time-limit & Rule 47 § 6(a)-(b)),
    35 § 2(a)-(b), and 35 § 3(a)-(b) under an interpretive reading `r`. -/
def evalAdmissibility (r : AdmissibilityReading) (c : AdmissibilityCase) : Verdict :=
  Verdict.allOf [
    evalChronology c,
    evalArt34Standing r c,
    evalExhaustion r c,
    evalRule47ExaminationBar r c,
    evalTimeLimit r c,
    evalArt35_2 c,
    evalArt35_3a c,
    evalArt35_3b c
  ]

/-! ### 5. Dung Grounded-Extension Argumentation Bridge for Art. 35 § 3(b) -/

/-- Case-derived Dung argumentation framework for Art. 35 § 3(b):
    - `"admissible"` is attacked by `"no_sig_disadv"` whenever Art. 35 § 3(b) applies and
      `sufferedSignificantDisadvantage = .no`.
    - `"safeguard1_respect_hr"` attacks `"no_sig_disadv"` when
      `respectForHumanRightsRequiresMerits = .yes`.
    - `"safeguard2_domestic_tribunal"` attacks `"no_sig_disadv"` when Protocol No. 15 Art. 5
      has not yet entered into force (`isSafeguard2Active`) and
      `dulyConsideredByDomesticTribunal = .no`. -/
def art35_3bArgumentationGraph (c : AdmissibilityCase) : List String × List AttackEdge :=
  let noSigActive :=
    c.channel == .individualArt34 && isArt35_3bApplicable c &&
      c.sufferedSignificantDisadvantage == .no
  let sg1Active := noSigActive && c.respectForHumanRightsRequiresMerits == .yes
  let sg2Active :=
    noSigActive && isSafeguard2Active c.examinationDate &&
      c.dulyConsideredByDomesticTribunal == .no
  let nodes :=
    ["admissible"] ++
    (if noSigActive then ["no_sig_disadv"] else []) ++
    (if sg1Active then ["safeguard1_respect_hr"] else []) ++
    (if sg2Active then ["safeguard2_domestic_tribunal"] else [])
  let edges :=
    (if noSigActive then [⟨"no_sig_disadv", "admissible"⟩] else []) ++
    (if sg1Active then [⟨"safeguard1_respect_hr", "no_sig_disadv"⟩] else []) ++
    (if sg2Active then [⟨"safeguard2_domestic_tribunal", "no_sig_disadv"⟩] else [])
  (nodes, edges)

/-- Grounded-extension label of `"admissible"` in the case-derived Art. 35 § 3(b)
    Dung argumentation framework. -/
def evalArt35_3bGrounded (c : AdmissibilityCase) : GroundedLabel :=
  let (nodes, edges) := art35_3bArgumentationGraph c
  computeGrounded nodes edges "admissible"

/-! ### 6. Helper Lemmas for Conjunctive Verdict Dominance -/

private theorem allOf_not_conf :
    ∀ (vs : List Verdict), (∀ v ∈ vs, v.status ≠ .conf) → (Verdict.allOf vs).status ≠ .conf
  | [], _ => by simp [Verdict.allOf, Verdict.mkSat]
  | [v], hnc => by
    simpa [Verdict.allOf] using hnc v (by simp)
  | v1 :: v2 :: rest, hnc => by
    simp only [Verdict.allOf, verdict_and_status]
    have h1 : v1.status ≠ .conf := hnc v1 (by simp)
    have h2 : (Verdict.allOf (v2 :: rest)).status ≠ .conf :=
      allOf_not_conf (v2 :: rest) (fun u hu => hnc u (by simp [hu]))
    cases hs1 : v1.status <;> cases hs2 : (Verdict.allOf (v2 :: rest)).status <;>
      simp_all [StatusTag.and]

private theorem allOf_viol_of_mem_viol :
    ∀ (vs : List Verdict), (∃ v ∈ vs, v.status = .viol) →
      (∀ v ∈ vs, v.status ≠ .conf) → (Verdict.allOf vs).status = .viol
  | [], ⟨_, hm, _⟩, _ => nomatch hm
  | [v], ⟨w, hm, hv⟩, _ => by
    have heq : w = v := by simpa using hm
    subst heq
    simpa [Verdict.allOf] using hv
  | v1 :: v2 :: rest, ⟨w, hm, hv⟩, hnc => by
    simp only [Verdict.allOf, verdict_and_status]
    have h1nc : v1.status ≠ .conf := hnc v1 (by simp)
    have hrestnc : ∀ u ∈ v2 :: rest, u.status ≠ .conf := fun u hu => hnc u (by simp [hu])
    have hrest_not_conf : (Verdict.allOf (v2 :: rest)).status ≠ .conf :=
      allOf_not_conf (v2 :: rest) hrestnc
    rcases List.mem_cons.mp hm with rfl | htail
    · cases hs2 : (Verdict.allOf (v2 :: rest)).status <;> simp_all [StatusTag.and]
    · have htail_viol : (Verdict.allOf (v2 :: rest)).status = .viol :=
        allOf_viol_of_mem_viol (v2 :: rest) ⟨w, htail, hv⟩ hrestnc
      cases hs1 : v1.status <;> simp_all [StatusTag.and]

private theorem allOf_not_sat_of_mem_not_sat :
    ∀ (vs : List Verdict), (∃ v ∈ vs, v.status ≠ .sat) → (Verdict.allOf vs).status ≠ .sat
  | [], ⟨_, hm, _⟩ => nomatch hm
  | [v], ⟨w, hm, hns⟩ => by
    have heq : w = v := by simpa using hm
    subst heq
    simpa [Verdict.allOf] using hns
  | v1 :: v2 :: rest, ⟨w, hm, hns⟩ => by
    simp only [Verdict.allOf, verdict_and_status]
    rcases List.mem_cons.mp hm with rfl | htail
    · cases hs1 : w.status <;> cases hs2 : (Verdict.allOf (v2 :: rest)).status <;>
        simp_all [StatusTag.and]
    · have htail_ns : (Verdict.allOf (v2 :: rest)).status ≠ .sat :=
        allOf_not_sat_of_mem_not_sat (v2 :: rest) ⟨w, htail, hns⟩
      cases hs1 : v1.status <;> cases hs2 : (Verdict.allOf (v2 :: rest)).status <;>
        simp_all [StatusTag.and]

private theorem verdict_and_not_conf {v1 v2 : Verdict}
    (h1 : v1.status ≠ .conf) (h2 : v2.status ≠ .conf) : (v1.and v2).status ≠ .conf := by
  rw [verdict_and_status]
  cases hs1 : v1.status <;> cases hs2 : v2.status <;> simp_all [StatusTag.and]

private theorem verdict_requireFact_not_conf (tb : TriBool) (vc ml : String) :
    (Verdict.requireFact tb vc ml).status ≠ .conf := by
  cases tb <;> simp [Verdict.requireFact, Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]

private theorem verdict_requireEvaluative_not_conf (tb : TriBool) (vc : String) (r : OpenTextureReason) :
    (Verdict.requireEvaluative tb vc r).status ≠ .conf := by
  cases tb <;> simp [Verdict.requireEvaluative, Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]

private theorem evalChronology_not_conf (c : AdmissibilityCase) :
    (evalChronology c).status ≠ .conf := by
  unfold evalChronology
  split
  · simp [Verdict.mkMissing, Verdict.mkUndet]
  · split
    · simp [Verdict.mkMissing, Verdict.mkUndet]
    · apply verdict_and_not_conf
      · cases c.channel
        · repeat (first
            | split
            | simp [Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet])
        · simp [Verdict.mkSat]
      · repeat (first
          | split
          | simp [Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet])

private theorem evalScordinoVictimRetention_not_conf (a b : TriBool) :
    (evalScordinoVictimRetention a b).status ≠ .conf := by
  cases a <;> cases b <;>
    simp [evalScordinoVictimRetention, Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture,
      Verdict.mkMissing, Verdict.mkUndet, Verdict.and, StatusTag.and]

private theorem evalArt34Standing_not_conf (r : AdmissibilityReading) (c : AdmissibilityCase) :
    (evalArt34Standing r c).status ≠ .conf := by
  unfold evalArt34Standing
  cases c.channel
  · apply allOf_not_conf
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · cases c.applicantKind <;>
        simp [Verdict.mkSat, Verdict.mkViol, verdict_requireEvaluative_not_conf]
    · cases c.victimCategory <;> try (cases r.potentialVictim) <;>
        simp [Verdict.mkSat, Verdict.mkViol, verdict_requireEvaluative_not_conf]
    · exact verdict_requireFact_not_conf c.victimStatusSubstantiated _ _
    · exact evalScordinoVictimRetention_not_conf c.domesticAcknowledgmentOfBreach c.domesticAdequateRedress
  · exact verdict_requireFact_not_conf c.isHighContractingParty _ _

private theorem evalExhaustion_not_conf (r : AdmissibilityReading) (c : AdmissibilityCase) :
    (evalExhaustion r c).status ≠ .conf := by
  unfold evalExhaustion
  cases c.effectiveRemedyExists <;>
  cases (c.structurallyIneffective.or
    ((hasAdministrativePracticeDispensation c).or c.specialCircumstancesDispensation)) <;>
  cases exhaustionAttemptSatisfied r c <;>
  cases c.exhaustedInSubstance <;>
  cases c.compliedWithFormalRules <;>
  cases r.exhaustion <;>
  cases c.excessiveFormalismByDomesticCourt <;>
  simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkOpenTexture, Verdict.mkUndet]

private theorem evalRule47ExaminationBar_not_conf (r : AdmissibilityReading) (c : AdmissibilityCase) :
    (evalRule47ExaminationBar r c).status ≠ .conf := by
  unfold evalRule47ExaminationBar
  dsimp only
  repeat (first
    | split
    | simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet,
        Verdict.and, StatusTag.and])

private theorem evalRule47DateOfIntroduction_not_conf (r : AdmissibilityReading) (c : AdmissibilityCase) :
    (evalRule47DateOfIntroduction r c).status ≠ .conf := by
  unfold evalRule47DateOfIntroduction
  repeat (first
    | split
    | simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkOpenTexture,
        Verdict.mkUndet, Verdict.and, StatusTag.and])

private theorem evalVarnavaDueDiligence_not_conf (c : AdmissibilityCase) :
    (evalVarnavaDueDiligence c).status ≠ .conf := by
  unfold evalVarnavaDueDiligence
  repeat (first
    | split
    | simp [Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet, verdict_requireEvaluative_not_conf])

private theorem evalTimeLimit_not_conf (r : AdmissibilityReading) (c : AdmissibilityCase) :
    (evalTimeLimit r c).status ≠ .conf := by
  unfold evalTimeLimit
  apply allOf_not_conf
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact evalRule47DateOfIntroduction_not_conf r c
  · exact evalVarnavaDueDiligence_not_conf c
  · repeat (first
      | split
      | simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet])

private theorem evalArt35_2_not_conf (c : AdmissibilityCase) :
    (evalArt35_2 c).status ≠ .conf := by
  unfold evalArt35_2
  cases c.channel
  · apply verdict_and_not_conf
    · cases c.isAnonymousToCourt <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]
    · cases (c.alreadyExaminedByCourt.or c.submittedToOtherIntlProcedure) <;>
      cases c.matterSubstantiallySame <;>
      cases c.containsRelevantNewInfo <;>
      simp [Verdict.allOf, Verdict.and, StatusTag.and, Verdict.mkSat, Verdict.mkViol,
        Verdict.mkMissing, Verdict.mkOpenTexture, Verdict.mkUndet]
  · simp [Verdict.mkSat]

private theorem evalArt35_3aAbuse_not_conf (a b : TriBool) :
    (evalArt35_3aAbuse a b).status ≠ .conf := by
  cases a <;> cases b <;>
    simp [evalArt35_3aAbuse, Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture,
      Verdict.mkMissing, Verdict.mkUndet, Verdict.and, StatusTag.and]

private theorem evalArt35_3a_not_conf (c : AdmissibilityCase) :
    (evalArt35_3a c).status ≠ .conf := by
  unfold evalArt35_3a
  cases c.channel
  · apply allOf_not_conf
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · cases c.incompatibleJurisdictional <;>
        simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]
    · cases c.incompatibleRationeMateriae <;>
        simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]
    · cases c.manifestlyIllFounded <;>
        simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]
    · exact evalArt35_3aAbuse_not_conf c.abuseDeceptiveConductFact c.abuseEvaluativeThresholdMet
  · simp [Verdict.mkSat]

private theorem evalArt35_3b_not_conf (c : AdmissibilityCase) :
    (evalArt35_3b c).status ≠ .conf := by
  unfold evalArt35_3b
  cases c.channel
  · cases (c.applicationDate.isValid && c.examinationDate.isValid)
    · simp [Verdict.mkMissing, Verdict.mkUndet]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases c.examinationDate.lt c.applicationDate
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases isProtocol14AdmissibilityConsistent c
        · simp [Verdict.mkMissing, Verdict.mkUndet]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases isArt35_3bApplicable c
          · simp [Verdict.mkSat]
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases isSafeguard2Active c.examinationDate <;>
            cases c.sufferedSignificantDisadvantage <;>
            cases c.respectForHumanRightsRequiresMerits <;>
            cases c.dulyConsideredByDomesticTribunal <;>
            simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkOpenTexture,
              Verdict.mkUndet, Verdict.and, StatusTag.and]
      · simp [Verdict.mkMissing, Verdict.mkUndet]
  · simp [Verdict.mkSat]

private theorem allComponents_not_conf (r : AdmissibilityReading) (c : AdmissibilityCase) :
    ∀ v ∈ [
      evalChronology c,
      evalArt34Standing r c,
      evalExhaustion r c,
      evalRule47ExaminationBar r c,
      evalTimeLimit r c,
      evalArt35_2 c,
      evalArt35_3a c,
      evalArt35_3b c
    ], v.status ≠ .conf := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact evalChronology_not_conf c
  · exact evalArt34Standing_not_conf r c
  · exact evalExhaustion_not_conf r c
  · exact evalRule47ExaminationBar_not_conf r c
  · exact evalTimeLimit_not_conf r c
  · exact evalArt35_2_not_conf c
  · exact evalArt35_3a_not_conf c
  · exact evalArt35_3b_not_conf c

/-! ### 7. Verified Structural & Landmark Case-Law Theorems -/

/-! #### Group 1: Interpretive Space Completeness -/

theorem admissibility_reading_count_is_16 : allReadings.length = 16 := by
  decide

theorem admissibility_readings_all_distinct : allReadings.eraseDups.length = 16 := by
  decide

theorem canonical_reading_in_allReadings : allReadings.contains canonicalReading = true := by
  decide

/-! #### Group 2: Art. 35 § 1 Time-Limit, Protocol 15 Art. 8 § 3, *Orhan*, One-Off No-Remedy & Chronology -/

theorem regimeMonths_pre_p15_is_six (d : SimpleDate)
    (h : d.lt protocol15FourMonthCutoff = true) :
    regimeMonthsForDecision d = 6 := by
  simp [regimeMonthsForDecision, h]

theorem regimeMonths_post_p15_is_four (d : SimpleDate)
    (h : d.lt protocol15FourMonthCutoff = false) :
    regimeMonthsForDecision d = 4 := by
  simp [regimeMonthsForDecision, h]

/-- Universal theorem connecting `regimeMonthsForDecision` directly to `computeTimeLimitDeadline`
    in the post-Protocol 15 4-month regime. -/
theorem computeTimeLimitDeadline_uses_regimeMonths_post_p15
    (r : AdmissibilityReading) (regimeDate startDate : SimpleDate)
    (h : regimeDate.lt protocol15FourMonthCutoff = false) :
    regimeMonthsForDecision regimeDate = 4 ∧
    computeTimeLimitDeadline r regimeDate startDate =
      startDate.addMonths (regimeMonthsForDecision regimeDate) := by
  have hm : regimeMonthsForDecision regimeDate = 4 := regimeMonths_post_p15_is_four regimeDate h
  refine ⟨hm, ?_⟩
  simp [computeTimeLimitDeadline, hm]

/-- Universal theorem connecting `regimeMonthsForDecision` directly to `computeTimeLimitDeadline`
    in the pre-Protocol 15 6-month regime (including COVID-19 extension hook). -/
theorem computeTimeLimitDeadline_uses_regimeMonths_pre_p15
    (r : AdmissibilityReading) (regimeDate startDate : SimpleDate)
    (h : regimeDate.lt protocol15FourMonthCutoff = true) :
    regimeMonthsForDecision regimeDate = 6 ∧
    computeTimeLimitDeadline r regimeDate startDate =
      applyCovidExtension r.covidExtension startDate
        (startDate.addMonths (regimeMonthsForDecision regimeDate)) := by
  have hm : regimeMonthsForDecision regimeDate = 6 := regimeMonths_pre_p15_is_six regimeDate h
  refine ⟨hm, ?_⟩
  simp [computeTimeLimitDeadline, hm]

theorem pre_p15_last_day_gets_six_months (r : AdmissibilityReading) :
    computeTimeLimitDeadline r ⟨2022, 1, 31⟩ ⟨2022, 1, 31⟩ = ⟨2022, 7, 31⟩ := by
  cases r with
  | mk _ cov _ _ => cases cov <;> rfl

theorem p15_cutoff_day_exact_four_months (r : AdmissibilityReading) :
    computeTimeLimitDeadline r ⟨2022, 2, 1⟩ ⟨2022, 2, 1⟩ = ⟨2022, 6, 1⟩ := by
  cases r with
  | mk _ cov _ _ => cases cov <;> rfl

/-- Landmark *Orhan v. Turkiye* (Protocol No. 15 Art. 8 § 3 separation of decision-taken date
    vs. service/notification clock-start date):
    Final domestic decision taken on `2022-01-31` (< `2022-02-01` -> 6-month regime!),
    served on `2022-02-10` (clock starts `2022-02-10` -> deadline `2022-08-10`!),
    application lodged on `2022-08-05` -> timely (`.sat`) across all 16 readings. -/
theorem orhan_v_turkiye_decision_taken_before_cutoff_served_after_gets_six_months
    (r : AdmissibilityReading) :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2022, 1, 31⟩
      timeLimitStartDate := some ⟨2022, 2, 10⟩
      applicationDate := ⟨2022, 8, 5⟩
      examinationDate := ⟨2023, 1, 15⟩
    }
    regimeMonthsForDecision ⟨2022, 1, 31⟩ = 6 ∧
    computeTimeLimitDeadline r ⟨2022, 1, 31⟩ ⟨2022, 2, 10⟩ = ⟨2022, 8, 10⟩ ∧
    (evalTimeLimit r c).status = .sat ∧
    (evalAdmissibility r c).status = .sat := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;> decide

/-- One-off act with no effective domestic remedy (`finalDecisionTakenDate = none`,
    `continuingSituation = .no`, `timeLimitStartDate = some eventOrKnowledgeDate`):
    deadline runs directly from `timeLimitStartDate` without demanding a non-existent
    final domestic decision. -/
theorem one_off_act_no_remedy_runs_from_timeLimitStartDate (r : AdmissibilityReading) :
    let cTimely : AdmissibilityCase := {
      effectiveRemedyExists := .no
      finalDecisionTakenDate := none
      continuingSituation := .no
      timeLimitStartDate := some ⟨2023, 1, 15⟩
      applicationDate := ⟨2023, 5, 10⟩
      examinationDate := ⟨2023, 9, 1⟩
    }
    let cLate : AdmissibilityCase := { cTimely with applicationDate := ⟨2023, 5, 16⟩ }
    (evalTimeLimit r cTimely).status = .sat ∧
    (evalAdmissibility r cTimely).status = .sat ∧
    (evalTimeLimit r cLate).status = .viol ∧
    (evalAdmissibility r cLate).status = .viol := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;> decide

theorem post_p15_five_months_always_inadmissible (r : AdmissibilityReading) :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2022, 2, 1⟩
      timeLimitStartDate := some ⟨2022, 2, 1⟩
      applicationDate := ⟨2022, 7, 1⟩
      examinationDate := ⟨2022, 11, 1⟩
    }
    (evalTimeLimit r c).status = .viol ∧ (evalAdmissibility r c).status = .viol := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;> decide

theorem post_p15_one_day_late_inadmissible (r : AdmissibilityReading) :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2022, 2, 1⟩
      timeLimitStartDate := some ⟨2022, 2, 1⟩
      applicationDate := ⟨2022, 6, 2⟩
      examinationDate := ⟨2022, 11, 1⟩
    }
    (evalTimeLimit r c).status = .viol := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;> decide

/-- Landmark *Sabri Gunes v. Turkey* [GC] (no. 27396/06, 29 June 2012):
    Final judgment served on 28 November 2005; 6-month time-limit expired on Sunday
    28 May 2006 with no weekend rollover; application lodged on Monday 29 May 2006
    is out of time across all 16 readings. -/
theorem sabri_gunes_gc_no_weekend_rollover (r : AdmissibilityReading) :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2005, 11, 28⟩
      timeLimitStartDate := some ⟨2005, 11, 28⟩
      applicationDate := ⟨2006, 5, 29⟩
      examinationDate := ⟨2012, 6, 29⟩
    }
    computeTimeLimitDeadline r ⟨2005, 11, 28⟩ ⟨2005, 11, 28⟩ = ⟨2006, 5, 28⟩ ∧
    (evalTimeLimit r c).status = .viol ∧
    (evalAdmissibility r c).status = .viol := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;> decide

/-- Any invalid calendar date in `allTimeLimitDatesValid` prevents admissibility across
    all 16 readings and records a `missingFact` uncertainty. -/
theorem invalid_date_never_admissible (r : AdmissibilityReading) (c : AdmissibilityCase)
    (hinv : allTimeLimitDatesValid c = false) :
    (evalTimeLimit r c).status ≠ .sat ∧ (evalAdmissibility r c).status ≠ .sat := by
  have htl : (evalTimeLimit r c).status ≠ .sat := by
    unfold evalTimeLimit
    apply allOf_not_sat_of_mem_not_sat
    refine ⟨Verdict.mkMissing "Art.35§1:invalid_calendar_date", ?_, by simp [Verdict.mkMissing, Verdict.mkUndet]⟩
    simp [hinv]
  refine ⟨htl, ?_⟩
  unfold evalAdmissibility
  apply allOf_not_sat_of_mem_not_sat
  exact ⟨evalTimeLimit r c, by simp, htl⟩

/-- Invalid `situationEndDate` (e.g., `2023-02-31`) is NEVER silently ignored even when
    `finalDecisionTakenDate = some _`. -/
theorem invalid_situationEndDate_not_ignored_when_finalDecision_present
    (r : AdmissibilityReading) :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2023, 2, 1⟩
      timeLimitStartDate := some ⟨2023, 2, 1⟩
      applicationDate := ⟨2023, 5, 1⟩
      examinationDate := ⟨2023, 9, 1⟩
      continuingSituation := .yes
      situationEndDate := some ⟨2023, 2, 31⟩
    }
    (evalTimeLimit r c).status = .undet ∧
    (evalTimeLimit r c).hasMissingFact = true ∧
    (evalAdmissibility r c).status = .undet := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;> decide

/-- Supplying `situationEndDate = some _` while `continuingSituation = .no` is rejected
    as contradictory even when `finalDecisionTakenDate = some _`. -/
theorem contradictory_situationEndDate_when_not_continuing_rejected
    (r : AdmissibilityReading) :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2023, 2, 1⟩
      timeLimitStartDate := some ⟨2023, 2, 1⟩
      applicationDate := ⟨2023, 5, 1⟩
      examinationDate := ⟨2023, 9, 1⟩
      continuingSituation := .no
      situationEndDate := some ⟨2023, 1, 15⟩
    }
    (evalTimeLimit r c).status = .undet ∧
    (evalTimeLimit r c).hasMissingFact = true ∧
    (evalAdmissibility r c).status = .undet := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;> decide

theorem inverted_dates_never_admissible (r : AdmissibilityReading) :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2023, 6, 1⟩
      timeLimitStartDate := some ⟨2023, 6, 1⟩
      applicationDate := ⟨2023, 5, 1⟩
      examinationDate := ⟨2023, 9, 1⟩
    }
    (evalTimeLimit r c).status = .undet ∧
    (evalTimeLimit r c).hasMissingFact = true ∧
    (evalAdmissibility r c).status ≠ .sat := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;> decide

/-- Chronology guard: `examinationDate < applicationDate` returns
    `Verdict.mkMissing "Art35:chronology_examination_before_application"` instead of
    applying pre-2021 Safeguard 2 to a 2023 application. -/
theorem examination_before_application_rejected_chronology :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2023, 2, 1⟩
      timeLimitStartDate := some ⟨2023, 2, 1⟩
      applicationDate := ⟨2023, 5, 1⟩
      examinationDate := ⟨2021, 7, 31⟩
      sufferedSignificantDisadvantage := .no
      respectForHumanRightsRequiresMerits := .no
      dulyConsideredByDomesticTribunal := .no
    }
    evalArt35_3b c = Verdict.mkMissing "Art35:chronology_examination_before_application" ∧
    evalChronology c = Verdict.mkMissing "Art35:chronology_examination_before_application" ∧
    (evalAdmissibility canonicalReading c).status = .undet := by
  refine ⟨rfl, rfl, by decide⟩

/-- Chronology guard: a future `situationEndDate` after `examinationDate` (e.g.,
    `2024-01-01` examined on `2023-09-01`) is rejected in BOTH `evalChronology` and
    `evalTimeLimit` BEFORE branching on `finalDecisionTakenDate`, even when a timely
    `finalDecisionTakenDate = some 2023-02-01` is present. -/
theorem situationEndDate_after_examinationDate_rejected_even_with_finalDecision
    (r : AdmissibilityReading) :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2023, 2, 1⟩
      timeLimitStartDate := some ⟨2023, 2, 1⟩
      applicationDate := ⟨2023, 5, 1⟩
      examinationDate := ⟨2023, 9, 1⟩
      continuingSituation := .yes
      situationEndDate := some ⟨2024, 1, 1⟩
    }
    (evalChronology c).status = .undet ∧
    (evalChronology c).hasMissingFact = true ∧
    (evalTimeLimit r c).status = .undet ∧
    (evalTimeLimit r c).hasMissingFact = true ∧
    (evalAdmissibility r c).status = .undet := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;> decide

/-! #### Group 3: 2020 COVID-19 Extensions & Continuing Situations (*Kryuk*, *Hajili*, *Saakashvili*, *Varnava*) -/

/-- Landmark *Kryuk v. Ukraine* (§ 20):
    Time-limit started `2020-04-23` (inside `2020-03-16..2020-06-15`), normal 6-month expiry
    `2020-10-23`, extended by +3 months under canonical Presidential decisions to `2021-01-23`;
    application lodged `2020-10-31` is timely (`.sat`) under `canonicalReading` (and fails
    under the strict-expiry-only doctrinal counterfactual). -/
theorem kryuk_v_ukraine_start_in_covid_window_gets_three_months :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2020, 4, 23⟩
      timeLimitStartDate := some ⟨2020, 4, 23⟩
      applicationDate := ⟨2020, 10, 31⟩
      examinationDate := ⟨2022, 6, 1⟩
    }
    let rCf : AdmissibilityReading :=
      { canonicalReading with covidExtension := .counterfactualWindowedTwoMonth }
    (SimpleDate.mk 2020 4 23).addMonths 6 = ⟨2020, 10, 23⟩ ∧
    computeTimeLimitDeadline canonicalReading ⟨2020, 4, 23⟩ ⟨2020, 4, 23⟩ = ⟨2021, 1, 23⟩ ∧
    (evalTimeLimit canonicalReading c).status = .sat ∧
    (evalAdmissibility canonicalReading c).status = .sat ∧
    computeTimeLimitDeadline rCf ⟨2020, 4, 23⟩ ⟨2020, 4, 23⟩ = ⟨2020, 10, 23⟩ ∧
    (evalTimeLimit rCf c).status = .viol := by
  decide

/-- Landmark *Hajili v. Azerbaijan* (§§ 7–9):
    Time-limit started `2019-12-30`, normal 6-month expiry `2020-06-30`; NEITHER date falls
    within `2020-03-16..2020-06-15`, so NO COVID-19 extension applies; application lodged
    `2020-07-17` is out of time (`.viol`) across all 16 readings. -/
theorem hajili_v_azerbaijan_outside_covid_window_inadmissible (r : AdmissibilityReading) :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2019, 12, 30⟩
      timeLimitStartDate := some ⟨2019, 12, 30⟩
      applicationDate := ⟨2020, 7, 17⟩
      examinationDate := ⟨2022, 6, 30⟩
    }
    (SimpleDate.mk 2019 12 30).addMonths 6 = ⟨2020, 6, 30⟩ ∧
    computeTimeLimitDeadline r ⟨2019, 12, 30⟩ ⟨2019, 12, 30⟩ = ⟨2020, 6, 30⟩ ∧
    (evalTimeLimit r c).status = .viol ∧
    (evalAdmissibility r c).status = .viol := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;> decide

/-- Landmark *Saakashvili v. Georgia* (dec., §§ 46–59) Window 2 (`2020-04-16..2020-06-15`):
    Final decision `2019-11-01` -> normal 6-month expiry `2020-05-01` -> canonical *Saakashvili*
    reading grants the full 3-month extension (`2020-08-01`), whereas the explicitly
    documented doctrinal counterfactual grants +2 months (`2020-07-01`). -/
theorem saakashvili_v_georgia_window2_gets_three_months_vs_counterfactual :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2019, 11, 1⟩
      timeLimitStartDate := some ⟨2019, 11, 1⟩
      applicationDate := ⟨2020, 7, 15⟩
      examinationDate := ⟨2022, 5, 1⟩
    }
    let rCf : AdmissibilityReading :=
      { canonicalReading with covidExtension := .counterfactualWindowedTwoMonth }
    computeTimeLimitDeadline canonicalReading ⟨2019, 11, 1⟩ ⟨2019, 11, 1⟩ = ⟨2020, 8, 1⟩ ∧
    computeTimeLimitDeadline rCf ⟨2019, 11, 1⟩ ⟨2019, 11, 1⟩ = ⟨2020, 7, 1⟩ ∧
    (evalTimeLimit canonicalReading c).status = .sat ∧
    (evalAdmissibility canonicalReading c).status = .sat ∧
    (evalTimeLimit rCf c).status = .viol := by
  decide

/-- *Saakashvili v. Georgia* (dec., §§ 46–59):
    Final domestic decision `2020-01-16` yields normal 6-month expiry `2020-07-16`,
    after `2020-06-15` (and start before `2020-03-16`). No extension under any reading. -/
theorem saakashvili_post_june15_deadline_no_extension (r : AdmissibilityReading) :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2020, 1, 16⟩
      timeLimitStartDate := some ⟨2020, 1, 16⟩
      applicationDate := ⟨2020, 8, 1⟩
      examinationDate := ⟨2022, 3, 1⟩
    }
    computeTimeLimitDeadline r ⟨2020, 1, 16⟩ ⟨2020, 1, 16⟩ = ⟨2020, 7, 16⟩ ∧
    (evalTimeLimit r c).status = .viol := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;> decide

/-- COVID-19 Window 1 (`2020-03-16..2020-04-15`) deadline receives +3 months across all
    16 readings (`2019-09-20` -> raw `2020-03-20` -> extended `2020-06-20`). -/
theorem covid_window1_deadline_gets_three_months_all_readings (r : AdmissibilityReading) :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2019, 9, 20⟩
      timeLimitStartDate := some ⟨2019, 9, 20⟩
      applicationDate := ⟨2020, 6, 20⟩
      examinationDate := ⟨2022, 6, 30⟩
    }
    computeTimeLimitDeadline r ⟨2019, 9, 20⟩ ⟨2019, 9, 20⟩ = ⟨2020, 6, 20⟩ ∧
    (evalTimeLimit r c).status = .sat ∧
    (evalAdmissibility r c).status = .sat := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;> decide

theorem continuing_situation_ongoing_timely_with_due_diligence (r : AdmissibilityReading) :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := none
      applicationDate := ⟨2024, 3, 15⟩
      examinationDate := ⟨2024, 9, 1⟩
      continuingSituation := .yes
      situationEndDate := none
      dueDiligenceRequired := true
      dueDiligenceExercised := .yes
      effectiveRemedyExists := .no
    }
    (evalTimeLimit r c).status = .sat ∧ (evalAdmissibility r c).status = .sat := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;> decide

theorem continuing_situation_lack_of_due_diligence_inadmissible (r : AdmissibilityReading) :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := none
      applicationDate := ⟨2024, 3, 15⟩
      examinationDate := ⟨2024, 9, 1⟩
      continuingSituation := .yes
      situationEndDate := none
      dueDiligenceRequired := true
      dueDiligenceExercised := .no
      effectiveRemedyExists := .no
    }
    (evalTimeLimit r c).status = .viol ∧ (evalAdmissibility r c).status = .viol := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;> decide

/-- *Varnava* universal invariant: adding a `situationEndDate` (even a timely one!) MUST
    NEVER erase an established due-diligence failure. -/
theorem continuing_situation_end_date_never_erases_due_diligence_failure
    (r : AdmissibilityReading) :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := none
      applicationDate := ⟨2024, 3, 15⟩
      examinationDate := ⟨2024, 9, 1⟩
      continuingSituation := .yes
      situationEndDate := some ⟨2024, 2, 1⟩
      dueDiligenceRequired := true
      dueDiligenceExercised := .no
      effectiveRemedyExists := .no
    }
    (evalTimeLimit r c).status = .viol ∧ (evalAdmissibility r c).status = .viol := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;> decide

/-- Universal *Varnava* invariant across ALL branches (including when `finalDecisionTakenDate`
    or `situationEndDate` is `some _`): if `continuingSituation = .yes`,
    `dueDiligenceRequired = true`, and `dueDiligenceExercised = .no`, both `evalTimeLimit`
    and `evalAdmissibility` are `.viol`. -/
theorem varnava_due_diligence_failure_always_viol
    (r : AdmissibilityReading) (c : AdmissibilityCase)
    (hcont : c.continuingSituation = .yes)
    (hreq : c.dueDiligenceRequired = true)
    (hno : c.dueDiligenceExercised = .no) :
    (evalTimeLimit r c).status = .viol ∧ (evalAdmissibility r c).status = .viol := by
  have hdd : (evalVarnavaDueDiligence c).status = .viol := by
    simp [evalVarnavaDueDiligence, hcont, hreq, hno, Verdict.requireEvaluative, Verdict.mkViol]
  have htl : (evalTimeLimit r c).status = .viol := by
    unfold evalTimeLimit
    apply allOf_viol_of_mem_viol
    · exact ⟨evalVarnavaDueDiligence c, by simp, hdd⟩
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact evalRule47DateOfIntroduction_not_conf r c
      · exact evalVarnavaDueDiligence_not_conf c
      · repeat (first
          | split
          | simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet])
  refine ⟨htl, ?_⟩
  unfold evalAdmissibility
  apply allOf_viol_of_mem_viol
  · exact ⟨evalTimeLimit r c, by simp, htl⟩
  · exact allComponents_not_conf r c

theorem continuing_situation_unknown_due_diligence_is_openTexture (r : AdmissibilityReading) :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := none
      applicationDate := ⟨2024, 3, 15⟩
      examinationDate := ⟨2024, 9, 1⟩
      continuingSituation := .yes
      situationEndDate := none
      dueDiligenceRequired := true
      dueDiligenceExercised := .unknown
      effectiveRemedyExists := .no
    }
    (evalTimeLimit r c).status = .undet ∧ (evalTimeLimit r c).hasOpenTexture = true := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;> decide

/-! #### Group 4: Art. 34 Standing, Victim Status & Non-Hindrance (*Radio France*, *Scordino*, *Zakharov*, *Mamatkulov*) -/

/-- *Radio France and Others v. France* (dec. § 26) / *Islamic Republic of Iran Shipping Lines
    v. Turkey* (§§ 80–81) / *Slovenia v. Croatia* [GC] (§§ 61–64):
    Governmental organisations lack Art. 34 standing across all 16 readings. -/
theorem art34_governmental_org_always_inadmissible (r : AdmissibilityReading) (c : AdmissibilityCase)
    (hch : c.channel = .individualArt34) (hgov : c.applicantKind = .governmentalOrg) :
    (evalArt34Standing r c).status = .viol ∧ (evalAdmissibility r c).status = .viol := by
  have hs : (evalArt34Standing r c).status = .viol := by
    unfold evalArt34Standing
    rw [hch, hgov]
    apply allOf_viol_of_mem_viol
    · exact ⟨Verdict.mkViol "Art.34:governmental_organisation_lacks_standing", by simp, rfl⟩
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · simp [Verdict.mkViol]
      · cases c.victimCategory <;> try (cases r.potentialVictim) <;>
          simp [Verdict.mkSat, Verdict.mkViol, verdict_requireEvaluative_not_conf]
      · exact verdict_requireFact_not_conf c.victimStatusSubstantiated _ _
      · exact evalScordinoVictimRetention_not_conf c.domesticAcknowledgmentOfBreach c.domesticAdequateRedress
  refine ⟨hs, ?_⟩
  unfold evalAdmissibility
  apply allOf_viol_of_mem_viol
  · exact ⟨evalArt34Standing r c, by simp, hs⟩
  · exact allComponents_not_conf r c

theorem art34_actio_popularis_always_inadmissible (r : AdmissibilityReading) (c : AdmissibilityCase)
    (hch : c.channel = .individualArt34) (hap : c.victimCategory = .actioPopularis) :
    (evalArt34Standing r c).status = .viol := by
  unfold evalArt34Standing
  rw [hch, hap]
  apply allOf_viol_of_mem_viol
  · exact ⟨Verdict.mkViol "Art.34:actio_popularis_inadmissible", by simp, rfl⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · cases c.applicantKind <;>
        simp [Verdict.mkSat, Verdict.mkViol, verdict_requireEvaluative_not_conf]
    · simp [Verdict.mkViol]
    · exact verdict_requireFact_not_conf c.victimStatusSubstantiated _ _
    · exact evalScordinoVictimRetention_not_conf c.domesticAcknowledgmentOfBreach c.domesticAdequateRedress

/-- Safe default check (*Radio France* § 26): a contested public-law entity whose
    `publicLawEntityIndependent` is omitted defaults to `.unknown` -> evaluative
    `openTexture`, NEVER silently collapsing to `.sat`. -/
theorem art34_public_law_entity_default_unknown_is_openTexture (r : AdmissibilityReading) :
    let c : AdmissibilityCase := {
      applicantKind := .publicLawEntityContested
      finalDecisionTakenDate := some ⟨2023, 2, 1⟩
      timeLimitStartDate := some ⟨2023, 2, 1⟩
      applicationDate := ⟨2023, 5, 1⟩
      examinationDate := ⟨2023, 9, 1⟩
    }
    (evalArt34Standing r c).status = .undet ∧
    (evalArt34Standing r c).hasOpenTexture = true := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;> decide

/-- Safe default check (*Roman Zakharov v. Russia* [GC] § 171): a potential-victim claim
    whose `potentialVictimDemonstrated` is omitted defaults to `.unknown` -> evaluative
    `openTexture` under `canonicalReading`, NEVER silently collapsing to `.sat`. -/
theorem art34_potential_victim_default_unknown_is_openTexture :
    let c : AdmissibilityCase := {
      victimCategory := .potentialVictim
      finalDecisionTakenDate := some ⟨2023, 2, 1⟩
      timeLimitStartDate := some ⟨2023, 2, 1⟩
      applicationDate := ⟨2023, 5, 1⟩
      examinationDate := ⟨2023, 9, 1⟩
    }
    (evalArt34Standing canonicalReading c).status = .undet ∧
    (evalArt34Standing canonicalReading c).hasOpenTexture = true := by
  decide

/-- Reading sensitivity for demonstrated potential-victim standing (*Roman Zakharov* [GC] § 171). -/
theorem art34_potential_victim_reading_sensitivity :
    let c : AdmissibilityCase := {
      victimCategory := .potentialVictim
      potentialVictimDemonstrated := .yes
      finalDecisionTakenDate := some ⟨2023, 2, 1⟩
      timeLimitStartDate := some ⟨2023, 2, 1⟩
      applicationDate := ⟨2023, 5, 1⟩
      examinationDate := ⟨2023, 9, 1⟩
    }
    let rStrict : AdmissibilityReading := { canonicalReading with potentialVictim := .strictDirectHarmOnly }
    (evalArt34Standing canonicalReading c).status = .sat ∧
    (evalArt34Standing rStrict c).status = .viol := by
  decide

/-- Landmark *Scordino v. Italy (no. 1)* [GC] (§§ 179–193):
    Domestic acknowledgment WITHOUT adequate redress does NOT remove victim status. -/
theorem art34_scordino_acknowledgment_alone_retains_victim_status :
    (evalScordinoVictimRetention .yes .no).status = .sat := by
  decide

/-- Landmark *Scordino v. Italy (no. 1)* [GC]:
    Redress WITHOUT acknowledgment of the Convention breach does NOT remove victim status. -/
theorem art34_scordino_redress_alone_retains_victim_status :
    (evalScordinoVictimRetention .no .yes).status = .sat := by
  decide

/-- Landmark *Scordino v. Italy (no. 1)* [GC]:
    ONLY the conjunction of BOTH acknowledgment AND adequate redress removes victim status. -/
theorem art34_scordino_both_acknowledgment_and_redress_loses_victim_status
    (r : AdmissibilityReading) (c : AdmissibilityCase)
    (hch : c.channel = .individualArt34)
    (hack : c.domesticAcknowledgmentOfBreach = .yes)
    (hred : c.domesticAdequateRedress = .yes) :
    (evalArt34Standing r c).status = .viol := by
  unfold evalArt34Standing
  rw [hch, hack, hred]
  apply allOf_viol_of_mem_viol
  · exact ⟨evalScordinoVictimRetention .yes .yes, by simp, rfl⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · cases c.applicantKind <;>
        simp [Verdict.mkSat, Verdict.mkViol, verdict_requireEvaluative_not_conf]
    · cases c.victimCategory <;> try (cases r.potentialVictim) <;>
        simp [Verdict.mkSat, Verdict.mkViol, verdict_requireEvaluative_not_conf]
    · exact verdict_requireFact_not_conf c.victimStatusSubstantiated _ _
    · simp [evalScordinoVictimRetention, Verdict.mkViol]

/-- *Scordino* simultaneous uncertainty preservation: when BOTH domestic acknowledgment and
    adequate redress are `.unknown`, `Verdict.and` preserves BOTH `missingFact` and
    `openTexture` without dropping either. -/
theorem art34_scordino_both_unknown_preserves_missingFact_and_openTexture :
    let v := evalScordinoVictimRetention .unknown .unknown
    v.status = .undet ∧
    v.hasMissingFact = true ∧
    v.hasOpenTexture = true ∧
    v.uncertain.length = 2 := by
  decide

/-- *Mamatkulov and Askarov v. Turkey* [GC]: State hindrance of petition or breach of a
    Rule 39 interim measure breaches Art. 34 sentence 2. -/
theorem art34_non_hindrance_and_rule39_breach :
    (evalArt34NonHindrance ⟨.no, .no⟩).status = .sat ∧
    (evalArt34NonHindrance ⟨.yes, .no⟩).status = .viol ∧
    (evalArt34NonHindrance ⟨.no, .yes⟩).status = .viol := by
  decide

/-! #### Group 5: Art. 35 § 1 Exhaustion of Domestic Remedies (*Vuckovic*) -/

/-- Universal structural invariant: an unexhausted effective domestic remedy with no
    dispensation exception renders the application inadmissible across all 16 readings. -/
theorem art35_1_unexhausted_effective_remedy_always_viol
    (r : AdmissibilityReading) (c : AdmissibilityCase)
    (heff : c.effectiveRemedyExists = .yes)
    (hstr : c.structurallyIneffective = .no)
    (hadm : hasAdministrativePracticeDispensation c = .no)
    (hspc : c.specialCircumstancesDispensation = .no)
    (hexh : c.exhaustedInSubstance = .no) :
    (evalExhaustion r c).status = .viol ∧ (evalAdmissibility r c).status = .viol := by
  have he : (evalExhaustion r c).status = .viol := by
    simp [evalExhaustion, heff, hstr, hadm, hspc, hexh, TriBool.or, Verdict.mkViol]
  refine ⟨he, ?_⟩
  unfold evalAdmissibility
  apply allOf_viol_of_mem_viol
  · exact ⟨evalExhaustion r c, by simp, he⟩
  · exact allComponents_not_conf r c

theorem art35_1_no_effective_remedy_dispenses_exhaustion
    (r : AdmissibilityReading) (c : AdmissibilityCase)
    (hno : c.effectiveRemedyExists = .no) :
    (evalExhaustion r c).status = .sat := by
  simp [evalExhaustion, hno, Verdict.mkSat]

/-- *Vuckovic* § 73 administrative practice dispenses exhaustion when ALL THREE cumulative
    conditions hold (repeated incompatible acts + official tolerance + resulting futility). -/
theorem art35_1_administrative_practice_all_three_elements_dispense
    (r : AdmissibilityReading) (c : AdmissibilityCase)
    (hrep : c.adminPracticeRepeatedActs = .yes)
    (htol : c.adminPracticeOfficialTolerance = .yes)
    (hfut : c.adminPracticeRendersRemediesFutile = .yes) :
    (evalExhaustion r c).status = .sat := by
  have hadm : hasAdministrativePracticeDispensation c = .yes := by
    simp [hasAdministrativePracticeDispensation, hrep, htol, hfut, TriBool.and]
  have hd : c.structurallyIneffective.or
      ((hasAdministrativePracticeDispensation c).or c.specialCircumstancesDispensation) = .yes := by
    cases c.structurallyIneffective <;> cases c.specialCircumstancesDispensation <;>
      simp [hadm, TriBool.or]
  unfold evalExhaustion
  rw [hd]
  cases c.effectiveRemedyExists <;> simp [Verdict.mkSat]

/-- *Vuckovic* § 73: repeated acts WITHOUT official tolerance (or without futility) do NOT
    dispense exhaustion of an effective domestic remedy. -/
theorem art35_1_administrative_practice_partial_elements_do_not_dispense
    (r : AdmissibilityReading) :
    let cNoTol : AdmissibilityCase := {
      effectiveRemedyExists := .yes
      adminPracticeRepeatedActs := .yes
      adminPracticeOfficialTolerance := .no
      adminPracticeRendersRemediesFutile := .yes
      exhaustedInSubstance := .no
      finalDecisionTakenDate := some ⟨2023, 2, 1⟩
      timeLimitStartDate := some ⟨2023, 2, 1⟩
      applicationDate := ⟨2023, 5, 1⟩
      examinationDate := ⟨2023, 9, 1⟩
    }
    let cNoFut : AdmissibilityCase := {
      cNoTol with
      adminPracticeOfficialTolerance := .yes
      adminPracticeRendersRemediesFutile := .no
    }
    (evalExhaustion r cNoTol).status = .viol ∧
    (evalExhaustion r cNoFut).status = .viol := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;> decide

theorem art35_1_structural_ineffectiveness_dispenses_exhaustion
    (r : AdmissibilityReading) (c : AdmissibilityCase)
    (hstr : c.structurallyIneffective = .yes) :
    (evalExhaustion r c).status = .sat := by
  unfold evalExhaustion
  have hd : c.structurallyIneffective.or
      ((hasAdministrativePracticeDispensation c).or c.specialCircumstancesDispensation) = .yes := by
    simp [hstr, TriBool.or]
  rw [hd]
  cases c.effectiveRemedyExists <;> simp [Verdict.mkSat]

/-- Kleene-monotonic short-circuit: when `exhaustedInSubstance = .yes` AND
    `compliedWithFormalRules = .yes`, `evalExhaustion` returns `.sat` even when
    `effectiveRemedyExists = .unknown` (since both `.yes` and `.no` yield `.sat`). -/
theorem art35_1_exhausted_substance_and_form_short_circuits_unknown_remedy
    (r : AdmissibilityReading) (c : AdmissibilityCase)
    (hsub : c.exhaustedInSubstance = .yes)
    (hform : c.compliedWithFormalRules = .yes) :
    (evalExhaustion r c).status = .sat := by
  have hatt : exhaustionAttemptSatisfied r c = true := by
    simp [exhaustionAttemptSatisfied, hsub, hform]
  unfold evalExhaustion
  cases c.effectiveRemedyExists <;>
  cases (c.structurallyIneffective.or
    ((hasAdministrativePracticeDispensation c).or c.specialCircumstancesDispensation)) <;>
  simp [hatt, hsub, hform, Verdict.mkSat]

/-- Reading sensitivity under *Vuckovic and Others v. Serbia* [GC]:
    Complaint raised in substance, rejected domestically only due to excessive formalism. -/
theorem art35_1_vuckovic_formalism_reading_sensitivity :
    let c : AdmissibilityCase := {
      exhaustedInSubstance := .yes
      compliedWithFormalRules := .no
      excessiveFormalismByDomesticCourt := .yes
      finalDecisionTakenDate := some ⟨2023, 2, 1⟩
      timeLimitStartDate := some ⟨2023, 2, 1⟩
      applicationDate := ⟨2023, 5, 1⟩
      examinationDate := ⟨2023, 9, 1⟩
    }
    let rStrict : AdmissibilityReading := { canonicalReading with exhaustion := .strictFormalist }
    (evalExhaustion canonicalReading c).status = .sat ∧
    (evalExhaustion rStrict c).status = .viol := by
  decide

/-! #### Group 6: Art. 35 § 2, Art. 35 § 3(a)-(b), Art. 33 Inter-State, Protocol 14 & Protocol 15 Art. 5 -/

/-- Convention text invariant: Art. 35 § 2 and Art. 35 § 3 expressly apply only to
    applications "submitted under Article 34", NEVER to Art. 33 inter-State applications. -/
theorem interState_art33_exempt_from_art35_2_and_3 (c : AdmissibilityCase)
    (h : c.channel = .interStateArt33) :
    (evalArt35_2 c).status = .sat ∧
    (evalArt35_3a c).status = .sat ∧
    (evalArt35_3b c).status = .sat := by
  simp [evalArt35_2, evalArt35_3a, evalArt35_3b, h, Verdict.mkSat]

/-- Universal Art. 33 inter-State invariance under ALL Rule 47 fields (inter-State
    applications are governed by Rule 46, never Rule 47): modifying ANY Rule 47 field
    (including invalid or future `rule47CourtDecidedDifferentIntroDate`, `rule47Complete`,
    § 5.1 exceptions, § 6(b) discretion, substantive notice, or Rule 47 § 4 confidentiality)
    leaves `evalAdmissibility` completely invariant across all 16 readings. -/
theorem interState_art33_invariant_under_all_rule47_fields
    (r : AdmissibilityReading) (c : AdmissibilityCase)
    (hch : c.channel = .interStateArt33)
    (r47Comp r47Expl r47Im r47Dir r47Sec6b r47Notice : TriBool)
    (r47Date : Option SimpleDate)
    (r47PubAnon : Bool) :
    let c' : AdmissibilityCase := {
      c with
      rule47Complete := r47Comp
      rule47AdequateExplanation := r47Expl
      rule47InterimMeasureRequest := r47Im
      rule47CourtDirectedOtherwise := r47Dir
      rule47CourtDecidedDifferentIntroDate := r47Date
      rule47Section6bDiscretion := r47Sec6b
      rule47SubstantiveNoticeGiven := r47Notice
      publicAnonymityRequestedRule47_4 := r47PubAnon
    }
    evalAdmissibility r c' = evalAdmissibility r c := by
  dsimp only
  simp [evalAdmissibility, evalChronology, evalArt34Standing, evalExhaustion,
    evalRule47ExaminationBar, evalTimeLimit, allTimeLimitDatesValid, effectiveIntroDate,
    evalRule47DateOfIntroduction, evalVarnavaDueDiligence, evalArt35_2, evalArt35_3a,
    evalArt35_3b, hasAdministrativePracticeDispensation, exhaustionAttemptSatisfied, hch]

/-- Art. 35 § 2(a) anonymity to the Court vs. Rule 47 § 4 confidentiality from the public. -/
theorem art35_2a_anonymous_vs_rule47_4_confidentiality :
    let cAnon : AdmissibilityCase := { isAnonymousToCourt := .yes }
    let cConf : AdmissibilityCase := {
      isAnonymousToCourt := .no
      publicAnonymityRequestedRule47_4 := true
    }
    (evalArt35_2 cAnon).status = .viol ∧ (evalArt35_2 cConf).status = .sat := by
  decide

/-- Art. 35 § 2(b) & *Harkins v. UK* [GC]: prior examination or another international
    procedure does NOT bar admissibility when `matterSubstantiallySame = .no`. -/
theorem art35_2b_not_substantially_same_is_admissible :
    let c : AdmissibilityCase := {
      alreadyExaminedByCourt := .yes
      matterSubstantiallySame := .no
      containsRelevantNewInfo := .no
    }
    (evalArt35_2 c).status = .sat := by
  decide

/-- Art. 35 § 2(b) & *Harkins v. UK* [GC]: duplication bar triggers ONLY when the matter is
    substantially the same AND contains no relevant new information. -/
theorem art35_2b_substantially_same_no_new_info_is_viol :
    let c : AdmissibilityCase := {
      alreadyExaminedByCourt := .yes
      matterSubstantiallySame := .yes
      containsRelevantNewInfo := .no
    }
    (evalArt35_2 c).status = .viol := by
  decide

/-- Art. 35 § 2(b): when prior examination occurred and `matterSubstantiallySame = .unknown`
    (with no new info), `evalArt35_2` yields `openTexture` rather than collapsing. -/
theorem art35_2b_unknown_substantial_sameness_is_openTexture :
    let c : AdmissibilityCase := {
      alreadyExaminedByCourt := .yes
      matterSubstantiallySame := .unknown
      containsRelevantNewInfo := .no
    }
    (evalArt35_2 c).status = .undet ∧ (evalArt35_2 c).hasOpenTexture = true := by
  decide

/-- Art. 35 § 2(b): relevant new information defeats the substantially-same-matter bar. -/
theorem art35_2b_relevant_new_info_defeats_duplication_bar (c : AdmissibilityCase)
    (hch : c.channel = .individualArt34)
    (hanon : c.isAnonymousToCourt = .no)
    (hnew : c.containsRelevantNewInfo = .yes) :
    (evalArt35_2 c).status = .sat := by
  unfold evalArt35_2
  rw [hch, hanon, hnew]
  simp [Verdict.mkSat, Verdict.and, StatusTag.and]

/-- Art. 35 § 3(a): explicit separation of factual missingness (`incompatibleJurisdictional`)
    from evaluative open texture (`incompatibleRationeMateriae`). -/
theorem art35_3a_incompatibility_factual_vs_ratione_materiae_openTexture :
    let cJuris : AdmissibilityCase := { incompatibleJurisdictional := .unknown }
    let cMat : AdmissibilityCase := { incompatibleRationeMateriae := .unknown }
    (evalArt35_3a cJuris).status = .undet ∧
    (evalArt35_3a cJuris).hasMissingFact = true ∧
    (evalArt35_3a cJuris).hasOpenTexture = false ∧
    (evalArt35_3a cMat).status = .undet ∧
    (evalArt35_3a cMat).hasOpenTexture = true ∧
    (evalArt35_3a cMat).hasMissingFact = false := by
  decide

/-- Art. 35 § 3(a) (*Kruskovic v. Croatia*): explicit separation of factual missingness
    (`abuseDeceptiveConductFact = .unknown` with `abuseEvaluativeThresholdMet = .yes`) from
    evaluative open texture (`abuseDeceptiveConductFact = .yes` with
    `abuseEvaluativeThresholdMet = .unknown`). -/
theorem art35_3a_abuse_factual_vs_evaluative_openTexture :
    let cFact : AdmissibilityCase := {
      abuseDeceptiveConductFact := .unknown
      abuseEvaluativeThresholdMet := .yes
    }
    let cEval : AdmissibilityCase := {
      abuseDeceptiveConductFact := .yes
      abuseEvaluativeThresholdMet := .unknown
    }
    (evalArt35_3a cFact).status = .undet ∧
    (evalArt35_3a cFact).hasMissingFact = true ∧
    (evalArt35_3a cFact).hasOpenTexture = false ∧
    (evalArt35_3a cEval).status = .undet ∧
    (evalArt35_3a cEval).hasOpenTexture = true ∧
    (evalArt35_3a cEval).hasMissingFact = false := by
  decide

/-- Art. 35 § 3(a) (*Kruskovic v. Croatia*): factual deceptive/irregular conduct ALONE
    does NOT constitute an abuse violation when `abuseEvaluativeThresholdMet = .no` (`.sat`)
    or `.unknown` (evaluative `openTexture`); `.viol` requires BOTH prongs `.yes`, and both
    `.unknown` preserves both `missingFact` and `openTexture`. -/
theorem art35_3a_kruskovic_abuse_requires_both_fact_and_threshold :
    let cFactOnly : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2023, 2, 1⟩
      timeLimitStartDate := some ⟨2023, 2, 1⟩
      applicationDate := ⟨2023, 5, 1⟩
      examinationDate := ⟨2023, 9, 1⟩
      abuseDeceptiveConductFact := .yes
      abuseEvaluativeThresholdMet := .no
    }
    let cEvalOnly : AdmissibilityCase := {
      cFactOnly with
      abuseDeceptiveConductFact := .no
      abuseEvaluativeThresholdMet := .yes
    }
    let cUnknownThreshold : AdmissibilityCase := {
      cFactOnly with
      abuseEvaluativeThresholdMet := .unknown
    }
    let cBothYes : AdmissibilityCase := {
      cFactOnly with
      abuseEvaluativeThresholdMet := .yes
    }
    let vBothUnknown := evalArt35_3aAbuse .unknown .unknown
    (evalArt35_3a cFactOnly).status = .sat ∧
    (evalAdmissibility canonicalReading cFactOnly).status = .sat ∧
    (evalArt35_3a cEvalOnly).status = .sat ∧
    evalArt35_3aAbuse .yes .unknown =
      Verdict.mkOpenTexture (.custom "art35_3a_abuse_of_right_threshold") ∧
    evalArt35_3aAbuse .unknown .yes =
      Verdict.mkMissing "Art35_3a:abuse_deceptive_conduct_fact" ∧
    (evalArt35_3a cUnknownThreshold).status = .undet ∧
    (evalArt35_3a cUnknownThreshold).hasOpenTexture = true ∧
    (evalArt35_3a cBothYes).status = .viol ∧
    (evalAdmissibility canonicalReading cBothYes).status = .viol ∧
    vBothUnknown.status = .undet ∧
    vBothUnknown.hasMissingFact = true ∧
    vBothUnknown.hasOpenTexture = true ∧
    vBothUnknown.uncertain.length = 2 := by
  exact ⟨by decide, by decide, by decide, rfl, rfl, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Art. 35 § 3(a): an unassessed `manifestlyIllFounded = .unknown` never silently collapses
    to `.sat` or `.viol`; it yields evaluative `openTexture`. -/
theorem art35_3a_manifestly_ill_founded_unknown_is_openTexture (c : AdmissibilityCase)
    (hch : c.channel = .individualArt34)
    (hj : c.incompatibleJurisdictional = .no)
    (hm : c.incompatibleRationeMateriae = .no)
    (hman : c.manifestlyIllFounded = .unknown)
    (haf : c.abuseDeceptiveConductFact = .no)
    (hae : c.abuseEvaluativeThresholdMet = .no) :
    (evalArt35_3a c).status = .undet ∧ (evalArt35_3a c).hasOpenTexture = true := by
  simp [evalArt35_3a, evalArt35_3aAbuse, hch, hj, hm, hman, haf, hae, Verdict.allOf, Verdict.and,
    StatusTag.and, Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.hasOpenTexture]

/-- Protocol No. 14 (`2010-06-01`) temporal applicability: a 2009 examination CANNOT reject
    an application under Art. 35 § 3(b) because Protocol No. 14 was not yet in force. -/
theorem art35_3b_pre_protocol14_2009_inapplicable (r : AdmissibilityReading) :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2008, 6, 1⟩
      timeLimitStartDate := some ⟨2008, 6, 1⟩
      applicationDate := ⟨2008, 10, 1⟩
      examinationDate := ⟨2009, 6, 15⟩
      sufferedSignificantDisadvantage := .no
      respectForHumanRightsRequiresMerits := .no
      dulyConsideredByDomesticTribunal := .yes
    }
    isArt35_3bApplicable c = false ∧
    (evalArt35_3b c).status = .sat ∧
    (evalAdmissibility r c).status = .sat := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;> decide

/-- Protocol No. 14 Art. 20 § 2 transitional protection: an application introduced BEFORE
    `2010-06-01` and declared admissible before `2010-06-01` CANNOT be rejected under
    Art. 35 § 3(b) even on a post-2010 examination date. -/
theorem art35_3b_protocol14_art20_declared_admissible_transitional_bar :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2008, 6, 1⟩
      timeLimitStartDate := some ⟨2008, 6, 1⟩
      applicationDate := ⟨2008, 10, 1⟩
      examinationDate := ⟨2010, 9, 1⟩
      declaredAdmissibleBeforeProtocol14 := true
      sufferedSignificantDisadvantage := .no
      respectForHumanRightsRequiresMerits := .no
      dulyConsideredByDomesticTribunal := .yes
    }
    isProtocol14AdmissibilityConsistent c = true ∧
    isArt35_3bApplicable c = false ∧
    (evalArt35_3b c).status = .sat := by
  decide

/-- Protocol No. 14 Art. 20 § 2 chronology guard: a 2023 application claiming
    `declaredAdmissibleBeforeProtocol14 := true` is chronologically inconsistent and MUST
    yield `.undet (.missingFact "Art35:inconsistent_pre_protocol14_admissibility_for_post_2010_application")`,
    NEVER `.sat`. -/
theorem art35_3b_protocol14_art20_post_2010_application_inconsistent_not_sat
    (r : AdmissibilityReading) :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2023, 2, 1⟩
      timeLimitStartDate := some ⟨2023, 2, 1⟩
      applicationDate := ⟨2023, 5, 1⟩
      examinationDate := ⟨2023, 9, 1⟩
      declaredAdmissibleBeforeProtocol14 := true
      sufferedSignificantDisadvantage := .no
      respectForHumanRightsRequiresMerits := .no
      dulyConsideredByDomesticTribunal := .yes
    }
    isProtocol14AdmissibilityConsistent c = false ∧
    evalArt35_3b c =
      Verdict.mkMissing "Art35:inconsistent_pre_protocol14_admissibility_for_post_2010_application" ∧
    (evalArt35_3b c).status = .undet ∧
    (evalAdmissibility r c).status = .undet ∧
    (evalAdmissibility r c).status ≠ .sat := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;>
      exact ⟨rfl, rfl, rfl, by decide, by decide⟩

/-- Universal Protocol No. 14 Art. 20 § 2 chronology invariant: for ANY individual
    application introduced on or after `2010-06-01`, setting
    `declaredAdmissibleBeforeProtocol14 = true` NEVER yields `.sat` under Art. 35 § 3(b) or
    `evalAdmissibility`. -/
theorem art35_3b_protocol14_art20_inconsistent_never_sat_universal
    (r : AdmissibilityReading) (c : AdmissibilityCase)
    (hch : c.channel = .individualArt34)
    (hvalApp : c.applicationDate.isValid = true)
    (hvalExam : c.examinationDate.isValid = true)
    (hchron : c.examinationDate.lt c.applicationDate = false)
    (hdecl : c.declaredAdmissibleBeforeProtocol14 = true)
    (hpost : (effectiveIntroDate c).lt protocol14EntryIntoForce = false) :
    evalArt35_3b c =
      Verdict.mkMissing "Art35:inconsistent_pre_protocol14_admissibility_for_post_2010_application" ∧
    (evalAdmissibility r c).status ≠ .sat := by
  have h3b : evalArt35_3b c =
      Verdict.mkMissing "Art35:inconsistent_pre_protocol14_admissibility_for_post_2010_application" := by
    unfold evalArt35_3b
    rw [hch]
    simp [isProtocol14AdmissibilityConsistent, hvalApp, hvalExam, hchron, hdecl, hpost]
  refine ⟨h3b, ?_⟩
  unfold evalAdmissibility
  apply allOf_not_sat_of_mem_not_sat
  refine ⟨evalArt35_3b c, by simp, ?_⟩
  simp [h3b, Verdict.mkMissing, Verdict.mkUndet]

/-- Universal Art. 35 § 3(b) Safeguard 1 invariant (both pre-Protocol 15 and post-Protocol 15):
    Whenever dates and Protocol No. 14 transitional metadata are chronologically consistent
    and respect for human rights requires an examination on the merits, the Court CANNOT
    reject under Art. 35 § 3(b). -/
theorem art35_3b_respect_safeguard_always_prevents_rejection (c : AdmissibilityCase)
    (hvalApp : c.applicationDate.isValid = true)
    (hvalExam : c.examinationDate.isValid = true)
    (hchron : c.examinationDate.lt c.applicationDate = false)
    (hp14 : isProtocol14AdmissibilityConsistent c = true)
    (hresp : c.respectForHumanRightsRequiresMerits = .yes) :
    (evalArt35_3b c).status = .sat := by
  unfold evalArt35_3b
  cases c.channel
  · simp [hvalApp, hvalExam, hchron, hp14, hresp, Verdict.mkSat]
  · simp [Verdict.mkSat]

/-- Pre-Protocol 15 Art. 35 § 3(b) Safeguard 2 (`< 2021-08-01`):
    A case NOT duly considered by a domestic tribunal could not be rejected prior to
    `2021-08-01` (with chronologically consistent `2020-12-01 <= 2021-03-01 <= 2021-07-31`). -/
theorem art35_3b_safeguard2_pre_p15_protects_unduly_considered_case :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2020, 12, 1⟩
      timeLimitStartDate := some ⟨2020, 12, 1⟩
      applicationDate := ⟨2021, 3, 1⟩
      examinationDate := ⟨2021, 7, 31⟩
      sufferedSignificantDisadvantage := .no
      respectForHumanRightsRequiresMerits := .no
      dulyConsideredByDomesticTribunal := .no
    }
    isSafeguard2Active c.examinationDate = true ∧
    (evalArt35_3b c).status = .sat ∧
    (evalAdmissibility canonicalReading c).status = .sat := by
  decide

/-- Universal pre-Protocol 15 Safeguard 2 short-circuit:
    When `isSafeguard2Active c.examinationDate = true` and `dulyConsideredByDomesticTribunal = .no`,
    Safeguard 2 ALONE bars rejection (`.sat`) EVEN WHEN `respectForHumanRightsRequiresMerits = .unknown`
    (whether `sufferedSignificantDisadvantage` is `.no`, `.yes`, or `.unknown`). -/
theorem art35_3b_safeguard2_pre_p15_short_circuits_unknown_safeguard1 (c : AdmissibilityCase)
    (hvalApp : c.applicationDate.isValid = true)
    (hvalExam : c.examinationDate.isValid = true)
    (hchron : c.examinationDate.lt c.applicationDate = false)
    (hp14 : isProtocol14AdmissibilityConsistent c = true)
    (hsg2 : isSafeguard2Active c.examinationDate = true)
    (hduly : c.dulyConsideredByDomesticTribunal = .no) :
    (evalArt35_3b c).status = .sat := by
  unfold evalArt35_3b
  cases c.channel
  · simp [hvalApp, hvalExam, hchron, hp14, hsg2, hduly, Verdict.mkSat]
  · simp [Verdict.mkSat]

/-- Protocol No. 15 Art. 5 temporal transition (`2021-08-01`):
    Starting on `2021-08-01`, Safeguard 2 is deleted; identical facts are now inadmissible
    under Art. 35 § 3(b) (subject only to Safeguard 1). -/
theorem art35_3b_protocol15_art5_deletes_safeguard2 :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2020, 12, 1⟩
      timeLimitStartDate := some ⟨2020, 12, 1⟩
      applicationDate := ⟨2021, 3, 1⟩
      examinationDate := ⟨2021, 8, 1⟩
      sufferedSignificantDisadvantage := .no
      respectForHumanRightsRequiresMerits := .no
      dulyConsideredByDomesticTribunal := .no
    }
    isSafeguard2Active c.examinationDate = false ∧
    (evalArt35_3b c).status = .viol ∧
    (evalAdmissibility canonicalReading c).status = .viol := by
  decide

/-- Landmark *Korolev v. Russia* (dec., no. 25551/05, 1 July 2010):
    Non-enforcement of judgment debt of 22.50 RUB (< EUR 1), no respect-for-human-rights
    issue, duly considered by domestic courts -> inadmissible under Art. 35 § 3(b) across
    all 16 readings. -/
theorem art35_3b_korolev_inadmissible (r : AdmissibilityReading) :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2005, 4, 1⟩
      timeLimitStartDate := some ⟨2005, 4, 1⟩
      applicationDate := ⟨2005, 7, 1⟩
      examinationDate := ⟨2010, 7, 1⟩
      sufferedSignificantDisadvantage := .no
      respectForHumanRightsRequiresMerits := .no
      dulyConsideredByDomesticTribunal := .yes
    }
    (evalArt35_3b c).status = .viol ∧ (evalAdmissibility r c).status = .viol := by
  cases r with
  | mk e cov p r47 =>
    cases e <;> cases cov <;> cases p <;> cases r47 <;> decide

theorem art35_3b_unknown_disadvantage_yields_openTexture (c : AdmissibilityCase)
    (hch : c.channel = .individualArt34)
    (hvalApp : c.applicationDate.isValid = true)
    (hvalExam : c.examinationDate.isValid = true)
    (hchron : c.examinationDate.lt c.applicationDate = false)
    (happ : isArt35_3bApplicable c = true)
    (hdis : c.sufferedSignificantDisadvantage = .unknown)
    (hresp : c.respectForHumanRightsRequiresMerits = .no)
    (hduly : c.dulyConsideredByDomesticTribunal = .yes) :
    (evalArt35_3b c).status = .undet ∧ (evalArt35_3b c).hasOpenTexture = true := by
  have hp14 : isProtocol14AdmissibilityConsistent c = true := by
    unfold isArt35_3bApplicable at happ
    unfold isProtocol14AdmissibilityConsistent
    cases hdecl : c.declaredAdmissibleBeforeProtocol14 <;> simp_all
  unfold evalArt35_3b
  rw [hch]
  simp [hvalApp, hvalExam, hchron, hp14, happ, hdis, hresp, hduly,
    Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.hasOpenTexture]

/-! #### Group 7: Rule 47 §§ 5.1 vs. 6 Decoupling, 2014 Cutoff & Connected Dung Reinstatement -/

theorem rule47_incomplete_without_exception_fails_both_bars :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2023, 2, 1⟩
      timeLimitStartDate := some ⟨2023, 2, 1⟩
      applicationDate := ⟨2023, 4, 1⟩
      examinationDate := ⟨2023, 9, 1⟩
      rule47Complete := .no
      rule47AdequateExplanation := .no
      rule47InterimMeasureRequest := .no
      rule47CourtDirectedOtherwise := .no
      rule47Section6bDiscretion := .no
    }
    (evalRule47ExaminationBar canonicalReading c).status = .viol ∧
    (evalRule47DateOfIntroduction canonicalReading c).status = .viol ∧
    (evalRule47Compliance canonicalReading c).status = .viol ∧
    (evalTimeLimit canonicalReading c).status = .viol ∧
    (evalAdmissibility canonicalReading c).status = .viol := by
  decide

/-- Independent Rule 47 check: even when `finalDecisionTakenDate = none` and
    `timeLimitStartDate = none`, a Rule 47 formal violation is NEVER dropped! -/
theorem rule47_violation_never_dropped_when_timeLimitStartDate_none :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := none
      timeLimitStartDate := none
      continuingSituation := .no
      applicationDate := ⟨2023, 4, 1⟩
      examinationDate := ⟨2023, 9, 1⟩
      rule47Complete := .no
      rule47AdequateExplanation := .no
      rule47InterimMeasureRequest := .no
      rule47CourtDirectedOtherwise := .no
      rule47Section6bDiscretion := .no
    }
    (evalRule47ExaminationBar canonicalReading c).status = .viol ∧
    (evalTimeLimit canonicalReading c).status = .viol ∧
    (evalAdmissibility canonicalReading c).status = .viol := by
  decide

/-- Rule 47 § 5.1 vs. § 6(a)-(b) decoupling: an adequate explanation under § 5.1(a) lifts
    the examination bar (`.sat`), while without § 6(b) Court discretion an incomplete form
    still fails § 6(a) time-limit interruption (`.viol`). -/
theorem rule47_5_1a_decoupled_from_6a_without_6b_discretion :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2023, 2, 1⟩
      timeLimitStartDate := some ⟨2023, 2, 1⟩
      applicationDate := ⟨2023, 4, 1⟩
      examinationDate := ⟨2023, 9, 1⟩
      rule47Complete := .no
      rule47AdequateExplanation := .yes
      rule47Section6bDiscretion := .no
    }
    (evalRule47ExaminationBar canonicalReading c).status = .sat ∧
    (evalRule47DateOfIntroduction canonicalReading c).status = .viol := by
  decide

/-- Rule 47 § 6(b) discretion: the Court may decide a different date of introduction
    (`rule47CourtDecidedDifferentIntroDate`), which governs both § 6 interruption and the
    Art. 35 § 1 deadline check. -/
theorem rule47_6b_court_decided_date_saves_timeliness :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2023, 2, 1⟩
      timeLimitStartDate := some ⟨2023, 2, 1⟩
      applicationDate := ⟨2023, 6, 15⟩
      examinationDate := ⟨2023, 9, 1⟩
      rule47Complete := .no
      rule47AdequateExplanation := .yes
      rule47CourtDecidedDifferentIntroDate := some ⟨2023, 5, 20⟩
    }
    (evalRule47ExaminationBar canonicalReading c).status = .sat ∧
    (evalRule47DateOfIntroduction canonicalReading c).status = .sat ∧
    (evalTimeLimit canonicalReading c).status = .sat ∧
    (evalAdmissibility canonicalReading c).status = .sat := by
  decide

/-- Temporal Rule 47 cutoff (`2014-01-01`): under `canonicalReading`, an incomplete form
    with substantive notice introduced BEFORE `2014-01-01` is `.sat`, whereas the same
    submission introduced ON OR AFTER `2014-01-01` without exceptions is `.viol`. -/
theorem rule47_pre_2014_flexible_vs_post_2014_strict :
    let cPre : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2013, 9, 1⟩
      timeLimitStartDate := some ⟨2013, 9, 1⟩
      applicationDate := ⟨2013, 12, 31⟩
      examinationDate := ⟨2014, 6, 1⟩
      rule47Complete := .no
      rule47SubstantiveNoticeGiven := .yes
    }
    let cPost : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2013, 9, 1⟩
      timeLimitStartDate := some ⟨2013, 9, 1⟩
      applicationDate := ⟨2014, 1, 1⟩
      examinationDate := ⟨2014, 6, 1⟩
      rule47Complete := .no
      rule47SubstantiveNoticeGiven := .yes
    }
    (evalRule47Compliance canonicalReading cPre).status = .sat ∧
    (evalTimeLimit canonicalReading cPre).status = .sat ∧
    (evalRule47Compliance canonicalReading cPost).status = .viol ∧
    (evalTimeLimit canonicalReading cPost).status = .viol := by
  decide

theorem rule47_reading_sensitivity :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2023, 2, 1⟩
      timeLimitStartDate := some ⟨2023, 2, 1⟩
      applicationDate := ⟨2023, 4, 1⟩
      examinationDate := ⟨2023, 9, 1⟩
      rule47Complete := .no
      rule47AdequateExplanation := .no
      rule47InterimMeasureRequest := .no
      rule47CourtDirectedOtherwise := .no
      rule47Section6bDiscretion := .no
      rule47SubstantiveNoticeGiven := .yes
    }
    let rFlex : AdmissibilityReading := { canonicalReading with rule47 := .flexibleSubstantiveNotice }
    (evalRule47Compliance canonicalReading c).status = .viol ∧
    (evalRule47Compliance rFlex c).status = .sat := by
  decide

/-- Pre-2014 flexible Rule 47 monotonicity: when `rule47SubstantiveNoticeGiven = .no` and
    `rule47Complete = .unknown`, neither § 5.1 nor § 6 may collapse to `.viol`; both yield
    `Verdict.mkMissing "Rule47:completeness_fact"` (`.undet`), since `rule47Complete = .yes`
    would yield `.sat`. -/
theorem rule47_pre_2014_unknown_completeness_no_notice_is_missingFact_not_viol :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2013, 9, 1⟩
      timeLimitStartDate := some ⟨2013, 9, 1⟩
      applicationDate := ⟨2013, 12, 31⟩
      examinationDate := ⟨2014, 6, 1⟩
      rule47Complete := .unknown
      rule47SubstantiveNoticeGiven := .no
    }
    evalRule47ExaminationBar canonicalReading c = Verdict.mkMissing "Rule47_5_1:completeness_fact" ∧
    evalRule47DateOfIntroduction canonicalReading c = Verdict.mkMissing "Rule47_6:completeness_fact" ∧
    (evalTimeLimit canonicalReading c).status = .undet ∧
    (evalAdmissibility canonicalReading c).status = .undet ∧
    (evalAdmissibility canonicalReading c).status ≠ .viol ∧
    (evalAdmissibility canonicalReading c).uncertain = [
      .missingFact "Rule47_5_1:completeness_fact",
      .missingFact "Rule47_6:completeness_fact"
    ] ∧
    (evalAdmissibility canonicalReading c).uncertain.eraseDups =
      (evalAdmissibility canonicalReading c).uncertain := by
  exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- Pre-2014 flexible Rule 47 distinct violation codes: when both `rule47Complete = .no`
    and `rule47SubstantiveNoticeGiven = .no`, `evalAdmissibility` emits distinct codes for
    § 5.1 examination and § 6 date of introduction with zero duplicate violation entries. -/
theorem rule47_pre_2014_no_notice_no_duplicate_violation_codes :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2013, 9, 1⟩
      timeLimitStartDate := some ⟨2013, 9, 1⟩
      applicationDate := ⟨2013, 12, 31⟩
      examinationDate := ⟨2014, 6, 1⟩
      rule47Complete := .no
      rule47SubstantiveNoticeGiven := .no
    }
    (evalAdmissibility canonicalReading c).status = .viol ∧
    (evalAdmissibility canonicalReading c).violations = [
      "Rule47_5_1:no_substantive_notice_for_examination",
      "Rule47_6:no_substantive_notice_for_date_of_introduction"
    ] ∧
    (evalAdmissibility canonicalReading c).violations.eraseDups =
      (evalAdmissibility canonicalReading c).violations := by
  decide

/-- Universal Dung grounded-extension semantic bridge connecting `computeGrounded` directly
    to `evalArt35_3b` across ALL determinate Art. 35 § 3(b) cases:
    `(evalArt35_3b c).status = .sat` iff `"admissible"` is `.accepted` in the case-derived
    Dung graph, and `(evalArt35_3b c).status = .viol` iff `"admissible"` is `.defeated`. -/
theorem art35_3b_grounded_bridge (c : AdmissibilityCase)
    (hvalApp : c.applicationDate.isValid = true)
    (hvalExam : c.examinationDate.isValid = true)
    (hchron : c.examinationDate.lt c.applicationDate = false)
    (hp14 : isProtocol14AdmissibilityConsistent c = true)
    (hdis : c.sufferedSignificantDisadvantage ≠ .unknown)
    (hresp : c.respectForHumanRightsRequiresMerits ≠ .unknown)
    (hduly : c.dulyConsideredByDomesticTribunal ≠ .unknown) :
    ((evalArt35_3b c).status = .sat ↔ evalArt35_3bGrounded c = .accepted) ∧
    ((evalArt35_3b c).status = .viol ↔ evalArt35_3bGrounded c = .defeated) := by
  unfold evalArt35_3b evalArt35_3bGrounded art35_3bArgumentationGraph
  cases hch : c.channel with
  | interStateArt33 =>
    simp [Verdict.mkSat]
    decide
  | individualArt34 =>
    simp only [hvalApp, hvalExam, hchron, hp14, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases happ : isArt35_3bApplicable c <;>
    cases hsg2 : isSafeguard2Active c.examinationDate <;>
    cases hd : c.sufferedSignificantDisadvantage <;>
    cases hr : c.respectForHumanRightsRequiresMerits <;>
    cases hdu : c.dulyConsideredByDomesticTribunal
    all_goals first
      | exact absurd hd hdis
      | exact absurd hr hresp
      | exact absurd hdu hduly
      | (simp [Verdict.mkSat, Verdict.mkViol]; decide)

/-- Concrete reinstatement theorem on `evalArt35_3b` and `evalArt35_3bGrounded`:
    - Safeguard 1 reinstates `"admissible"` both before and after Protocol No. 15.
    - Safeguard 2 reinstates `"admissible"` prior to `2021-08-01`, and disappears on
      `2021-08-01` (causing `"admissible"` to be `.defeated` and `evalArt35_3b` to be `.viol`). -/
theorem art35_3b_safeguard1_and_safeguard2_grounded_reinstatement :
    let cSg1 : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2022, 3, 1⟩
      timeLimitStartDate := some ⟨2022, 3, 1⟩
      applicationDate := ⟨2022, 6, 1⟩
      examinationDate := ⟨2023, 1, 15⟩
      sufferedSignificantDisadvantage := .no
      respectForHumanRightsRequiresMerits := .yes
      dulyConsideredByDomesticTribunal := .yes
    }
    let cSg2Pre : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2020, 12, 1⟩
      timeLimitStartDate := some ⟨2020, 12, 1⟩
      applicationDate := ⟨2021, 3, 1⟩
      examinationDate := ⟨2021, 7, 31⟩
      sufferedSignificantDisadvantage := .no
      respectForHumanRightsRequiresMerits := .no
      dulyConsideredByDomesticTribunal := .no
    }
    let cSg2Post : AdmissibilityCase := { cSg2Pre with examinationDate := ⟨2021, 8, 1⟩ }
    ((evalArt35_3b cSg1).status = .sat ∧ evalArt35_3bGrounded cSg1 = .accepted) ∧
    ((evalArt35_3b cSg2Pre).status = .sat ∧ evalArt35_3bGrounded cSg2Pre = .accepted) ∧
    ((evalArt35_3b cSg2Post).status = .viol ∧ evalArt35_3bGrounded cSg2Post = .defeated) := by
  decide

/-! #### Group 11: Per-Axis Reading Decisiveness (`covidExtension` vs Protocol No. 15 4-Month Regime) -/

/-- Bijection from canonical 4-bit `Reading4` coordinates (matching `atlas_16.json`
    axis ordering: `exhaustion`, `covidExtension`, `potentialVictim`, `rule47`) to
    `AdmissibilityReading`. -/
def readingOfBits (bits : Reading4) : AdmissibilityReading :=
  let (b0, b1, b2, b3) := bits
  { exhaustion := if b0 then .strictFormalist else .vuckovicFlexible
  , covidExtension := if b1 then .counterfactualWindowedTwoMonth else .cumulativeSaakashvili
  , potentialVictim := if b2 then .strictDirectHarmOnly else .zakharovSecretSurveillance
  , rule47 := if b3 then .flexibleSubstantiveNotice else .strictRule47Post2014
  }

/-- Universal Protocol No. 15 irrelevance theorem: whenever `regimeDate` is on or after
    the Protocol No. 15 Art. 8 § 3 four-month cutoff (`2022-02-01`), the 2020 COVID-19
    extension axis cannot alter `computeTimeLimitDeadline` under any pair of readings. -/
theorem covidExtension_irrelevant_in_four_month_regime
    (r1 r2 : AdmissibilityReading) (regimeDate startDate : SimpleDate)
    (hPostP15 : regimeDate.lt protocol15FourMonthCutoff = false) :
    computeTimeLimitDeadline r1 regimeDate startDate =
      computeTimeLimitDeadline r2 regimeDate startDate := by
  unfold computeTimeLimitDeadline regimeMonthsForDecision
  simp [hPostP15]

/-- Exact 4-axis decisiveness corollary in the Protocol No. 15 four-month regime:
    flipping the `covidExtension` axis (`.a1`) changes `computeTimeLimitDeadline` on
    `0/16` readings for every post-`2022-02-01` `regimeDate` and every `startDate`. -/
theorem covid_axis_decisive_count_zero_in_four_month_regime
    (regimeDate startDate : SimpleDate)
    (hPostP15 : regimeDate.lt protocol15FourMonthCutoff = false) :
    axisDecisiveCount
      (fun bits => computeTimeLimitDeadline (readingOfBits bits) regimeDate startDate)
      .a1 = 0 := by
  rw [axisDecisiveCount_zero_iff_invariant]
  intro bits
  exact covidExtension_irrelevant_in_four_month_regime
    (readingOfBits (flipAxis4 .a1 bits)) (readingOfBits bits) regimeDate startDate hPostP15

/-- Exact 4-axis decisiveness quantification in the 2020 COVID-19 six-month window:
    for both *Kryuk v. Ukraine* (`2020-04-23`) and *Saakashvili v. Georgia* (`2019-11-01`),
    flipping `covidExtension` (`.a1`) changes `computeTimeLimitDeadline` on `16/16` readings,
    while the other three axes (`exhaustion`, `potentialVictim`, `rule47`) change `0/16`. -/
theorem covidExtension_diverges_all_16_readings_in_covid_window :
    axisDecisiveProfile
      (fun bits => computeTimeLimitDeadline (readingOfBits bits) ⟨2020, 4, 23⟩ ⟨2020, 4, 23⟩) =
      [(.a0, 0), (.a1, 16), (.a2, 0), (.a3, 0)] ∧
    axisDecisiveProfile
      (fun bits => computeTimeLimitDeadline (readingOfBits bits) ⟨2019, 11, 1⟩ ⟨2019, 11, 1⟩) =
      [(.a0, 0), (.a1, 16), (.a2, 0), (.a3, 0)] := by
  decide

/-- Universal admissibility invariance theorem: even when `computeTimeLimitDeadline`
    differs across `covidExtension` readings, if `effectiveIntroDate c` falls on or
    before BOTH deadline readings (and `r1.rule47 = r2.rule47`), `evalTimeLimit`
    produces the exact same verdict under `r1` and `r2`. -/
theorem covidExtension_irrelevant_when_intro_within_both_deadlines
    (c : AdmissibilityCase) (takenDate : SimpleDate) (r1 r2 : AdmissibilityReading)
    (hTaken : c.finalDecisionTakenDate = some takenDate)
    (hR47 : r1.rule47 = r2.rule47)
    (hIn1 : (effectiveIntroDate c).le
      (computeTimeLimitDeadline r1 takenDate (c.timeLimitStartDate.getD takenDate)) = true)
    (hIn2 : (effectiveIntroDate c).le
      (computeTimeLimitDeadline r2 takenDate (c.timeLimitStartDate.getD takenDate)) = true) :
    evalTimeLimit r1 c = evalTimeLimit r2 c := by
  have hIntroEq : evalRule47DateOfIntroduction r1 c = evalRule47DateOfIntroduction r2 c := by
    unfold evalRule47DateOfIntroduction isStrictRule47Active
    simp [hR47]
  unfold evalTimeLimit
  rw [hIntroEq, hTaken]
  simp only [hIn1, hIn2]

/-- Companion universal theorem: if `effectiveIntroDate c` falls strictly after BOTH
    deadline readings (and `r1.rule47 = r2.rule47`), `evalTimeLimit` likewise yields
    the exact same verdict under `r1` and `r2`. -/
theorem covidExtension_irrelevant_when_intro_after_both_deadlines
    (c : AdmissibilityCase) (takenDate : SimpleDate) (r1 r2 : AdmissibilityReading)
    (hTaken : c.finalDecisionTakenDate = some takenDate)
    (hR47 : r1.rule47 = r2.rule47)
    (hOut1 : (effectiveIntroDate c).le
      (computeTimeLimitDeadline r1 takenDate (c.timeLimitStartDate.getD takenDate)) = false)
    (hOut2 : (effectiveIntroDate c).le
      (computeTimeLimitDeadline r2 takenDate (c.timeLimitStartDate.getD takenDate)) = false) :
    evalTimeLimit r1 c = evalTimeLimit r2 c := by
  have hIntroEq : evalRule47DateOfIntroduction r1 c = evalRule47DateOfIntroduction r2 c := by
    unfold evalRule47DateOfIntroduction isStrictRule47Active
    simp [hR47]
  unfold evalTimeLimit
  rw [hIntroEq, hTaken]
  simp only [hOut1, hOut2]

/-! #### Group 12: Multi-Ground Inadmissibility Completeness, Order Invariance & Partial-Cure Persistence -/

/-- The eight independent admissibility gate verdicts evaluated for case `c` under reading `r`. -/
def admissibilityComponents (r : AdmissibilityReading) (c : AdmissibilityCase) : List Verdict :=
  [
    evalChronology c,
    evalArt34Standing r c,
    evalExhaustion r c,
    evalRule47ExaminationBar r c,
    evalTimeLimit r c,
    evalArt35_2 c,
    evalArt35_3a c,
    evalArt35_3b c
  ]

/-- Named admissibility ground audit listing every ground that produced one or more
    inadmissibility violations (never stops at the first failing ground). -/
def collectAdmissibilityViolationGrounds (r : AdmissibilityReading) (c : AdmissibilityCase) :
    List (String × List String) :=
  let pairs : List (String × Verdict) := [
    ("chronology", evalChronology c),
    ("art34_standing", evalArt34Standing r c),
    ("art35_1_exhaustion", evalExhaustion r c),
    ("rule47_examination_bar", evalRule47ExaminationBar r c),
    ("art35_1_time_limit", evalTimeLimit r c),
    ("art35_2_anonymous_or_duplicate", evalArt35_2 c),
    ("art35_3a_incompatible_or_abuse", evalArt35_3a c),
    ("art35_3b_significant_disadvantage", evalArt35_3b c)
  ]
  pairs.filterMap (fun (name, v) =>
    if v.violations.isEmpty then none else some (name, v.violations))

private theorem allOf_violations_mem_iff (vs : List Verdict) (code : String) :
    code ∈ (Verdict.allOf vs).violations ↔ ∃ v ∈ vs, code ∈ v.violations := by
  induction vs with
  | nil =>
    simp [Verdict.allOf, Verdict.mkSat]
  | cons v rest ih =>
    cases rest with
    | nil =>
      simp [Verdict.allOf]
    | cons w ws =>
      simp only [Verdict.allOf, Verdict.and, List.mem_append]
      constructor
      · intro h
        rcases h with hv | hrest
        · exact ⟨v, List.mem_cons_self .., hv⟩
        · rcases ih.mp hrest with ⟨u, huMem, huCode⟩
          exact ⟨u, List.mem_cons_of_mem _ huMem, huCode⟩
      · rintro ⟨u, huMem, huCode⟩
        rcases List.mem_cons.mp huMem with rfl | hrest
        · exact Or.inl huCode
        · exact Or.inr (ih.mpr ⟨u, hrest, huCode⟩)

/-- **Universal Multi-Ground Completeness Theorem**:
    `evalAdmissibility` NEVER short-circuits on the first failing gate. Every violation code
    produced by ANY of the eight admissibility gates is preserved in `(evalAdmissibility r c).violations`. -/
theorem evalAdmissibility_preserves_all_component_violations
    (r : AdmissibilityReading) (c : AdmissibilityCase) (code : String) :
    code ∈ (evalAdmissibility r c).violations ↔
      ∃ v ∈ admissibilityComponents r c, code ∈ v.violations := by
  simpa [evalAdmissibility, admissibilityComponents] using
    allOf_violations_mem_iff (admissibilityComponents r c) code

/-- **Universal Dual-Ground Visibility Theorem**:
    Whenever two independent admissibility gates `v1, v2 ∈ admissibilityComponents r c` produce
    violations `code1 ∈ v1.violations` and `code2 ∈ v2.violations`, BOTH violation codes appear
    simultaneously in `(evalAdmissibility r c).violations`, and `evalAdmissibility` never returns `.sat`. -/
theorem evalAdmissibility_dual_ground_both_visible
    (r : AdmissibilityReading) (c : AdmissibilityCase)
    (v1 v2 : Verdict) (code1 code2 : String)
    (hv1 : v1 ∈ admissibilityComponents r c) (hv2 : v2 ∈ admissibilityComponents r c)
    (hc1 : code1 ∈ v1.violations) (hc2 : code2 ∈ v2.violations) :
    code1 ∈ (evalAdmissibility r c).violations ∧
    code2 ∈ (evalAdmissibility r c).violations ∧
    (evalAdmissibility r c).status ≠ .sat := by
  have h1 : code1 ∈ (evalAdmissibility r c).violations :=
    (evalAdmissibility_preserves_all_component_violations r c code1).mpr ⟨v1, hv1, hc1⟩
  have h2 : code2 ∈ (evalAdmissibility r c).violations :=
    (evalAdmissibility_preserves_all_component_violations r c code2).mpr ⟨v2, hv2, hc2⟩
  refine ⟨h1, h2, ?_⟩
  intro hSat
  have hWf := (evalAdmissibility r c).wf
  rw [hSat] at hWf
  have hNil : (evalAdmissibility r c).violations = [] := hWf.1
  rw [hNil] at h1
  exact nomatch h1

/-- **Universal Gate-Order Invariance Theorem**:
    Reordering the admissibility gates (`vs1` vs any permutation/reordering `vs2` containing the
    exact same verdicts) preserves the exact set of reported inadmissibility violation codes. -/
theorem allOf_violations_order_invariant (vs1 vs2 : List Verdict)
    (hSame : ∀ v, v ∈ vs1 ↔ v ∈ vs2) (code : String) :
    code ∈ (Verdict.allOf vs1).violations ↔ code ∈ (Verdict.allOf vs2).violations := by
  rw [allOf_violations_mem_iff, allOf_violations_mem_iff]
  constructor
  · rintro ⟨v, hv, hc⟩; exact ⟨v, (hSame v).mp hv, hc⟩
  · rintro ⟨v, hv, hc⟩; exact ⟨v, (hSame v).mpr hv, hc⟩

/-- **Universal Partial-Cure Persistence Theorem**:
    If a case fails two independent admissibility gates (e.g. non-exhaustion and time-limit, or
    Art. 35 § 2 anonymity and time-limit) and a remedial update `c'` cures one gate while leaving
    another gate `vRem ∈ admissibilityComponents r c'` with violation `codeRem ∈ vRem.violations`,
    `evalAdmissibility r c'` still reports `codeRem` and never becomes `.sat`. -/
theorem evalAdmissibility_partial_cure_retains_remaining_violation
    (r : AdmissibilityReading) (c' : AdmissibilityCase)
    (vRem : Verdict) (codeRem : String)
    (hMem : vRem ∈ admissibilityComponents r c')
    (hCode : codeRem ∈ vRem.violations) :
    codeRem ∈ (evalAdmissibility r c').violations ∧
    (evalAdmissibility r c').status ≠ .sat := by
  have hIn : codeRem ∈ (evalAdmissibility r c').violations :=
    (evalAdmissibility_preserves_all_component_violations r c' codeRem).mpr ⟨vRem, hMem, hCode⟩
  refine ⟨hIn, ?_⟩
  intro hSat
  have hWf := (evalAdmissibility r c').wf
  rw [hSat] at hWf
  have hNil : (evalAdmissibility r c').violations = [] := hWf.1
  rw [hNil] at hIn
  exact nomatch hIn

/-- Witness confirming dual-ground visibility, order invariance, and partial-cure persistence on
    an Art. 35 § 2(a) anonymous + Art. 35 § 1 time-barred application:
    1. Both grounds appear in `(evalAdmissibility r_orthodox cDual).violations` and in
       `collectAdmissibilityViolationGrounds`;
    2. Curing anonymity (`isAnonymous := .no`) keeps the time-limit violation visible and `.viol`. -/
theorem witness_dual_ground_admissibility_and_partial_cure :
    let cDual : AdmissibilityCase := {
      isAnonymousToCourt := .yes
      finalDecisionTakenDate := some ⟨2025, 1, 10⟩
      timeLimitStartDate := some ⟨2025, 1, 10⟩
      applicationDate := ⟨2025, 6, 1⟩
      examinationDate := ⟨2025, 7, 1⟩
    }
    let cCuredAnon : AdmissibilityCase := { cDual with isAnonymousToCourt := .no }
    let vDual := evalAdmissibility canonicalReading cDual
    let vCured := evalAdmissibility canonicalReading cCuredAnon
    vDual.status = .viol ∧
    (collectAdmissibilityViolationGrounds canonicalReading cDual).length = 2 ∧
    "Art.35§2(a):anonymous_application" ∈ vDual.violations ∧
    "Art.35§1:time_limit_expired" ∈ vDual.violations ∧
    vCured.status = .viol ∧
    "Art.35§2(a):anonymous_application" ∉ vCured.violations ∧
    "Art.35§1:time_limit_expired" ∈ vCured.violations := by
  decide

end Echr.Reasoning.AdmissibilityDefeasible

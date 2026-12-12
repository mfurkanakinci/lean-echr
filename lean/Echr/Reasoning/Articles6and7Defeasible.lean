/-
  Echr/Reasoning/Articles6and7Defeasible.lean
  Defeasible legal reasoning formalization of Articles 6 and 7 of the European
  Convention on Human Rights (Right to a fair trial; No punishment without law),
  together with the non-derogability guarantee of Article 15 § 2 (Lean 4).

  Verified treaty text basis (`data/corpus/convention_eng.txt`):
    - Article 6 § 1: civil rights & obligations (autonomous "civil" character) /
      criminal charge applicability gate; fair and public hearing within a reasonable
      time by an independent and impartial tribunal established by law; public
      pronouncement of judgment and exhaustive closed list of press/public exclusion
      grounds; privilege against self-incrimination and right to silence (*Saunders*).
    - Article 6 § 2: presumption of innocence until proved guilty according to law,
      including linked post-acquittal / discontinued-proceedings protection (*Allen*).
    - Article 6 § 3(a)-(e): minimum criminal defence rights (prompt detailed
      information in understood language; adequate time and facilities; legal
      assistance / choice / free legal aid; witness examination; free interpreter).
    - Article 7 § 1: nullum crimen sine lege (accessible & foreseeable national or
      international law at commission, strictly barring retroactive analogy *in malam
      partem*) and nulla poena sine lege (no heavier maximum penalty and no higher
      statutory minimum creating a real risk of a harsher sentence — *Maktouf and
      Damjanović* [GC]; implicit *lex mitior* under *Scoppola (no. 2)* [GC]).
    - Article 7 § 2: contextual clarification confirming that Art. 7 § 1 already covers
      acts criminal at the time under the general principles of law recognised by
      civilised nations (*Kononov* [GC], *Vasiliauskas* [GC]); never a general
      exception overriding Art. 7 § 1.
    - Article 15 § 2: strict non-derogability of Article 7 even in time of war or
      other public emergency threatening the life of the nation.

  Grand Chamber doctrinal anchors formalized:
    - *Engel and Others v. the Netherlands* (1976, § 85) & *Jussila v. Finland* [GC] (2006, § 31)
    - *Ferrazzini v. Italy* [GC] (2001) & *Maaouia v. France* [GC] (2000)
    - *Vilho Eskelinen and Others v. Finland* [GC] (2007, § 62) & *Grzęda v. Poland* [GC] (2022, § 292)
    - *Golder v. the United Kingdom* (1975) & *Zubac v. Croatia* [GC] (2018)
    - *Micallef v. Malta* [GC] (2009)
    - *Guðmundur Andri Ástráðsson v. Iceland* [GC] (2020, §§ 243-252)
    - *Gäfgen v. Germany* [GC] (2010, §§ 166-178)
    - *Saunders v. the United Kingdom* [GC] (1996, §§ 68-76) & *Allen v. the United Kingdom* [GC] (2013)
    - *Salduz v. Turkey* [GC] (2008), *Ibrahim and Others v. the UK* [GC] (2016),
      *Beuze v. Belgium* [GC] (2018)
    - *Al-Khawaja and Tahery v. the UK* [GC] (2011) & *Schatschaschwili v. Germany* [GC] (2015)
    - *S.W. v. the United Kingdom* (1995), *Scoppola v. Italy (no. 2)* [GC] (2009),
      *Maktouf and Damjanović v. Bosnia and Herzegovina* [GC] (2013),
      *Del Río Prada v. Spain* [GC] (2013), *Kononov v. Latvia* [GC] (2010),
      *Vasiliauskas v. Lithuania* [GC] (2015)

  Design principles:
    - Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
    - Explicit separation of factual gaps (`missingFact`) from evaluative Strasbourg
      open texture (`reasonableTimeArt6`, `overallFairnessArt6`,
      `proportionalityStrictoSensu`, `qualityOfLawForeseeability`, and targeted custom tags).
    - Safe `.unknown` / `Option` defaults and explicit contradictory-input guards so
      omitted or inconsistent inputs never silently collapse to `.sat` or `.viol`.
    - 16-reading interpretive coordinate space (`Articles6and7Reading`, 4 orthogonal axes)
      distinguishing reading-invariant Convention cores from documented doctrinal shifts.
-/

import Echr.Core.Date
import Echr.Core.Verdict
import Echr.Core.Defeasible
import Echr.Core.Corpus

namespace Echr.Reasoning.Articles6and7Defeasible

open Echr.Core.Date
open Echr.Core.Verdict
open Echr.Core.Defeasible
open Echr.Core.Corpus

/-! ### 1. 16-Reading Interpretive Coordinate Space (`Articles6and7Reading`) -/

/-- Interpretive coordinate for *lex mitior* under Art. 7 § 1.
    - `scoppolaCanonical`: post-2009 Grand Chamber canon (*Scoppola v. Italy (no. 2)* [GC],
      §§ 105-109): Art. 7 § 1 implicitly guarantees retrospective application of a milder
      criminal law enacted between commission of the offence and final judgment.
    - `historicalPre2009Textual`: pre-2009 textual reading (*X v. Germany*, no. 7900/77):
      Art. 7 § 1 sentence 2 bars only imposing a penalty heavier than applicable at
      commission, without requiring retroactive application of a later milder law. -/
inductive LexMitiorReading where
  | scoppolaCanonical
  | historicalPre2009Textual
  deriving DecidableEq, Repr

/-- Interpretive coordinate for Art. 6 § 1 "tribunal established by law".
    - `astradssonThreeStep`: canonical *Guðmundur Andri Ástráðsson v. Iceland* [GC]
      (§§ 243-252) three-step threshold test: (1) manifest breach of domestic law,
      (2) breach pertains to a fundamental rule of judicial appointment, and
      (3) absence of effective domestic court review and redress of the Convention issue
      (together with the § 245 object-and-purpose safeguard even without manifest breach).
    - `strictFormalAppointment`: stricter formal-legality reading under which any
      manifest breach of domestic judicial-appointment law without effective domestic
      redress violates "tribunal established by law", even if Step 2 gravity is contested. -/
inductive AstradssonThresholdReading where
  | astradssonThreeStep
  | strictFormalAppointment
  deriving DecidableEq, Repr

/-- Interpretive coordinate for restrictions on access to a lawyer during custody
    under Art. 6 §§ 1 and 3(c).
    - `ibrahimBeuzeTwoStage`: canonical *Ibrahim and Others v. the UK* [GC] (§§ 257-265)
      and *Beuze v. Belgium* [GC] (§§ 144-150) two-stage test: absence of compelling
      reasons does not per se violate Art. 6 (unless irretrievable prejudice or Art. 3
      ill-treatment occurred), but triggers very strict scrutiny of overall fairness.
    - `salduzStrictPerSe`: strict *Salduz* / *Dayanan* reading treating an unjustified
      restriction on lawyer access without compelling reasons as a per se violation. -/
inductive SalduzIbrahimReading where
  | ibrahimBeuzeTwoStage
  | salduzStrictPerSe
  deriving DecidableEq, Repr

/-- Interpretive coordinate for the *Engel* criminal-charge classification test
    under Art. 6 § 1.
    - `jussilaAlternativeOrCumulative`: canonical *Engel* / *Jussila v. Finland* [GC]
      (§ 31) reading: Criteria 2 and 3 are alternative, and a cumulative approach applies
      where separate analysis of each criterion does not yield a clear conclusion, subject
      to an evaluative cumulative-weight assessment (`art6_engel_cumulative_assessment`).
    - `strictAlternativeOnly`: narrow reading requiring Criterion 1, Criterion 2, or
      Criterion 3 to be independently satisfied without cumulative aggregation of
      borderline indicators. -/
inductive EngelCumulativeReading where
  | jussilaAlternativeOrCumulative
  | strictAlternativeOnly
  deriving DecidableEq, Repr

/-- Four-axis (`2^4 = 16`) interpretive coordinate space for Articles 6 and 7 ECHR. -/
structure Articles6and7Reading where
  lexMitior     : LexMitiorReading
  astradsson    : AstradssonThresholdReading
  salduzIbrahim : SalduzIbrahimReading
  engelMode     : EngelCumulativeReading
  deriving DecidableEq, Repr

/-- Canonical current Grand Chamber reading across all four doctrinal axes. -/
def r_canonical : Articles6and7Reading :=
  { lexMitior     := .scoppolaCanonical
    astradsson    := .astradssonThreeStep
    salduzIbrahim := .ibrahimBeuzeTwoStage
    engelMode     := .jussilaAlternativeOrCumulative }

/-- Historical pre-*Scoppola* textual reading on *lex mitior* (otherwise canonical). -/
def r_preScoppolaTextual : Articles6and7Reading :=
  { r_canonical with lexMitior := .historicalPre2009Textual }

/-- Strict *Salduz* per se lawyer-access reading (otherwise canonical). -/
def r_salduzStrict : Articles6and7Reading :=
  { r_canonical with salduzIbrahim := .salduzStrictPerSe }

/-- Strict formal judicial-appointment reading (otherwise canonical). -/
def r_strictFormalTribunal : Articles6and7Reading :=
  { r_canonical with astradsson := .strictFormalAppointment }

/-- Strict alternative-only *Engel* reading (otherwise canonical). -/
def r_engelStrictAlternative : Articles6and7Reading :=
  { r_canonical with engelMode := .strictAlternativeOnly }

/-- Complete enumeration of all 16 points in the `Articles6and7Reading` coordinate space. -/
def allReadings : List Articles6and7Reading :=
  let lms : List LexMitiorReading := [.scoppolaCanonical, .historicalPre2009Textual]
  let asts : List AstradssonThresholdReading := [.astradssonThreeStep, .strictFormalAppointment]
  let sis : List SalduzIbrahimReading := [.ibrahimBeuzeTwoStage, .salduzStrictPerSe]
  let engs : List EngelCumulativeReading := [.jussilaAlternativeOrCumulative, .strictAlternativeOnly]
  lms.flatMap fun lm =>
    asts.flatMap fun ast =>
      sis.flatMap fun si =>
        engs.map fun eng =>
          { lexMitior := lm, astradsson := ast, salduzIbrahim := si, engelMode := eng }

/-! ### 2. Article 6 § 1 Applicability Gate (Civil Limb & Criminal Limb) -/

/-- Input for the Art. 6 § 1 civil-limb applicability gate, incorporating:
    - the autonomous "civil" character requirement (*Ferrazzini* [GC], *Maaouia* [GC]); and
    - the *Vilho Eskelinen* [GC] (§ 62) / *Grzęda v. Poland* [GC] (§ 292) two-condition
      exclusion for disputes involving civil servants (express OR clear implicit statutory
      exclusion + objective justification in the State's interest). -/
structure Art6CivilLimbInput where
  /-- Is there a right recognised, at least on arguable grounds, under domestic law? -/
  arguableRightInDomesticLaw                   : TriBool
  /-- Is there a genuine and serious dispute (*contestation*) over that right? -/
  genuineAndSeriousDispute                     : TriBool
  /-- Is the outcome of the proceedings directly decisive for the right in question? -/
  outcomeDirectlyDecisive                      : TriBool
  /-- Does the right possess a "civil" character under the Court's autonomous Convention
      concept (excluding e.g. ordinary tax assessments under *Ferrazzini* [GC] and purely
      public-law entry/stay/deportation disputes under *Maaouia* [GC])? -/
  rightHasAutonomousCivilCharacter             : TriBool
  /-- Does the dispute concern a civil servant / public-sector employment relationship? -/
  isCivilServantDispute                        : Bool := false
  /-- *Vilho Eskelinen* Condition 1 (as clarified in *Grzęda v. Poland* [GC], § 292):
      did domestic law expressly OR by clear implication exclude access to a court
      for the post or category of staff in question? -/
  domesticLawExcludesCourtAccess               : TriBool := .unknown
  /-- *Vilho Eskelinen* Condition 2: is that exclusion justified on objective grounds
      in the State's interest (exercise of sovereign power / special bond of trust)? -/
  exclusionObjectivelyJustifiedInStateInterest : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Evaluate Art. 6 § 1 civil-limb applicability.
    Requires an arguable domestic right, a genuine and serious dispute, directly decisive
    outcome, and autonomous "civil" character. Under *Vilho Eskelinen* [GC] (§ 62) and
    *Grzęda* [GC] (§ 292), civil-servant disputes fall within Art. 6 § 1 unless the State
    establishes BOTH (1) express or clear implicit statutory exclusion of court access AND
    (2) objective justification in the State's interest. -/
def evalArt6CivilLimb (inp : Art6CivilLimbInput) : RuleApplicability :=
  match inp.arguableRightInDomesticLaw, inp.genuineAndSeriousDispute,
        inp.outcomeDirectlyDecisive, inp.rightHasAutonomousCivilCharacter with
  | .no, _, _, _ => .inapplicablePrereq "Art.6§1:no_arguable_domestic_right"
  | _, .no, _, _ => .inapplicablePrereq "Art.6§1:no_genuine_and_serious_dispute"
  | _, _, .no, _ => .inapplicablePrereq "Art.6§1:outcome_not_directly_decisive"
  | _, _, _, .no => .inapplicablePrereq "Art.6§1:right_lacks_autonomous_civil_character"
  | .unknown, _, _, _ => .undetermined (.missingFact "Art.6§1:arguable_domestic_right_fact") []
  | .yes, .unknown, _, _ => .undetermined (.missingFact "Art.6§1:genuine_serious_dispute_fact") []
  | .yes, .yes, .unknown, _ => .undetermined (.missingFact "Art.6§1:outcome_decisiveness_fact") []
  | .yes, .yes, .yes, .unknown =>
    .undetermined (.openTexture (.custom "art6_autonomous_civil_character")) []
  | .yes, .yes, .yes, .yes =>
    if !inp.isCivilServantDispute then
      .applicable
    else
      match inp.domesticLawExcludesCourtAccess, inp.exclusionObjectivelyJustifiedInStateInterest with
      | .no, _ => .applicable
      | _, .no => .applicable
      | .yes, .yes => .defeatedByException "Art.6§1:vilho_eskelinen_civil_servant_exclusion"
      | .unknown, .yes =>
        .undetermined (.missingFact "Art.6§1:eskelinen_statutory_exclusion_fact") []
      | .unknown, .unknown =>
        .undetermined (.missingFact "Art.6§1:eskelinen_statutory_exclusion_fact")
          [.openTexture (.custom "vilho_eskelinen_objective_state_interest")]
      | .yes, .unknown =>
        .undetermined (.openTexture (.custom "vilho_eskelinen_objective_state_interest")) []

/-- Input for the autonomous Art. 6 § 1 criminal-limb classification under the
    *Engel and Others v. the Netherlands* (§§ 82-85) and *Jussila v. Finland* [GC]
    (§ 31) criteria. -/
structure Art6CriminalLimbInput where
  /-- *Engel* Criterion 1: classified as criminal under domestic law (sufficient alone). -/
  domesticClassificationCriminal           : TriBool
  /-- *Engel* Criterion 2a: legal rule of general application (directed to all citizens,
      not merely a closed disciplinary group). -/
  ruleOfGeneralApplication                 : TriBool
  /-- *Engel* Criterion 2b: sanction pursues a punitive and deterrent purpose rather than
      purely pecuniary compensation for damage. -/
  punitiveAndDeterrentPurpose              : TriBool
  /-- *Engel* Criterion 3: degree of severity of the maximum potential penalty the person
      concerned risks incurring (e.g., months in a disciplinary unit for Dona and Schul
      in *Engel* § 85, as contrasted with applicant Engel's 2 days' strict arrest). -/
  potentialPenaltySevere                   : TriBool
  /-- *Jussila* [GC] § 31 cumulative indicator (Criterion 2 borderline punitive nature). -/
  borderlineNatureIndicator                : TriBool := .no
  /-- *Jussila* [GC] § 31 cumulative indicator (Criterion 3 borderline sanction severity). -/
  borderlineSeverityIndicator              : TriBool := .no
  /-- *Jussila* [GC] § 31 evaluative cumulative threshold: when Criteria 2 and 3 are each
      borderline without any single criterion being independently decisive, does their
      cumulative weight reach the autonomous "criminal charge" threshold?
      Defaults to `.unknown` (evaluative open texture, never auto-flips to `.yes`). -/
  cumulativeWeightReachesCriminalThreshold : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Evaluate Art. 6 § 1 criminal-limb applicability under *Engel* and *Jussila* [GC].
    - Criterion 1 = `.yes` -> `.applicable` immediately.
    - Criterion 2 (`ruleOfGeneralApplication.and punitiveAndDeterrentPurpose`) = `.yes` -> `.applicable`.
    - Criterion 3 (`potentialPenaltySevere`) = `.yes` -> `.applicable`.
    - Under `.jussilaAlternativeOrCumulative`, when Criteria 2 and 3 are each borderline
      (`borderlineNatureIndicator.and borderlineSeverityIndicator = .yes`), applicability
      depends on the evaluative `cumulativeWeightReachesCriminalThreshold` (yielding
      `.openTexture (.custom "art6_engel_cumulative_assessment")` when `.unknown`). -/
def evalArt6CriminalLimb (r : Articles6and7Reading) (inp : Art6CriminalLimbInput) : RuleApplicability :=
  let crit1 := inp.domesticClassificationCriminal
  let crit2 := inp.ruleOfGeneralApplication.and inp.punitiveAndDeterrentPurpose
  let crit3 := inp.potentialPenaltySevere
  let individual := (crit1.or crit2).or crit3
  match individual with
  | .yes => .applicable
  | .no =>
    match r.engelMode with
    | .strictAlternativeOnly =>
      .inapplicablePrereq "Art.6§1:not_criminal_charge_under_engel"
    | .jussilaAlternativeOrCumulative =>
      match inp.borderlineNatureIndicator.and inp.borderlineSeverityIndicator with
      | .no => .inapplicablePrereq "Art.6§1:not_criminal_charge_under_engel"
      | .unknown => .undetermined (.missingFact "Art.6§1:engel_borderline_indicators_fact") []
      | .yes =>
        match inp.cumulativeWeightReachesCriminalThreshold with
        | .yes => .applicable
        | .no => .inapplicablePrereq "Art.6§1:not_criminal_charge_under_engel"
        | .unknown =>
          .undetermined (.openTexture (.custom "art6_engel_cumulative_assessment")) []
  | .unknown =>
    match r.engelMode with
    | .strictAlternativeOnly =>
      .undetermined (.missingFact "Art.6§1:engel_criteria_fact") []
    | .jussilaAlternativeOrCumulative =>
      match inp.borderlineNatureIndicator.and inp.borderlineSeverityIndicator with
      | .no => .undetermined (.missingFact "Art.6§1:engel_criteria_fact") []
      | .unknown =>
        .undetermined (.missingFact "Art.6§1:engel_criteria_fact")
          [.missingFact "Art.6§1:engel_borderline_indicators_fact"]
      | .yes =>
        match inp.cumulativeWeightReachesCriminalThreshold with
        | .yes => .applicable
        | .no => .undetermined (.missingFact "Art.6§1:engel_criteria_fact") []
        | .unknown =>
          .undetermined (.missingFact "Art.6§1:engel_criteria_fact")
            [.openTexture (.custom "art6_engel_cumulative_assessment")]

/-- Applicability outcome classifying which Art. 6 limbs are engaged, explicitly preserving
    uncertainty when one limb is confirmed and the other remains undetermined. -/
inductive Art6EngagedLimb where
  | criminalOnly
  | civilOnly
  | bothLimbs
  | civilConfirmedCriminalUncertain (head : UncertaintyItem) (tail : List UncertaintyItem)
  | criminalConfirmedCivilUncertain (head : UncertaintyItem) (tail : List UncertaintyItem)
  | inapplicable
  | undetermined (head : UncertaintyItem) (tail : List UncertaintyItem)
  deriving DecidableEq, Repr

/-- Combine civil-limb and criminal-limb applicability gates into a single Art. 6 limb gate.
    - Never collapses `(.applicable, .undetermined h t)` into `.civilOnly`.
    - When both limbs are `.undetermined`, accumulates BOTH uncertainty lists. -/
def classifyArt6Limb (civilApp crimApp : RuleApplicability) : Art6EngagedLimb :=
  match civilApp, crimApp with
  | .applicable, .applicable => .bothLimbs
  | .applicable, .undetermined h t => .civilConfirmedCriminalUncertain h t
  | .applicable, _ => .civilOnly
  | .undetermined h t, .applicable => .criminalConfirmedCivilUncertain h t
  | _, .applicable => .criminalOnly
  | .undetermined h1 t1, .undetermined h2 t2 => .undetermined h1 (t1 ++ h2 :: t2)
  | .undetermined h t, _ => .undetermined h t
  | _, .undetermined h t => .undetermined h t
  | _, _ => .inapplicable

/-! ### 3. Article 6 § 1 Institutional & Procedural Guarantees -/

/-- Input for Art. 6 § 1 "tribunal established by law" under the
    *Guðmundur Andri Ástráðsson v. Iceland* [GC] (§§ 243-252) framework, including the
    § 245 safeguard against appointments seemingly compliant with domestic law yet
    incompatible with the object and purpose of Art. 6 § 1. -/
structure TribunalEstablishedByLawInput where
  /-- Does the tribunal itself have a statutory legal basis in domestic law? -/
  statutoryLegalBasisExists          : TriBool := .unknown
  /-- *Ástráðsson* Step 1: was there a manifest breach of domestic law in the
      appointment or composition of the tribunal? -/
  manifestBreachOfDomesticLaw        : TriBool
  /-- *Ástráðsson* [GC] § 245 safeguard: even where domestic law appears formally
      complied with, is the appointment/composition compatible with the object and
      purpose of Art. 6 § 1 "tribunal established by law"? -/
  compatibleWithObjectAndPurposeArt6 : TriBool := .unknown
  /-- *Ástráðsson* Step 2: did the breach pertain to a fundamental rule of the
      procedure for appointing judges (affecting independence and public confidence)? -/
  breachPertainsToFundamentalRule    : TriBool := .unknown
  /-- *Ástráðsson* Step 3: did domestic courts effectively review and redress the
      Convention-relevant consequences of the appointment breach? -/
  effectiveDomesticReviewAndRedress  : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Evaluate Art. 6 § 1 "tribunal established by law" (*Ástráðsson* [GC], §§ 243-252). -/
def evalArt6TribunalEstablishedByLaw (r : Articles6and7Reading)
    (inp : TribunalEstablishedByLawInput) : Verdict :=
  match inp.statutoryLegalBasisExists with
  | .no => Verdict.mkViol "Art.6§1:tribunal_lacks_statutory_legal_basis"
  | .unknown => Verdict.mkMissing "Art.6§1:tribunal_statutory_basis_fact"
  | .yes =>
    let vObjPurpose :=
      Verdict.requireEvaluative inp.compatibleWithObjectAndPurposeArt6
        "Art.6§1:tribunal_incompatible_with_object_and_purpose_astradsson_245"
        (.custom "astradsson_245_object_and_purpose_compatibility")
    let vManifest :=
      match inp.manifestBreachOfDomesticLaw with
      | .no =>
        match inp.breachPertainsToFundamentalRule with
        | .yes => Verdict.mkMissing "Art.6§1:inconsistent_no_manifest_breach_with_fundamental_rule_breach"
        | .no | .unknown => Verdict.mkSat
      | .unknown => Verdict.mkMissing "Art.6§1:astradsson_step1_manifest_breach_fact"
      | .yes =>
        match r.astradsson with
        | .astradssonThreeStep =>
          match inp.breachPertainsToFundamentalRule with
          | .no => Verdict.mkSat
          | .unknown => Verdict.mkOpenTexture (.custom "astradsson_step2_fundamental_rule_gravity")
          | .yes =>
            match inp.effectiveDomesticReviewAndRedress with
            | .yes => Verdict.mkSat
            | .no => Verdict.mkViol "Art.6§1:tribunal_not_established_by_law_astradsson"
            | .unknown => Verdict.mkOpenTexture (.custom "astradsson_step3_domestic_review_redress")
        | .strictFormalAppointment =>
          match inp.effectiveDomesticReviewAndRedress with
          | .yes => Verdict.mkSat
          | .no => Verdict.mkViol "Art.6§1:tribunal_not_established_by_law_strict_formal"
          | .unknown => Verdict.mkOpenTexture (.custom "astradsson_step3_domestic_review_redress")
    Verdict.allOf [vManifest, vObjPurpose]

/-- Input for Art. 6 § 1 independent and impartial tribunal (*Micallef v. Malta* [GC], §§ 93-99). -/
structure IndependenceImpartialityInput where
  /-- Structural and functional independence from the executive and the parties. -/
  independentFromExecutiveAndParties   : TriBool
  /-- Subjective impartiality test: personal impartiality is presumed unless actual
      personal bias or prejudice is proved (`.no` = actual bias proved). -/
  subjectiveImpartialityPresumedIntact : TriBool
  /-- Objective impartiality test: ascertainable facts do not raise objectively
      justified legitimate doubts as to impartiality. -/
  objectiveImpartialitySatisfied       : TriBool
  deriving DecidableEq, Repr

/-- Evaluate Art. 6 § 1 independence and subjective/objective impartiality. -/
def evalArt6IndependenceImpartiality (inp : IndependenceImpartialityInput) : Verdict :=
  let vIndep :=
    Verdict.requireFact inp.independentFromExecutiveAndParties
      "Art.6§1:tribunal_not_independent"
      "Art.6§1:judicial_independence_fact"
  let vSubj :=
    Verdict.requireFact inp.subjectiveImpartialityPresumedIntact
      "Art.6§1:subjective_impartiality_breach"
      "Art.6§1:subjective_impartiality_fact"
  let vObj :=
    Verdict.requireEvaluative inp.objectiveImpartialitySatisfied
      "Art.6§1:objective_impartiality_breach"
      (.custom "objective_impartiality_legitimate_doubt")
  Verdict.allOf [vIndep, vSubj, vObj]

/-- Input for Art. 6 § 1 right of access to a court (*Golder v. UK*, *Zubac v. Croatia* [GC]).
    All justification/essence fields default safely to `.unknown`. -/
structure AccessToCourtInput where
  /-- Was a limitation imposed on access to a court? If `.no`, no interference. -/
  limitationImposed         : TriBool
  /-- Does the limitation impair the very essence of the right of access to a court? -/
  impairsVeryEssenceOfRight : TriBool := .unknown
  /-- Does the limitation pursue a legitimate aim (e.g., proper administration of justice)? -/
  pursuesLegitimateAim      : TriBool := .unknown
  /-- Is there a reasonable relationship of proportionality between means and aim? -/
  proportionateRelationship : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Evaluate Art. 6 § 1 right of access to a court (*Golder*, *Zubac* [GC]).
    - Contradictory input (`limitationImposed = .no` with `impairsVeryEssenceOfRight = .yes`)
      is guarded as `.undet (.missingFact "...inconsistent...")`.
    - A limitation that impairs the very essence of the right is an automatic violation
      regardless of legitimate aim or proportionality. -/
def evalArt6AccessToCourt (inp : AccessToCourtInput) : Verdict :=
  match inp.limitationImposed with
  | .no =>
    match inp.impairsVeryEssenceOfRight with
    | .yes => Verdict.mkMissing "Art.6§1:inconsistent_no_access_limitation_with_essence_impairment"
    | .no | .unknown => Verdict.mkSat
  | .unknown => Verdict.mkMissing "Art.6§1:access_to_court_limitation_fact"
  | .yes =>
    let vEssence :=
      match inp.impairsVeryEssenceOfRight with
      | .no => Verdict.mkSat
      | .yes => Verdict.mkViol "Art.6§1:access_to_court_very_essence_impaired"
      | .unknown => Verdict.mkOpenTexture (.custom "access_to_court_very_essence_threshold")
    let vAim :=
      Verdict.requireFact inp.pursuesLegitimateAim
        "Art.6§1:access_to_court_no_legitimate_aim"
        "Art.6§1:access_to_court_legitimate_aim_fact"
    let vProp :=
      Verdict.requireEvaluative inp.proportionateRelationship
        "Art.6§1:access_to_court_disproportionate_limitation"
        .proportionalityStrictoSensu
    Verdict.allOf [vEssence, vAim, vProp]

/-- Exhaustive closed list of press and public exclusion grounds in Art. 6 § 1 sentence 2
    (`convention_eng.txt`, lines 215-221). -/
inductive Art6PublicityExclusionGround where
  | morals
  | publicOrder
  | nationalSecurity
  | interestsOfJuveniles
  | privateLifeOfParties
  | specialCircumstancesPrejudiceJustice
  | nonConventionGround
  deriving DecidableEq, Repr

/-- Exact enumeration of all 6 Convention-permitted press/public exclusion grounds in
    Art. 6 § 1 sentence 2 (`convention_eng.txt`, lines 215-221). -/
def allAllowedPublicityExclusionGrounds : List Art6PublicityExclusionGround :=
  [ .morals
  , .publicOrder
  , .nationalSecurity
  , .interestsOfJuveniles
  , .privateLifeOfParties
  , .specialCircumstancesPrejudiceJustice ]

/-- Explicit constructor-by-constructor membership predicate for the closed Art. 6 § 1
    press/public exclusion list (no wildcard catch-all). -/
def Art6PublicityExclusionGround.inClosedList : Art6PublicityExclusionGround → Bool
  | .morals                               => true
  | .publicOrder                          => true
  | .nationalSecurity                     => true
  | .interestsOfJuveniles                 => true
  | .privateLifeOfParties                 => true
  | .specialCircumstancesPrejudiceJustice => true
  | .nonConventionGround                  => false

/-- Input for Art. 6 § 1 reasonable time, public hearing, and public pronouncement.
    Exclusion justification fields default safely to `none` / `.unknown`. -/
structure ReasonableTimePublicityInput where
  /-- Evaluative assessment of length of proceedings (`reasonableTimeArt6` open texture). -/
  reasonableTimeSatisfied         : TriBool
  /-- Was judgment pronounced publicly (or made publicly accessible)? -/
  judgmentPronouncedPublicly      : TriBool
  /-- Were press or public excluded from all or part of the trial? -/
  pressOrPublicExcludedFromTrial  : TriBool := .unknown
  /-- Ground invoked for excluding press/public (must belong to Art. 6 § 1 closed list). -/
  exclusionGround                 : Option Art6PublicityExclusionGround := none
  /-- Was the invoked exclusion ground factually genuine? -/
  exclusionGroundFactuallyGenuine : TriBool := .unknown
  /-- Was the exclusion strictly necessary in a democratic society / opinion of the court? -/
  exclusionStrictlyNecessary      : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Evaluate Art. 6 § 1 reasonable time and public hearing / public pronouncement. -/
def evalArt6ReasonableTimeAndPublicity (inp : ReasonableTimePublicityInput) : Verdict :=
  let vTime :=
    Verdict.requireEvaluative inp.reasonableTimeSatisfied
      "Art.6§1:unreasonable_length_of_proceedings"
      .reasonableTimeArt6
  let vPronouncement :=
    Verdict.requireFact inp.judgmentPronouncedPublicly
      "Art.6§1:judgment_not_pronounced_publicly"
      "Art.6§1:public_pronouncement_fact"
  let vPublicTrial :=
    match inp.pressOrPublicExcludedFromTrial with
    | .no =>
      match inp.exclusionGround with
      | some _ => Verdict.mkMissing "Art.6§1:inconsistent_no_publicity_exclusion_with_ground"
      | none => Verdict.mkSat
    | .unknown => Verdict.mkMissing "Art.6§1:public_hearing_exclusion_fact"
    | .yes =>
      let vGroundClosed :=
        match inp.exclusionGround with
        | none => Verdict.mkMissing "Art.6§1:publicity_exclusion_ground_missing_fact"
        | some g =>
          if g.inClosedList then Verdict.mkSat
          else Verdict.mkViol "Art.6§1:publicity_exclusion_outside_closed_list"
      let vGroundGenuine :=
        Verdict.requireFact inp.exclusionGroundFactuallyGenuine
          "Art.6§1:publicity_exclusion_ground_not_genuine"
          "Art.6§1:publicity_exclusion_genuineness_fact"
      let vNecessary :=
        Verdict.requireEvaluative inp.exclusionStrictlyNecessary
          "Art.6§1:publicity_exclusion_not_strictly_necessary"
          .proportionalityStrictoSensu
      Verdict.allOf [vGroundClosed, vGroundGenuine, vNecessary]
  Verdict.allOf [vTime, vPronouncement, vPublicTrial]

/-- Input for Art. 6 § 1 overall fairness, Art. 3 ill-treatment evidence (*Gäfgen* [GC],
    §§ 166-178), Art. 6 § 1 privilege against self-incrimination (*Saunders* [GC],
    §§ 68-76), and Art. 6 §§ 1 & 3(c) custodial lawyer access (*Salduz* [GC],
    *Ibrahim and Others* [GC], *Beuze* [GC]). -/
structure OverallFairnessInput where
  /-- *Gäfgen v. Germany* [GC] (§§ 166-167): was evidence obtained by torture (Art. 3)
      admitted? Always triggers automatic Art. 6 § 1 violation. -/
  evidenceObtainedByTortureArt3                       : TriBool := .no
  /-- *Gäfgen v. Germany* [GC] (§ 166): were incriminating statements obtained by
      non-torture Art. 3 inhuman or degrading treatment admitted? Always violates Art. 6 § 1. -/
  statementsObtainedByInhumanOrDegradingTreatmentArt3 : TriBool := .no
  /-- *Gäfgen v. Germany* [GC] (§§ 167, 173-178): was real/physical evidence obtained via
      non-torture Art. 3 inhuman or degrading treatment admitted? -/
  realEvidenceObtainedByNonTortureArt3IllTreatment    : TriBool := .no
  /-- *Gäfgen* [GC] (§§ 175-188): did such non-torture Art. 3 real/physical evidence
      have a causal impact on the conviction or sentence? -/
  nonTortureRealEvidenceImpactedConvictionOrSentence  : TriBool := .unknown
  /-- *Saunders v. UK* [GC] (§§ 68-76, Art. 6 § 1 criminal limb): were the right to
      remain silent and privilege against self-incrimination respected? -/
  privilegeAgainstSelfIncrimination                   : TriBool := .unknown
  /-- Criminal limb (Art. 6 §§ 1 & 3(c)): was access to a lawyer restricted during
      police custody / initial questioning? Only evaluated when criminal limb applies. -/
  lawyerAccessRestricted                              : TriBool := .unknown
  /-- *Ibrahim* [GC] Stage 1: were there compelling reasons (urgent threat to life,
      liberty, or physical integrity) justifying the temporary restriction? -/
  compellingReasonsForRestriction                     : TriBool := .unknown
  /-- *Salduz* [GC] (§ 55): did the custodial restriction cause irretrievable prejudice
      to defence rights (e.g., incriminating custodial statements used to secure conviction)? -/
  irretrievablePrejudiceCaused                        : TriBool := .unknown
  /-- *Ibrahim* / *Beuze* [GC] Stage 2 (when compelling reasons are absent): under very
      strict scrutiny, did the State convincingly demonstrate that the proceedings as a
      whole remained fair? Distinct from ordinary `overallFairnessAssessed`. -/
  strictScrutinyStateDemonstratedOverallFairness      : TriBool := .unknown
  /-- Ordinary holistic assessment of overall fairness of the proceedings as a whole
      (maps to `OpenTextureReason.overallFairnessArt6` when evaluative/unknown). -/
  overallFairnessAssessed                             : TriBool
  deriving DecidableEq, Repr

/-- Evaluate civil-safe Art. 6 § 1 overall fairness and Art. 3 ill-treatment evidence
    (*Gäfgen* [GC] §§ 166-178). Does NOT run criminal custodial lawyer-access or
    criminal self-incrimination checks, so pure civil cases never emit `.undet` from
    criminal-only fields. -/
def evalArt6CivilOverallFairness (inp : OverallFairnessInput) : Verdict :=
  let vTorture :=
    match inp.evidenceObtainedByTortureArt3 with
    | .no => Verdict.mkSat
    | .yes => Verdict.mkViol "Art.6§1:torture_evidence_automatic_unfairness_gafgen"
    | .unknown => Verdict.mkMissing "Art.6§1:torture_evidence_fact"
  let vIllTreatStmt :=
    match inp.statementsObtainedByInhumanOrDegradingTreatmentArt3 with
    | .no => Verdict.mkSat
    | .yes => Verdict.mkViol "Art.6§1:art3_ill_treatment_statements_automatic_unfairness_gafgen"
    | .unknown => Verdict.mkMissing "Art.6§1:art3_ill_treatment_statements_fact"
  let vRealEvid :=
    match inp.realEvidenceObtainedByNonTortureArt3IllTreatment with
    | .no =>
      match inp.nonTortureRealEvidenceImpactedConvictionOrSentence with
      | .yes => Verdict.mkMissing "Art.6§1:inconsistent_no_art3_real_evidence_with_impact"
      | .no | .unknown => Verdict.mkSat
    | .unknown => Verdict.mkMissing "Art.6§1:gafgen_non_torture_real_evidence_fact"
    | .yes =>
      match inp.nonTortureRealEvidenceImpactedConvictionOrSentence with
      | .no => Verdict.mkSat
      | .yes => Verdict.mkViol "Art.6§1:art3_non_torture_real_evidence_impacted_outcome_gafgen"
      | .unknown => Verdict.mkOpenTexture (.custom "gafgen_real_evidence_causal_impact_on_outcome")
  let vOverallBase :=
    Verdict.requireEvaluative inp.overallFairnessAssessed
      "Art.6§1:proceedings_overall_unfair"
      .overallFairnessArt6
  Verdict.allOf [vTorture, vIllTreatStmt, vRealEvid, vOverallBase]

/-- Evaluate criminal-limb-only Art. 6 § 1 / § 3(c) guarantees:
    - *Saunders v. UK* [GC] (§§ 68-76) privilege against self-incrimination under Art. 6 § 1;
    - custodial lawyer access (*Salduz* / *Ibrahim* / *Beuze* [GC]), using the distinct
      `strictScrutinyStateDemonstratedOverallFairness` field when compelling reasons are
      absent so strict scrutiny is distinguished from ordinary fairness without duplicating
      `overallFairnessArt6`. -/
def evalArt6CriminalFairnessExtras (r : Articles6and7Reading)
    (inp : OverallFairnessInput) : Verdict :=
  let vSelfIncrim :=
    Verdict.requireFact inp.privilegeAgainstSelfIncrimination
      "Art6_1:privilege_against_self_incrimination_violated"
      "Art6_1:privilege_against_self_incrimination_fact"
  let vLawyerStage :=
    match inp.lawyerAccessRestricted with
    | .no =>
      match inp.irretrievablePrejudiceCaused with
      | .yes => Verdict.mkMissing "Art.6§1+3c:inconsistent_no_lawyer_restriction_with_prejudice"
      | .no | .unknown => Verdict.mkSat
    | .unknown => Verdict.mkMissing "Art.6§1+3c:lawyer_access_restriction_fact"
    | .yes =>
      let vPrejudice :=
        match inp.irretrievablePrejudiceCaused with
        | .no => Verdict.mkSat
        | .yes => Verdict.mkViol "Art.6§1+3c:irretrievable_prejudice_defence_rights_salduz"
        | .unknown => Verdict.mkMissing "Art.6§1+3c:irretrievable_prejudice_fact"
      let vCompelling :=
        match inp.compellingReasonsForRestriction with
        | .yes => Verdict.mkSat
        | .unknown => Verdict.mkMissing "Art.6§1+3c:compelling_reasons_fact"
        | .no =>
          match r.salduzIbrahim with
          | .salduzStrictPerSe =>
            Verdict.mkViol "Art.6§1+3c:lawyer_restricted_without_compelling_reasons_salduz"
          | .ibrahimBeuzeTwoStage =>
            Verdict.requireEvaluative inp.strictScrutinyStateDemonstratedOverallFairness
              "Art.6§1+3c:overall_unfairness_under_strict_scrutiny_ibrahim_beuze"
              (.custom "ibrahim_beuze_strict_scrutiny_overall_fairness")
      Verdict.allOf [vPrejudice, vCompelling]
  Verdict.allOf [vSelfIncrim, vLawyerStage]

/-- Evaluate full criminal-limb Art. 6 § 1 overall fairness, Art. 3 evidence rules,
    *Saunders* privilege against self-incrimination, and custodial lawyer access. -/
def evalArt6OverallFairnessAndLawyer (r : Articles6and7Reading)
    (inp : OverallFairnessInput) : Verdict :=
  Verdict.allOf [
    evalArt6CivilOverallFairness inp,
    evalArt6CriminalFairnessExtras r inp
  ]

/-! ### 4. Article 6 § 2 Presumption of Innocence & Article 6 § 3(a)-(e) Minimum Defence Rights -/

/-- Input for Art. 6 § 2 presumption of innocence ("presumed innocent until proved
    guilty according to law"), including *Allen v. UK* [GC] linked post-acquittal /
    discontinued-proceedings protection. (Note: privilege against self-incrimination
    is evaluated under Art. 6 § 1 per *Saunders* [GC], §§ 68-76.) -/
structure PresumptionOfInnocenceInput where
  /-- Burden of proof rests on the prosecution (and any legal/factual presumption
      stays within reasonable limits preserving defence rights — *Salabiaku*). -/
  burdenOfProofAndReasonablePresumptions        : TriBool
  /-- No premature declaration of guilt by courts or public officials before conviction
      (*Allenet de Ribemont*). -/
  noPrematureOfficialDeclarationOfGuilt         : TriBool
  /-- *Allen v. the United Kingdom* [GC] (§§ 94-104): in subsequent proceedings linked
      to an acquittal or discontinuance of criminal proceedings, did a court or public
      authority impute criminal guilt (`.yes` = Art. 6 § 2 violated, `.no` = respected)? -/
  linkedPostAcquittalOrDiscontinuanceImputation : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Evaluate the second aspect of Art. 6 § 2 (*Allen v. the United Kingdom* [GC],
    §§ 94-104): protection against imputation of criminal guilt in subsequent civil,
    compensation, or disciplinary proceedings linked to an earlier criminal acquittal
    or discontinuance. Applies even where the subsequent proceedings themselves fall
    under the Art. 6 § 1 civil limb. -/
def evalArt6PostAcquittalImputation (inp : PresumptionOfInnocenceInput) : Verdict :=
  match inp.linkedPostAcquittalOrDiscontinuanceImputation with
  | .no => Verdict.mkSat
  | .yes => Verdict.mkViol "Art.6§2:post_acquittal_or_discontinuance_imputation_of_guilt_allen"
  | .unknown => Verdict.mkOpenTexture (.custom "art6_2_allen_post_acquittal_imputation")

/-- Evaluate Art. 6 § 2 presumption of innocence. -/
def evalArt6PresumptionOfInnocence (inp : PresumptionOfInnocenceInput) : Verdict :=
  let vBurden :=
    Verdict.requireFact inp.burdenOfProofAndReasonablePresumptions
      "Art.6§2:burden_of_proof_shifted_unlawfully"
      "Art.6§2:burden_of_proof_fact"
  let vPremature :=
    Verdict.requireFact inp.noPrematureOfficialDeclarationOfGuilt
      "Art.6§2:premature_official_declaration_of_guilt"
      "Art.6§2:official_statements_fact"
  Verdict.allOf [vBurden, vPremature, evalArt6PostAcquittalImputation inp]

/-- Input for Art. 6 § 3(d) witness examination under the *Al-Khawaja and Tahery* [GC]
    and *Schatschaschwili v. Germany* [GC] three-step framework.
    All evaluative fields default safely to `.unknown`. -/
structure WitnessExaminationInput where
  /-- Was an absent or untested prosecution witness statement admitted? -/
  absentOrUntestedWitnessUsed       : TriBool := .unknown
  /-- *Al-Khawaja* / *Schatschaschwili* Step 1: was there a good reason for the
      non-attendance of the witness? -/
  goodReasonForWitnessAbsence       : TriBool := .unknown
  /-- Step 2: was the untested witness evidence the sole, decisive, or significant-weight
      basis for the conviction? -/
  evidenceSoleDecisiveOrSignificant : TriBool := .unknown
  /-- Step 3: were sufficient counterbalancing procedural safeguards in place to
      compensate for the handicap to the defence? -/
  sufficientCounterbalancingFactors : TriBool := .unknown
  /-- Did the defence have equal conditions to summon and examine defence witnesses? -/
  defenceWitnessEqualityRespected   : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Evaluate Art. 6 § 3(d) witness examination guarantees (*Al-Khawaja*, *Schatschaschwili* [GC]).
    Combines all *Schatschaschwili* steps via `Verdict.allOf`, treating unknown good-reason
    adequacy and unknown sole-or-decisive weight as evaluative `openTexture` so
    `sufficientCounterbalancingFactors = .yes` NEVER silently erases them, and evaluating
    missing-good-reason and decisive-weight counterbalancing as SEPARATE `Verdict` prongs
    so BOTH violation codes are preserved when both defects occur simultaneously. -/
def evalArt6WitnessExamination (inp : WitnessExaminationInput) : Verdict :=
  let vEquality :=
    Verdict.requireFact inp.defenceWitnessEqualityRespected
      "Art.6§3(d):defence_witness_equality_breached"
      "Art.6§3(d):defence_witness_equality_fact"
  let vAbsent :=
    match inp.absentOrUntestedWitnessUsed with
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "Art.6§3(d):absent_witness_use_fact"
    | .yes =>
      let vStep1GoodReason :=
        match inp.goodReasonForWitnessAbsence with
        | .yes | .no => Verdict.mkSat
        | .unknown => Verdict.mkOpenTexture (.custom "art6_3d_schatschaschwili_good_reason")
      let vStep2Weight :=
        match inp.evidenceSoleDecisiveOrSignificant with
        | .yes | .no => Verdict.mkSat
        | .unknown => Verdict.mkOpenTexture (.custom "art6_3d_schatschaschwili_decisive_weight")
      let vDecisiveCounterbalancing :=
        match inp.evidenceSoleDecisiveOrSignificant, inp.sufficientCounterbalancingFactors with
        | .yes, .no =>
          Verdict.mkViol "Art.6§3(d):untested_decisive_witness_without_counterbalancing"
        | .yes, .unknown =>
          Verdict.mkOpenTexture .overallFairnessArt6
        | .yes, .yes => Verdict.mkSat
        | .no, _ => Verdict.mkSat
        | .unknown, .unknown => Verdict.mkOpenTexture .overallFairnessArt6
        | .unknown, .yes | .unknown, .no => Verdict.mkSat
      let vGoodReasonCounterbalancing :=
        match inp.goodReasonForWitnessAbsence, inp.sufficientCounterbalancingFactors with
        | .no, .no =>
          Verdict.mkViol "Art.6§3(d):absent_witness_no_good_reason_no_counterbalancing"
        | .no, .unknown =>
          Verdict.mkOpenTexture (.custom "art6_3d_no_good_reason_counterbalancing")
        | .no, .yes => Verdict.mkSat
        | .yes, _ => Verdict.mkSat
        | .unknown, .unknown =>
          Verdict.mkOpenTexture (.custom "art6_3d_no_good_reason_counterbalancing")
        | .unknown, .yes | .unknown, .no => Verdict.mkSat
      Verdict.allOf
        [vStep1GoodReason, vStep2Weight, vDecisiveCounterbalancing, vGoodReasonCounterbalancing]
  Verdict.allOf [vEquality, vAbsent]

/-- Input for all Art. 6 § 3(a)-(e) minimum criminal defence rights. -/
structure MinimumDefenceRightsInput where
  /-- Art. 6 § 3(a): informed promptly, in a language understood and in detail, of the
      nature and cause of the accusation. -/
  promptDetailedAccusationInfo     : TriBool
  /-- Art. 6 § 3(b): adequate time and facilities for the preparation of the defence. -/
  adequateTimeAndFacilities        : TriBool
  /-- Art. 6 § 3(c): right to defend in person, through legal assistance of own choosing,
      or free legal assistance where lacking means and interests of justice require. -/
  effectiveLegalAssistanceOrChoice : TriBool
  /-- Art. 6 § 3(d): witness examination guarantees (*Al-Khawaja* / *Schatschaschwili*). -/
  witnessExamination               : WitnessExaminationInput
  /-- Art. 6 § 3(e): does the accused understand and speak the language used in court? -/
  accusedUnderstandsCourtLanguage  : TriBool := .unknown
  /-- Art. 6 § 3(e): if not, was free assistance of an interpreter provided? -/
  freeInterpreterProvided          : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Evaluate Art. 6 § 3(a)-(e) minimum rights of everyone charged with a criminal offence. -/
def evalArt6MinimumDefenceRights (inp : MinimumDefenceRightsInput) : Verdict :=
  let v3a :=
    Verdict.requireFact inp.promptDetailedAccusationInfo
      "Art.6§3(a):accusation_not_informed_promptly_in_detail"
      "Art.6§3(a):accusation_information_fact"
  let v3b :=
    Verdict.requireFact inp.adequateTimeAndFacilities
      "Art.6§3(b):inadequate_time_or_facilities_for_defence"
      "Art.6§3(b):defence_time_facilities_fact"
  let v3c :=
    Verdict.requireFact inp.effectiveLegalAssistanceOrChoice
      "Art.6§3(c):legal_assistance_or_choice_denied"
      "Art.6§3(c):legal_assistance_fact"
  let v3d := evalArt6WitnessExamination inp.witnessExamination
  let v3e :=
    match inp.accusedUnderstandsCourtLanguage with
    | .yes => Verdict.mkSat
    | .unknown => Verdict.mkMissing "Art.6§3(e):language_comprehension_fact"
    | .no =>
      Verdict.requireFact inp.freeInterpreterProvided
        "Art.6§3(e):free_interpreter_not_provided"
        "Art.6§3(e):free_interpreter_fact"
  Verdict.allOf [v3a, v3b, v3c, v3d, v3e]

/-- Unified input for full Article 6 evaluation (applicability gate + § 1 + criminal § 2 & § 3). -/
structure Art6FullInput where
  civilLimb                : Art6CivilLimbInput
  criminalLimb             : Art6CriminalLimbInput
  tribunalEstablishedByLaw : TribunalEstablishedByLawInput
  independenceImpartiality : IndependenceImpartialityInput
  accessToCourt            : AccessToCourtInput
  reasonableTimePublicity  : ReasonableTimePublicityInput
  overallFairness          : OverallFairnessInput
  presumptionOfInnocence   : PresumptionOfInnocenceInput
  minimumDefenceRights     : MinimumDefenceRightsInput
  deriving DecidableEq, Repr

/-- Unified Article 6 evaluator:
    - If neither civil nor criminal limb applies -> `.sat` (Art. 6 not engaged).
    - If neither limb is confirmed and at least one is undetermined -> `.undet` preserving
      all accumulated uncertainty items.
    - If ONLY the civil limb applies -> evaluates civil Art. 6 § 1 guarantees together with
      the *Allen v. UK* [GC] second-aspect Art. 6 § 2 post-acquittal / discontinuance
      imputation guard (`evalArt6PostAcquittalImputation`), while NEVER running criminal-trial
      custodial lawyer access, criminal self-incrimination, criminal burden-of-proof /
      premature-declaration § 2 prongs, or § 3.
    - If civil limb is confirmed and criminal limb is undetermined -> evaluates civil Art. 6 § 1
      + *Allen* [GC] post-acquittal guard and preserves criminal-limb applicability uncertainty
      via `Verdict.and` whenever criminal guarantees would affect the outcome
      (`vCriminalOnly.status ≠ .sat`).
    - If criminal limb is confirmed (alone, with civil, or with civil undetermined) ->
      evaluates full Art. 6 § 1 (including custodial lawyer access & *Saunders*) + § 2 + § 3. -/
def evalArt6Full (r : Articles6and7Reading) (inp : Art6FullInput) : Verdict :=
  let limb := classifyArt6Limb (evalArt6CivilLimb inp.civilLimb) (evalArt6CriminalLimb r inp.criminalLimb)
  let vArt6_1Civil := Verdict.allOf [
    evalArt6TribunalEstablishedByLaw r inp.tribunalEstablishedByLaw,
    evalArt6IndependenceImpartiality inp.independenceImpartiality,
    evalArt6AccessToCourt inp.accessToCourt,
    evalArt6ReasonableTimeAndPublicity inp.reasonableTimePublicity,
    evalArt6CivilOverallFairness inp.overallFairness
  ]
  let vPostAcquittal := evalArt6PostAcquittalImputation inp.presumptionOfInnocence
  let vCriminalOnly := Verdict.allOf [
    evalArt6CriminalFairnessExtras r inp.overallFairness,
    evalArt6PresumptionOfInnocence inp.presumptionOfInnocence,
    evalArt6MinimumDefenceRights inp.minimumDefenceRights
  ]
  match limb with
  | .inapplicable => Verdict.mkSat
  | .undetermined h t => Verdict.mkUndet h t
  | .civilOnly => Verdict.allOf [vArt6_1Civil, vPostAcquittal]
  | .civilConfirmedCriminalUncertain h t =>
    let vCivilAndAllen := Verdict.allOf [vArt6_1Civil, vPostAcquittal]
    match vCriminalOnly.status with
    | .sat => vCivilAndAllen
    | _ => vCivilAndAllen.and (Verdict.mkUndet h t)
  | .criminalOnly | .bothLimbs | .criminalConfirmedCivilUncertain _ _ =>
    Verdict.allOf [vArt6_1Civil, vCriminalOnly]

/-! ### 5. Article 7 No Punishment Without Law (Non-Derogable under Art. 15 § 2) -/

/-- Category of act asserted under the Art. 7 § 2 contextual clarification
    ("criminal according to the general principles of law recognised by civilised nations" —
    *Kononov v. Latvia* [GC] §§ 186, 244; *Vasiliauskas v. Lithuania* [GC] §§ 187-190).
    Art. 7 § 2 is strictly a contextual clarification of Art. 7 § 1 for international-law
    core crimes already criminal and foreseeable at commission; it NEVER overrides a
    violation of Art. 7 § 1. -/
inductive Art7_2CrimeCategory where
  | none
  | warCrimeUnderCustomaryIntlLaw
  | crimeAgainstHumanity
  | genocideRecognisedAtTime
  | ordinaryDomesticOffenceNotIntlCrime
  deriving DecidableEq, Repr

/-- Explicit predicate: does the asserted category fall within the narrow Art. 7 § 2
    international core-crime scope (*Kononov* [GC], *Vasiliauskas* [GC])? -/
def Art7_2CrimeCategory.isIntlCoreCrime : Art7_2CrimeCategory → Bool
  | .warCrimeUnderCustomaryIntlLaw      => true
  | .crimeAgainstHumanity               => true
  | .genocideRecognisedAtTime           => true
  | .none                               => false
  | .ordinaryDomesticOffenceNotIntlCrime => false

/-- Input for Article 7 ECHR (nullum crimen, nulla poena, *Maktouf and Damjanović*
    lower-bound comparison, *Del Río Prada*, *Scoppola* *lex mitior*, Art. 7 § 2
    contextual clarification, and Art. 15 § 2 non-derogability). -/
structure Art7Input where
  /-- Was a criminal conviction or autonomous criminal "penalty" (*Welch v. UK*,
      *Del Río Prada* [GC]) imposed? If `.no`, Art. 7 is not engaged (unless contradicted
      by `penaltyImposed > 0`). -/
  criminalConvictionOrPenaltyImposed            : TriBool
  /-- Art. 7 § 1 sentence 1: did the act or omission constitute a criminal offence
      under national OR international law (including customary international humanitarian
      law, e.g. 1907 Hague Convention in *Kononov* [GC]) at the time of commission? -/
  offenceDefinedByNationalOrIntlLawAtCommission : TriBool
  /-- *S.W. v. UK* / *Kononov* [GC] / *Del Río Prada* [GC]: was that national or
      international criminal law sufficiently accessible and foreseeable at commission? -/
  offenceAccessibleAndForeseeableAtCommission   : TriBool
  /-- Was criminal liability created by retroactive extension by analogy *in malam partem*?
      Universally prohibited under Art. 7 § 1 with NO Art. 7 § 2 carve-out. -/
  retroactiveExtensionByAnalogy                 : TriBool := .no
  /-- Art. 7 § 1 sentence 2: maximum/applicable penalty unit at the time of commission. -/
  penaltyApplicableAtCommission                 : Nat
  /-- *Maktouf and Damjanović* [GC]: statutory minimum (lower bound) penalty at the time
      of commission (optional when no sentencing-range lower-bound claim is raised). -/
  statutoryMinPenaltyAtCommission               : Option Nat := none
  /-- *Maktouf and Damjanović* [GC]: statutory minimum (lower bound) penalty under the
      retroactively applied criminal law (optional when no lower-bound claim is raised). -/
  statutoryMinPenaltyApplied                    : Option Nat := none
  /-- *Maktouf and Damjanović* [GC] (ECtHR Art. 7 Guide § 53): where a retroactively applied
      statute sets a higher statutory minimum (`minApp > minComm`) within overlapping
      sentencing ranges, did the specific circumstances of the case create a concrete real
      possibility that the applicant would have received a milder sentence under the prior
      law? Defaults safely to `.unknown` (evaluative open texture). -/
  concreteRealPossibilityOfMilderSentenceUnderPriorLaw : TriBool := .unknown
  /-- Penalty actually imposed (in comparable statutory scale units, e.g. months). -/
  penaltyImposed                                : Nat
  /-- *Del Río Prada v. Spain* [GC]: did a retroactive re-interpretation of sentencing or
      remission rules redefine the scope of the penalty itself to the applicant's detriment? -/
  retroactivePenaltyRedefinitionDetrimental     : TriBool := .no
  /-- *Scoppola v. Italy (no. 2)* [GC]: was a milder criminal law enacted between
      commission of the offence and final judgment? -/
  milderLawEnactedBeforeFinalJudgment           : Bool := false
  /-- Applicable penalty unit under the intervening milder criminal law (safe `Option Nat`,
      defaulting to `none` — never `0`). -/
  milderLawPenalty                              : Option Nat := none
  /-- Optional Art. 7 § 2 contextual clarification category (war crimes / crimes against
      humanity / genocide recognised under general principles of international law).
      Never overrides an Art. 7 § 1 violation. -/
  art7_2Category                                : Art7_2CrimeCategory := .none
  /-- When an Art. 7 § 2 international core-crime category is asserted, was criminality
      under general principles of law recognised by civilised nations foreseeable at
      commission (*Kononov* [GC], *Vasiliauskas* [GC])? -/
  art7_2ForeseeableAtCommission                 : TriBool := .unknown
  /-- Art. 15 § 2 guard: did the State invoke a time-of-war or public-emergency derogation?
      Under Art. 15 § 2, this MUST have zero effect on Article 7 compliance. -/
  stateOfEmergencyDerogationInvoked             : Bool := false
  deriving DecidableEq, Repr

/-- Helper: Art. 7 § 1 sentence 1 (nullum crimen, foreseeability, strict prohibition of
    analogy *in malam partem*) + Art. 7 § 2 contextual clarification.
    Per ECtHR Art. 7 Guide §§ 63-64, *Kononov* [GC], and *Vasiliauskas* [GC]:
    - Art. 7 § 2 is composed conjunctively (`Verdict.allOf`), NEVER disjunctively
      (`Verdict.or`), so it can NEVER override an Art. 7 § 1 violation or excuse
      retroactive analogy.
    - Art. 7 § 2 is NEVER an independent violation condition when Art. 7 § 1 legality
      and foreseeability are satisfied: an ordinary domestic offence clearly defined and
      foreseeable under national law yields `.sat` even when tagged
      `art7_2Category = .ordinaryDomesticOffenceNotIntlCrime`. -/
def evalArt7NullumCrimen (inp : Art7Input) : Verdict :=
  let vOffenceDefined :=
    Verdict.requireFact inp.offenceDefinedByNationalOrIntlLawAtCommission
      "Art.7§1:act_not_criminal_at_time_of_commission"
      "Art.7§1:offence_defined_at_commission_fact"
  let vForeseeable :=
    Verdict.requireEvaluative inp.offenceAccessibleAndForeseeableAtCommission
      "Art.7§1:offence_not_accessible_or_foreseeable"
      .qualityOfLawForeseeability
  let vNoAnalogy :=
    match inp.retroactiveExtensionByAnalogy with
    | .no => Verdict.mkSat
    | .yes => Verdict.mkViol "Art.7§1:retroactive_extension_by_analogy_in_malam_partem"
    | .unknown => Verdict.mkMissing "Art.7§1:analogy_extension_fact"
  let vArt7_2Clarification :=
    match inp.art7_2Category with
    | .none => Verdict.mkSat
    | .ordinaryDomesticOffenceNotIntlCrime =>
      match inp.offenceDefinedByNationalOrIntlLawAtCommission,
            inp.offenceAccessibleAndForeseeableAtCommission with
      | .no, _ | _, .no =>
        Verdict.mkViol "Art.7§2:ordinary_offence_outside_general_principles_clarification"
      | _, _ =>
        Verdict.mkSat
    | .warCrimeUnderCustomaryIntlLaw | .crimeAgainstHumanity | .genocideRecognisedAtTime =>
      Verdict.requireEvaluative inp.art7_2ForeseeableAtCommission
        "Art.7§2:intl_crime_not_foreseeable_at_commission"
        .qualityOfLawForeseeability
  Verdict.allOf [vOffenceDefined, vForeseeable, vNoAnalogy, vArt7_2Clarification]

/-- Helper: Art. 7 § 1 sentence 2 prohibition of imposing a heavier penalty than applicable
    at the time of commission, covering BOTH:
    1. exceeding the statutory maximum applicable at commission; and
    2. applying a retroactive statute with a higher statutory minimum (lower bound)
       within overlapping sentencing ranges (*Maktouf and Damjanović* [GC]; ECtHR Art. 7
       Guide § 53), evaluated concretely via
       `concreteRealPossibilityOfMilderSentenceUnderPriorLaw` (`.yes` -> `.viol`,
       `.no` -> `.sat`, `.unknown` -> evaluative `openTexture`). -/
def evalArt7NoHeavierPenalty (inp : Art7Input) : Verdict :=
  let vMax :=
    if inp.penaltyImposed > inp.penaltyApplicableAtCommission then
      Verdict.mkViol "Art.7§1:heavier_penalty_than_applicable_at_commission"
    else
      Verdict.mkSat
  let vMin :=
    match inp.statutoryMinPenaltyAtCommission, inp.statutoryMinPenaltyApplied with
    | none, none => Verdict.mkSat
    | some _, none => Verdict.mkMissing "Art.7§1:maktouf_applied_statutory_min_missing_fact"
    | none, some _ => Verdict.mkMissing "Art.7§1:maktouf_commission_statutory_min_missing_fact"
    | some minComm, some minApp =>
      if minComm > inp.penaltyApplicableAtCommission then
        Verdict.mkMissing "Art.7§1:inconsistent_commission_min_exceeds_max"
      else if minApp > minComm then
        match inp.concreteRealPossibilityOfMilderSentenceUnderPriorLaw with
        | .yes =>
          Verdict.mkViol "Art7_1+Maktouf:higher_statutory_minimum_real_risk_of_harsher_sentence"
        | .no =>
          Verdict.mkSat
        | .unknown =>
          Verdict.mkOpenTexture (.custom "art7_maktouf_concrete_sentencing_disadvantage")
      else
        Verdict.mkSat
  Verdict.allOf [vMax, vMin]

/-- Helper: *Del Río Prada* [GC] guard against retroactive redefinition of penalty scope. -/
def evalArt7NoDetrimentalRedef (inp : Art7Input) : Verdict :=
  match inp.retroactivePenaltyRedefinitionDetrimental with
  | .no => Verdict.mkSat
  | .yes => Verdict.mkViol "Art.7§1:retroactive_penalty_scope_redefinition_del_rio_prada"
  | .unknown => Verdict.mkOpenTexture .qualityOfLawForeseeability

/-- Helper: *Scoppola v. Italy (no. 2)* [GC] *lex mitior* prong (parameterized by `r.lexMitior`),
    with explicit contradictory-input guards on `milderLawEnactedBeforeFinalJudgment` and
    `milderLawPenalty : Option Nat`. -/
def evalArt7LexMitior (r : Articles6and7Reading) (inp : Art7Input) : Verdict :=
  match inp.milderLawEnactedBeforeFinalJudgment, inp.milderLawPenalty with
  | true, none =>
    Verdict.mkMissing "Art.7§1:inconsistent_milder_law_enacted_without_penalty"
  | false, some _ =>
    Verdict.mkMissing "Art.7§1:inconsistent_milder_law_penalty_without_enactment"
  | false, none => Verdict.mkSat
  | true, some milderPen =>
    match r.lexMitior with
    | .historicalPre2009Textual => Verdict.mkSat
    | .scoppolaCanonical =>
      if milderPen < inp.penaltyApplicableAtCommission && inp.penaltyImposed > milderPen then
        Verdict.mkViol "Art.7§1:lex_mitior_ignored_scoppola"
      else
        Verdict.mkSat

/-- Evaluate Article 7 ECHR (non-derogable under Art. 15 § 2).
    - Guards contradictory input (`criminalConvictionOrPenaltyImposed = .no` with
      `penaltyImposed > 0`) as `.undet (.missingFact "...inconsistent...")`.
    - `inp.stateOfEmergencyDerogationInvoked` is deliberately never permitted to excuse
      or weaken any Article 7 requirement. -/
def evalArt7 (r : Articles6and7Reading) (inp : Art7Input) : Verdict :=
  match inp.criminalConvictionOrPenaltyImposed with
  | .no =>
    if inp.penaltyImposed > 0 then
      Verdict.mkMissing "Art.7:inconsistent_no_conviction_with_positive_penalty"
    else
      Verdict.mkSat
  | .unknown => Verdict.mkMissing "Art.7:criminal_conviction_or_penalty_fact"
  | .yes =>
    Verdict.allOf [
      evalArt7NullumCrimen inp,
      evalArt7NoHeavierPenalty inp,
      evalArt7NoDetrimentalRedef inp,
      evalArt7LexMitior r inp
    ]

/-! ### Private Algebraic Non-Conflict Helpers -/

private theorem statusTag_and_ne_conf {a b : StatusTag} (ha : a ≠ .conf) (hb : b ≠ .conf) :
    StatusTag.and a b ≠ .conf := by
  cases a <;> cases b <;> simp_all [StatusTag.and]

private theorem statusTag_and_viol_left {a b : StatusTag} (ha : a = .viol) (hb : b ≠ .conf) :
    StatusTag.and a b = .viol := by
  cases b <;> simp_all [StatusTag.and]

private theorem statusTag_and_viol_right {a b : StatusTag} (ha : a ≠ .conf) (hb : b = .viol) :
    StatusTag.and a b = .viol := by
  cases a <;> simp_all [StatusTag.and]

private theorem requireFact_ne_conf (tb : TriBool) (v m : String) :
    (Verdict.requireFact tb v m).status ≠ .conf := by
  cases tb <;> simp [Verdict.requireFact, Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]

private theorem requireEvaluative_ne_conf (tb : TriBool) (v : String) (r : OpenTextureReason) :
    (Verdict.requireEvaluative tb v r).status ≠ .conf := by
  cases tb <;> simp [Verdict.requireEvaluative, Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]

private theorem evalArt6TribunalEstablishedByLaw_ne_conf (r : Articles6and7Reading)
    (inp : TribunalEstablishedByLawInput) :
    (evalArt6TribunalEstablishedByLaw r inp).status ≠ .conf := by
  unfold evalArt6TribunalEstablishedByLaw
  cases inp.statutoryLegalBasisExists
  · simp only [Verdict.allOf, verdict_and_status]
    have hobj := requireEvaluative_ne_conf inp.compatibleWithObjectAndPurposeArt6
      "Art.6§1:tribunal_incompatible_with_object_and_purpose_astradsson_245"
      (.custom "astradsson_245_object_and_purpose_compatibility")
    have hman : (match inp.manifestBreachOfDomesticLaw with
        | .no =>
          match inp.breachPertainsToFundamentalRule with
          | .yes => Verdict.mkMissing "Art.6§1:inconsistent_no_manifest_breach_with_fundamental_rule_breach"
          | .no | .unknown => Verdict.mkSat
        | .unknown => Verdict.mkMissing "Art.6§1:astradsson_step1_manifest_breach_fact"
        | .yes =>
          match r.astradsson with
          | .astradssonThreeStep =>
            match inp.breachPertainsToFundamentalRule with
            | .no => Verdict.mkSat
            | .unknown => Verdict.mkOpenTexture (.custom "astradsson_step2_fundamental_rule_gravity")
            | .yes =>
              match inp.effectiveDomesticReviewAndRedress with
              | .yes => Verdict.mkSat
              | .no => Verdict.mkViol "Art.6§1:tribunal_not_established_by_law_astradsson"
              | .unknown => Verdict.mkOpenTexture (.custom "astradsson_step3_domestic_review_redress")
          | .strictFormalAppointment =>
            match inp.effectiveDomesticReviewAndRedress with
            | .yes => Verdict.mkSat
            | .no => Verdict.mkViol "Art.6§1:tribunal_not_established_by_law_strict_formal"
            | .unknown => Verdict.mkOpenTexture (.custom "astradsson_step3_domestic_review_redress")).status ≠ .conf := by
      cases inp.manifestBreachOfDomesticLaw <;>
      cases r.astradsson <;>
      cases inp.breachPertainsToFundamentalRule <;>
      cases inp.effectiveDomesticReviewAndRedress <;> decide
    exact statusTag_and_ne_conf hman hobj
  · simp [Verdict.mkViol]
  · simp [Verdict.mkMissing, Verdict.mkUndet]

private theorem evalArt6IndependenceImpartiality_ne_conf (inp : IndependenceImpartialityInput) :
    (evalArt6IndependenceImpartiality inp).status ≠ .conf := by
  unfold evalArt6IndependenceImpartiality
  simp only [Verdict.allOf, verdict_and_status]
  exact statusTag_and_ne_conf (requireFact_ne_conf _ _ _)
    (statusTag_and_ne_conf (requireFact_ne_conf _ _ _) (requireEvaluative_ne_conf _ _ _))

private theorem evalArt6AccessToCourt_ne_conf (inp : AccessToCourtInput) :
    (evalArt6AccessToCourt inp).status ≠ .conf := by
  unfold evalArt6AccessToCourt
  cases inp.limitationImposed
  · simp only [Verdict.allOf, verdict_and_status]
    have he : (match inp.impairsVeryEssenceOfRight with
        | .no => Verdict.mkSat
        | .yes => Verdict.mkViol "Art.6§1:access_to_court_very_essence_impaired"
        | .unknown => Verdict.mkOpenTexture (.custom "access_to_court_very_essence_threshold")).status ≠ .conf := by
      cases inp.impairsVeryEssenceOfRight <;> decide
    exact statusTag_and_ne_conf he
      (statusTag_and_ne_conf (requireFact_ne_conf _ _ _) (requireEvaluative_ne_conf _ _ _))
  · cases inp.impairsVeryEssenceOfRight <;> simp [Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet]
  · simp [Verdict.mkMissing, Verdict.mkUndet]

private theorem evalArt6ReasonableTimeAndPublicity_ne_conf (inp : ReasonableTimePublicityInput) :
    (evalArt6ReasonableTimeAndPublicity inp).status ≠ .conf := by
  unfold evalArt6ReasonableTimeAndPublicity
  simp only [Verdict.allOf, verdict_and_status]
  have hp : (match inp.pressOrPublicExcludedFromTrial with
      | .no =>
        match inp.exclusionGround with
        | some _ => Verdict.mkMissing "Art.6§1:inconsistent_no_publicity_exclusion_with_ground"
        | none => Verdict.mkSat
      | .unknown => Verdict.mkMissing "Art.6§1:public_hearing_exclusion_fact"
      | .yes =>
        Verdict.allOf [
          (match inp.exclusionGround with
          | none => Verdict.mkMissing "Art.6§1:publicity_exclusion_ground_missing_fact"
          | some g =>
            if g.inClosedList then Verdict.mkSat
            else Verdict.mkViol "Art.6§1:publicity_exclusion_outside_closed_list"),
          Verdict.requireFact inp.exclusionGroundFactuallyGenuine
            "Art.6§1:publicity_exclusion_ground_not_genuine"
            "Art.6§1:publicity_exclusion_genuineness_fact",
          Verdict.requireEvaluative inp.exclusionStrictlyNecessary
            "Art.6§1:publicity_exclusion_not_strictly_necessary"
            .proportionalityStrictoSensu]).status ≠ .conf := by
    cases inp.pressOrPublicExcludedFromTrial
    · simp only [Verdict.allOf, verdict_and_status]
      have hg : (match inp.exclusionGround with
          | none => Verdict.mkMissing "Art.6§1:publicity_exclusion_ground_missing_fact"
          | some g =>
            if g.inClosedList then Verdict.mkSat
            else Verdict.mkViol "Art.6§1:publicity_exclusion_outside_closed_list").status ≠ .conf := by
        cases inp.exclusionGround with
        | none => decide
        | some g => cases g <;> decide
      exact statusTag_and_ne_conf hg
        (statusTag_and_ne_conf (requireFact_ne_conf _ _ _) (requireEvaluative_ne_conf _ _ _))
    · cases inp.exclusionGround <;> simp [Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet]
    · simp [Verdict.mkMissing, Verdict.mkUndet]
  exact statusTag_and_ne_conf (requireEvaluative_ne_conf _ _ _)
    (statusTag_and_ne_conf (requireFact_ne_conf _ _ _) hp)

private theorem evalArt6CivilOverallFairness_ne_conf (inp : OverallFairnessInput) :
    (evalArt6CivilOverallFairness inp).status ≠ .conf := by
  unfold evalArt6CivilOverallFairness
  simp only [Verdict.allOf, verdict_and_status]
  have h1 : (match inp.evidenceObtainedByTortureArt3 with
      | .no => Verdict.mkSat
      | .yes => Verdict.mkViol "Art.6§1:torture_evidence_automatic_unfairness_gafgen"
      | .unknown => Verdict.mkMissing "Art.6§1:torture_evidence_fact").status ≠ .conf := by
    cases inp.evidenceObtainedByTortureArt3 <;> decide
  have h2 : (match inp.statementsObtainedByInhumanOrDegradingTreatmentArt3 with
      | .no => Verdict.mkSat
      | .yes => Verdict.mkViol "Art.6§1:art3_ill_treatment_statements_automatic_unfairness_gafgen"
      | .unknown => Verdict.mkMissing "Art.6§1:art3_ill_treatment_statements_fact").status ≠ .conf := by
    cases inp.statementsObtainedByInhumanOrDegradingTreatmentArt3 <;> decide
  have h3 : (match inp.realEvidenceObtainedByNonTortureArt3IllTreatment with
      | .no =>
        match inp.nonTortureRealEvidenceImpactedConvictionOrSentence with
        | .yes => Verdict.mkMissing "Art.6§1:inconsistent_no_art3_real_evidence_with_impact"
        | .no | .unknown => Verdict.mkSat
      | .unknown => Verdict.mkMissing "Art.6§1:gafgen_non_torture_real_evidence_fact"
      | .yes =>
        match inp.nonTortureRealEvidenceImpactedConvictionOrSentence with
        | .no => Verdict.mkSat
        | .yes => Verdict.mkViol "Art.6§1:art3_non_torture_real_evidence_impacted_outcome_gafgen"
        | .unknown => Verdict.mkOpenTexture (.custom "gafgen_real_evidence_causal_impact_on_outcome")).status ≠ .conf := by
    cases inp.realEvidenceObtainedByNonTortureArt3IllTreatment <;>
    cases inp.nonTortureRealEvidenceImpactedConvictionOrSentence <;> decide
  have h4 := requireEvaluative_ne_conf inp.overallFairnessAssessed
    "Art.6§1:proceedings_overall_unfair" .overallFairnessArt6
  exact statusTag_and_ne_conf h1 (statusTag_and_ne_conf h2 (statusTag_and_ne_conf h3 h4))

private theorem evalArt6CriminalFairnessExtras_ne_conf (r : Articles6and7Reading)
    (inp : OverallFairnessInput) :
    (evalArt6CriminalFairnessExtras r inp).status ≠ .conf := by
  unfold evalArt6CriminalFairnessExtras
  simp only [Verdict.allOf, verdict_and_status]
  have h1 := requireFact_ne_conf inp.privilegeAgainstSelfIncrimination
    "Art6_1:privilege_against_self_incrimination_violated"
    "Art6_1:privilege_against_self_incrimination_fact"
  have h2 : (match inp.lawyerAccessRestricted with
      | .no =>
        match inp.irretrievablePrejudiceCaused with
        | .yes => Verdict.mkMissing "Art.6§1+3c:inconsistent_no_lawyer_restriction_with_prejudice"
        | .no | .unknown => Verdict.mkSat
      | .unknown => Verdict.mkMissing "Art.6§1+3c:lawyer_access_restriction_fact"
      | .yes =>
        Verdict.allOf [
          (match inp.irretrievablePrejudiceCaused with
          | .no => Verdict.mkSat
          | .yes => Verdict.mkViol "Art.6§1+3c:irretrievable_prejudice_defence_rights_salduz"
          | .unknown => Verdict.mkMissing "Art.6§1+3c:irretrievable_prejudice_fact"),
          (match inp.compellingReasonsForRestriction with
          | .yes => Verdict.mkSat
          | .unknown => Verdict.mkMissing "Art.6§1+3c:compelling_reasons_fact"
          | .no =>
            match r.salduzIbrahim with
            | .salduzStrictPerSe =>
              Verdict.mkViol "Art.6§1+3c:lawyer_restricted_without_compelling_reasons_salduz"
            | .ibrahimBeuzeTwoStage =>
              Verdict.requireEvaluative inp.strictScrutinyStateDemonstratedOverallFairness
                "Art.6§1+3c:overall_unfairness_under_strict_scrutiny_ibrahim_beuze"
                (.custom "ibrahim_beuze_strict_scrutiny_overall_fairness"))]).status ≠ .conf := by
    cases inp.lawyerAccessRestricted <;>
    cases inp.irretrievablePrejudiceCaused <;>
    cases inp.compellingReasonsForRestriction <;>
    cases r.salduzIbrahim <;>
    cases inp.strictScrutinyStateDemonstratedOverallFairness <;> decide
  exact statusTag_and_ne_conf h1 h2

private theorem evalArt6WitnessExamination_ne_conf (inp : WitnessExaminationInput) :
    (evalArt6WitnessExamination inp).status ≠ .conf := by
  unfold evalArt6WitnessExamination
  simp only [Verdict.allOf, verdict_and_status]
  have h1 := requireFact_ne_conf inp.defenceWitnessEqualityRespected
    "Art.6§3(d):defence_witness_equality_breached"
    "Art.6§3(d):defence_witness_equality_fact"
  have h2 : (match inp.absentOrUntestedWitnessUsed with
      | .no => Verdict.mkSat
      | .unknown => Verdict.mkMissing "Art.6§3(d):absent_witness_use_fact"
      | .yes =>
        Verdict.allOf [
          (match inp.goodReasonForWitnessAbsence with
          | .yes | .no => Verdict.mkSat
          | .unknown => Verdict.mkOpenTexture (.custom "art6_3d_schatschaschwili_good_reason")),
          (match inp.evidenceSoleDecisiveOrSignificant with
          | .yes | .no => Verdict.mkSat
          | .unknown => Verdict.mkOpenTexture (.custom "art6_3d_schatschaschwili_decisive_weight")),
          (match inp.evidenceSoleDecisiveOrSignificant, inp.sufficientCounterbalancingFactors with
          | .yes, .no =>
            Verdict.mkViol "Art.6§3(d):untested_decisive_witness_without_counterbalancing"
          | .yes, .unknown => Verdict.mkOpenTexture .overallFairnessArt6
          | .yes, .yes => Verdict.mkSat
          | .no, _ => Verdict.mkSat
          | .unknown, .unknown => Verdict.mkOpenTexture .overallFairnessArt6
          | .unknown, .yes | .unknown, .no => Verdict.mkSat),
          (match inp.goodReasonForWitnessAbsence, inp.sufficientCounterbalancingFactors with
          | .no, .no =>
            Verdict.mkViol "Art.6§3(d):absent_witness_no_good_reason_no_counterbalancing"
          | .no, .unknown =>
            Verdict.mkOpenTexture (.custom "art6_3d_no_good_reason_counterbalancing")
          | .no, .yes => Verdict.mkSat
          | .yes, _ => Verdict.mkSat
          | .unknown, .unknown =>
            Verdict.mkOpenTexture (.custom "art6_3d_no_good_reason_counterbalancing")
          | .unknown, .yes | .unknown, .no => Verdict.mkSat)]).status ≠ .conf := by
    cases inp.absentOrUntestedWitnessUsed <;>
    cases inp.goodReasonForWitnessAbsence <;>
    cases inp.evidenceSoleDecisiveOrSignificant <;>
    cases inp.sufficientCounterbalancingFactors <;> decide
  exact statusTag_and_ne_conf h1 h2

private theorem evalArt7_2Clarification_ne_conf (inp : Art7Input) :
    (match inp.art7_2Category with
      | .none => Verdict.mkSat
      | .ordinaryDomesticOffenceNotIntlCrime =>
        match inp.offenceDefinedByNationalOrIntlLawAtCommission,
              inp.offenceAccessibleAndForeseeableAtCommission with
        | .no, _ | _, .no =>
          Verdict.mkViol "Art.7§2:ordinary_offence_outside_general_principles_clarification"
        | _, _ =>
          Verdict.mkSat
      | .warCrimeUnderCustomaryIntlLaw | .crimeAgainstHumanity | .genocideRecognisedAtTime =>
        Verdict.requireEvaluative inp.art7_2ForeseeableAtCommission
          "Art.7§2:intl_crime_not_foreseeable_at_commission"
          .qualityOfLawForeseeability).status ≠ .conf := by
  cases inp.art7_2Category <;>
  cases inp.offenceDefinedByNationalOrIntlLawAtCommission <;>
  cases inp.offenceAccessibleAndForeseeableAtCommission <;>
  cases inp.art7_2ForeseeableAtCommission <;> decide

private theorem evalArt7NullumCrimen_ne_conf (inp : Art7Input) :
    (evalArt7NullumCrimen inp).status ≠ .conf := by
  unfold evalArt7NullumCrimen
  simp only [Verdict.allOf, verdict_and_status]
  have h1 := requireFact_ne_conf inp.offenceDefinedByNationalOrIntlLawAtCommission
    "Art.7§1:act_not_criminal_at_time_of_commission" "Art.7§1:offence_defined_at_commission_fact"
  have h2 := requireEvaluative_ne_conf inp.offenceAccessibleAndForeseeableAtCommission
    "Art.7§1:offence_not_accessible_or_foreseeable" .qualityOfLawForeseeability
  have h3 : (match inp.retroactiveExtensionByAnalogy with
      | .no => Verdict.mkSat
      | .yes => Verdict.mkViol "Art.7§1:retroactive_extension_by_analogy_in_malam_partem"
      | .unknown => Verdict.mkMissing "Art.7§1:analogy_extension_fact").status ≠ .conf := by
    cases inp.retroactiveExtensionByAnalogy <;> decide
  exact statusTag_and_ne_conf h1
    (statusTag_and_ne_conf h2 (statusTag_and_ne_conf h3 (evalArt7_2Clarification_ne_conf inp)))

private theorem evalArt7NoHeavierPenalty_min_ne_conf (inp : Art7Input) :
    (match inp.statutoryMinPenaltyAtCommission, inp.statutoryMinPenaltyApplied with
      | none, none => Verdict.mkSat
      | some _, none => Verdict.mkMissing "Art.7§1:maktouf_applied_statutory_min_missing_fact"
      | none, some _ => Verdict.mkMissing "Art.7§1:maktouf_commission_statutory_min_missing_fact"
      | some minComm, some minApp =>
        if minComm > inp.penaltyApplicableAtCommission then
          Verdict.mkMissing "Art.7§1:inconsistent_commission_min_exceeds_max"
        else if minApp > minComm then
          match inp.concreteRealPossibilityOfMilderSentenceUnderPriorLaw with
          | .yes =>
            Verdict.mkViol "Art7_1+Maktouf:higher_statutory_minimum_real_risk_of_harsher_sentence"
          | .no =>
            Verdict.mkSat
          | .unknown =>
            Verdict.mkOpenTexture (.custom "art7_maktouf_concrete_sentencing_disadvantage")
        else Verdict.mkSat).status ≠ .conf := by
  cases inp.statutoryMinPenaltyAtCommission <;> cases inp.statutoryMinPenaltyApplied
  · simp [Verdict.mkSat]
  · simp [Verdict.mkMissing, Verdict.mkUndet]
  · simp [Verdict.mkMissing, Verdict.mkUndet]
  · simp only
    split
    · simp [Verdict.mkMissing, Verdict.mkUndet]
    · split
      · cases inp.concreteRealPossibilityOfMilderSentenceUnderPriorLaw <;>
          simp [Verdict.mkViol, Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet]
      · simp [Verdict.mkSat]

private theorem evalArt7NoHeavierPenalty_ne_conf (inp : Art7Input) :
    (evalArt7NoHeavierPenalty inp).status ≠ .conf := by
  unfold evalArt7NoHeavierPenalty
  simp only [Verdict.allOf, verdict_and_status]
  have h1 : (if inp.penaltyImposed > inp.penaltyApplicableAtCommission then
      Verdict.mkViol "Art.7§1:heavier_penalty_than_applicable_at_commission"
    else Verdict.mkSat).status ≠ .conf := by
    split <;> simp [Verdict.mkViol, Verdict.mkSat]
  exact statusTag_and_ne_conf h1 (evalArt7NoHeavierPenalty_min_ne_conf inp)

private theorem evalArt7NoDetrimentalRedef_ne_conf (inp : Art7Input) :
    (evalArt7NoDetrimentalRedef inp).status ≠ .conf := by
  unfold evalArt7NoDetrimentalRedef
  cases inp.retroactivePenaltyRedefinitionDetrimental <;> decide

private theorem evalArt7LexMitior_ne_conf (r : Articles6and7Reading) (inp : Art7Input) :
    (evalArt7LexMitior r inp).status ≠ .conf := by
  unfold evalArt7LexMitior
  cases inp.milderLawEnactedBeforeFinalJudgment <;> cases inp.milderLawPenalty
  · simp [Verdict.mkSat]
  · simp [Verdict.mkMissing, Verdict.mkUndet]
  · simp [Verdict.mkMissing, Verdict.mkUndet]
  · simp only
    cases r.lexMitior
    · simp only
      split <;> simp [Verdict.mkViol, Verdict.mkSat]
    · simp [Verdict.mkSat]

/-! ### 6. Universal Structural & Coordinate-Space Theorems -/

/-- Theorem 1: The interpretive coordinate space contains exactly 16 readings. -/
theorem allReadings_count_is_16 : allReadings.length = 16 := by
  decide

/-- Theorem 2: All 16 interpretive readings are pairwise distinct. -/
theorem allReadings_pairwise_distinct : allReadings.eraseDups.length = 16 := by
  decide

/-- Theorem 3: Corpus registry cross-check confirming Art. 6 is derogable under Art. 15
    whereas Art. 7 is strictly non-derogable under Art. 15 § 2. -/
theorem corpus_art6_derogable_art7_non_derogable :
    (lookupArticle "Art.6").map (·.derogation) = some .derogableUnderArt15 ∧
    (lookupArticle "Art.7").map (·.derogation) = some .nonDerogableAbsolute := by
  decide

/-- Theorem 4 (B11 — Mutation-resistant Art. 6 § 1 press/public exclusion closed list):
    The permitted press/public exclusion grounds have exact cardinality 6, are pairwise
    distinct, and match the exhaustive list `[morals, publicOrder, nationalSecurity,
    interestsOfJuveniles, privateLifeOfParties, specialCircumstancesPrejudiceJustice]`
    by exact bi-implication (so adding any 7th allowed ground breaks this theorem). -/
theorem art6_publicity_closed_list_exact :
    allAllowedPublicityExclusionGrounds.length = 6 ∧
    allAllowedPublicityExclusionGrounds.eraseDups.length = 6 ∧
    (∀ g : Art6PublicityExclusionGround,
      g.inClosedList = true ↔
        g ∈ [ .morals
            , .publicOrder
            , .nationalSecurity
            , .interestsOfJuveniles
            , .privateLifeOfParties
            , .specialCircumstancesPrejudiceJustice ]) ∧
    (∀ g : Art6PublicityExclusionGround,
      g.inClosedList = true ↔ g ∈ allAllowedPublicityExclusionGrounds) ∧
    Art6PublicityExclusionGround.nonConventionGround.inClosedList = false := by
  refine ⟨by decide, by decide, ?_, ?_, rfl⟩
  · intro g; cases g <;> decide
  · intro g; cases g <;> decide

/-- Theorem 5: Without an arguable right under domestic law, Art. 6 § 1 civil limb is inapplicable. -/
theorem art6_civil_no_arguable_right_inapplicable (inp : Art6CivilLimbInput)
    (h : inp.arguableRightInDomesticLaw = .no) :
    evalArt6CivilLimb inp = .inapplicablePrereq "Art.6§1:no_arguable_domestic_right" := by
  simp [evalArt6CivilLimb, h]

/-- Theorem 6 (B3 — *Ferrazzini* / *Maaouia*): Rights lacking autonomous "civil" character
    (e.g. ordinary tax assessments or purely public-law immigration disputes) do NOT trigger
    the Art. 6 § 1 civil limb even when an arguable domestic dispute exists. -/
theorem art6_civil_non_autonomous_civil_character_inapplicable (inp : Art6CivilLimbInput)
    (h1 : inp.arguableRightInDomesticLaw = .yes)
    (h2 : inp.genuineAndSeriousDispute = .yes)
    (h3 : inp.outcomeDirectlyDecisive = .yes)
    (hc : inp.rightHasAutonomousCivilCharacter = .no) :
    evalArt6CivilLimb inp = .inapplicablePrereq "Art.6§1:right_lacks_autonomous_civil_character" := by
  simp [evalArt6CivilLimb, h1, h2, h3, hc]

/-- Theorem 7: For non-civil-servant disputes, an arguable domestic right + genuine serious
    dispute + directly decisive outcome + autonomous civil character makes Art. 6 § 1 civil
    limb applicable. -/
theorem art6_civil_non_civil_servant_all_four_applicable (inp : Art6CivilLimbInput)
    (h1 : inp.arguableRightInDomesticLaw = .yes)
    (h2 : inp.genuineAndSeriousDispute = .yes)
    (h3 : inp.outcomeDirectlyDecisive = .yes)
    (hc : inp.rightHasAutonomousCivilCharacter = .yes)
    (hcs : inp.isCivilServantDispute = false) :
    evalArt6CivilLimb inp = .applicable := by
  simp [evalArt6CivilLimb, h1, h2, h3, hc, hcs]

/-- Theorem 8 (*Vilho Eskelinen* [GC] Condition 1): If domestic law grants access to a court
    for a civil servant's dispute, Art. 6 § 1 civil limb applies automatically regardless of
    State-interest arguments. -/
theorem art6_civil_eskelinen_domestic_court_access_guarantees_applicability
    (inp : Art6CivilLimbInput)
    (h1 : inp.arguableRightInDomesticLaw = .yes)
    (h2 : inp.genuineAndSeriousDispute = .yes)
    (h3 : inp.outcomeDirectlyDecisive = .yes)
    (hc : inp.rightHasAutonomousCivilCharacter = .yes)
    (hcs : inp.isCivilServantDispute = true)
    (hacc : inp.domesticLawExcludesCourtAccess = .no) :
    evalArt6CivilLimb inp = .applicable := by
  simp [evalArt6CivilLimb, h1, h2, h3, hc, hcs, hacc]

/-- Theorem 9 (*Vilho Eskelinen* [GC] & *Grzęda* [GC] § 292 Condition 2): Even where domestic
    law expressly or by clear implication excludes court access, if the exclusion is not
    objectively justified in the State's interest, Art. 6 § 1 civil limb remains applicable. -/
theorem art6_civil_eskelinen_no_objective_state_interest_guarantees_applicability
    (inp : Art6CivilLimbInput)
    (h1 : inp.arguableRightInDomesticLaw = .yes)
    (h2 : inp.genuineAndSeriousDispute = .yes)
    (h3 : inp.outcomeDirectlyDecisive = .yes)
    (hc : inp.rightHasAutonomousCivilCharacter = .yes)
    (hcs : inp.isCivilServantDispute = true)
    (hobj : inp.exclusionObjectivelyJustifiedInStateInterest = .no) :
    evalArt6CivilLimb inp = .applicable := by
  cases hex : inp.domesticLawExcludesCourtAccess <;>
    simp [evalArt6CivilLimb, h1, h2, h3, hc, hcs, hex, hobj]

/-- Theorem 10 (*Vilho Eskelinen* [GC] & *Grzęda* [GC] § 292 cumulative exclusion): Only when
    BOTH statutory exclusion (express or clearly implicit) AND objective justification in the
    State's interest hold is the civil limb defeated. -/
theorem art6_civil_eskelinen_both_conditions_exclude (inp : Art6CivilLimbInput)
    (h1 : inp.arguableRightInDomesticLaw = .yes)
    (h2 : inp.genuineAndSeriousDispute = .yes)
    (h3 : inp.outcomeDirectlyDecisive = .yes)
    (hc : inp.rightHasAutonomousCivilCharacter = .yes)
    (hcs : inp.isCivilServantDispute = true)
    (hex : inp.domesticLawExcludesCourtAccess = .yes)
    (hobj : inp.exclusionObjectivelyJustifiedInStateInterest = .yes) :
    evalArt6CivilLimb inp = .defeatedByException "Art.6§1:vilho_eskelinen_civil_servant_exclusion" := by
  simp [evalArt6CivilLimb, h1, h2, h3, hc, hcs, hex, hobj]

/-- Theorem 11 (*Engel* Criterion 1): Domestic classification as criminal is sufficient alone
    to engage the Art. 6 criminal limb across all 16 readings. -/
theorem art6_criminal_engel_criterion1_sufficient_alone_all_readings
    (r : Articles6and7Reading) (inp : Art6CriminalLimbInput)
    (h1 : inp.domesticClassificationCriminal = .yes) :
    evalArt6CriminalLimb r inp = .applicable := by
  simp only [evalArt6CriminalLimb, h1]
  cases inp.ruleOfGeneralApplication <;>
  cases inp.punitiveAndDeterrentPurpose <;>
  cases inp.potentialPenaltySevere <;>
  rfl

/-- Theorem 12 (*Engel* Criterion 2): General rule + punitive/deterrent purpose is sufficient
    alone to engage the Art. 6 criminal limb across all 16 readings. -/
theorem art6_criminal_engel_criterion2_sufficient_alone_all_readings
    (r : Articles6and7Reading) (inp : Art6CriminalLimbInput)
    (hg : inp.ruleOfGeneralApplication = .yes)
    (hp : inp.punitiveAndDeterrentPurpose = .yes) :
    evalArt6CriminalLimb r inp = .applicable := by
  simp only [evalArt6CriminalLimb, hg, hp]
  cases inp.domesticClassificationCriminal <;>
  cases inp.potentialPenaltySevere <;>
  rfl

/-- Theorem 13 (*Engel* Criterion 3): Severe maximum potential penalty is sufficient alone
    to engage the Art. 6 criminal limb across all 16 readings. -/
theorem art6_criminal_engel_criterion3_sufficient_alone_all_readings
    (r : Articles6and7Reading) (inp : Art6CriminalLimbInput)
    (h3 : inp.potentialPenaltySevere = .yes) :
    evalArt6CriminalLimb r inp = .applicable := by
  simp only [evalArt6CriminalLimb, h3]
  cases inp.domesticClassificationCriminal <;>
  cases inp.ruleOfGeneralApplication <;>
  cases inp.punitiveAndDeterrentPurpose <;>
  rfl

/-- Theorem 14 (B5 — *Jussila* § 31 cumulative open texture & reading sensitivity):
    Borderline Criterion 2 + Criterion 3 indicators without an explicit cumulative-weight
    determination yield evaluative `openTexture (.custom "art6_engel_cumulative_assessment")`
    under `.jussilaAlternativeOrCumulative` (never silently flipping to `.applicable`);
    once cumulative weight is affirmatively determined (`.yes`), `.jussilaAlternativeOrCumulative`
    returns `.applicable` while `.strictAlternativeOnly` remains inapplicable. -/
theorem art6_criminal_jussila_cumulative_open_texture_and_sensitivity :
    let borderlineUnknown : Art6CriminalLimbInput :=
      { domesticClassificationCriminal := .no
        ruleOfGeneralApplication := .no
        punitiveAndDeterrentPurpose := .yes
        potentialPenaltySevere := .no
        borderlineNatureIndicator := .yes
        borderlineSeverityIndicator := .yes }
    let borderlineConfirmed : Art6CriminalLimbInput :=
      { borderlineUnknown with cumulativeWeightReachesCriminalThreshold := .yes }
    evalArt6CriminalLimb r_canonical borderlineUnknown =
      .undetermined (.openTexture (.custom "art6_engel_cumulative_assessment")) [] ∧
    evalArt6CriminalLimb r_canonical borderlineConfirmed = .applicable ∧
    evalArt6CriminalLimb r_engelStrictAlternative borderlineConfirmed =
      .inapplicablePrereq "Art.6§1:not_criminal_charge_under_engel" := by
  decide

/-- Theorem 15 (B2 — `classifyArt6Limb` uncertainty preservation & accumulation):
    - Confirmed civil + undetermined criminal yields `.civilConfirmedCriminalUncertain`
      (NEVER silently collapsing to `.civilOnly`).
    - Confirmed criminal + undetermined civil yields `.criminalConfirmedCivilUncertain`.
    - Both limbs undetermined accumulates BOTH uncertainty lists. -/
theorem art6_classifyLimb_preserves_and_accumulates_uncertainty
    (h1 h2 : UncertaintyItem) (t1 t2 : List UncertaintyItem) :
    classifyArt6Limb .applicable (.undetermined h2 t2) =
      .civilConfirmedCriminalUncertain h2 t2 ∧
    classifyArt6Limb (.undetermined h1 t1) .applicable =
      .criminalConfirmedCivilUncertain h1 t1 ∧
    classifyArt6Limb (.undetermined h1 t1) (.undetermined h2 t2) =
      .undetermined h1 (t1 ++ h2 :: t2) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Theorem 16 (B2 — `evalArt6Full` preserves criminal-limb uncertainty when civil is confirmed):
    When civil limb is applicable, criminal limb is undetermined, civil Art. 6 § 1 is `.sat`,
    and criminal guarantees would fail (affecting the outcome), `evalArt6Full` returns `.undet`
    preserving the criminal-limb uncertainty item rather than collapsing to `.sat`. -/
theorem art6_full_civil_confirmed_criminal_uncertain_preserves_uncertainty :
    let mixedCase : Art6FullInput :=
      { civilLimb :=
          { arguableRightInDomesticLaw := .yes
            genuineAndSeriousDispute := .yes
            outcomeDirectlyDecisive := .yes
            rightHasAutonomousCivilCharacter := .yes
            isCivilServantDispute := false }
        criminalLimb :=
          { domesticClassificationCriminal := .no
            ruleOfGeneralApplication := .no
            punitiveAndDeterrentPurpose := .yes
            potentialPenaltySevere := .no
            borderlineNatureIndicator := .yes
            borderlineSeverityIndicator := .yes
            cumulativeWeightReachesCriminalThreshold := .unknown }
        tribunalEstablishedByLaw :=
          { statutoryLegalBasisExists := .yes
            manifestBreachOfDomesticLaw := .no
            compatibleWithObjectAndPurposeArt6 := .yes
            breachPertainsToFundamentalRule := .no
            effectiveDomesticReviewAndRedress := .yes }
        independenceImpartiality :=
          { independentFromExecutiveAndParties := .yes
            subjectiveImpartialityPresumedIntact := .yes
            objectiveImpartialitySatisfied := .yes }
        accessToCourt :=
          { limitationImposed := .no }
        reasonableTimePublicity :=
          { reasonableTimeSatisfied := .yes
            judgmentPronouncedPublicly := .yes
            pressOrPublicExcludedFromTrial := .no }
        overallFairness :=
          { overallFairnessAssessed := .yes }
        presumptionOfInnocence :=
          { burdenOfProofAndReasonablePresumptions := .no
            noPrematureOfficialDeclarationOfGuilt := .yes
            linkedPostAcquittalOrDiscontinuanceImputation := .no }
        minimumDefenceRights :=
          { promptDetailedAccusationInfo := .yes
            adequateTimeAndFacilities := .yes
            effectiveLegalAssistanceOrChoice := .yes
            witnessExamination := { absentOrUntestedWitnessUsed := .no, defenceWitnessEqualityRespected := .yes }
            accusedUnderstandsCourtLanguage := .yes } }
    let v := evalArt6Full r_canonical mixedCase
    v.status = .undet ∧
    UncertaintyItem.openTexture (.custom "art6_engel_cumulative_assessment") ∈ v.uncertain := by
  decide

/-- Theorem 17: A tribunal lacking any statutory legal basis violates Art. 6 § 1 across
    all 16 readings. -/
theorem art6_tribunal_no_statutory_basis_always_violates_all_readings
    (r : Articles6and7Reading) (inp : TribunalEstablishedByLawInput)
    (h : inp.statutoryLegalBasisExists = .no) :
    (evalArt6TribunalEstablishedByLaw r inp).status = .viol := by
  simp [evalArt6TribunalEstablishedByLaw, h, Verdict.mkViol]

/-- Theorem 18 (*Ástráðsson* universal violation core): A manifest breach of a fundamental
    rule of judicial appointment with no effective domestic review and redress violates
    Art. 6 § 1 "tribunal established by law" across ALL 16 readings. -/
theorem art6_tribunal_astradsson_all_three_steps_violates_all_readings
    (r : Articles6and7Reading) (inp : TribunalEstablishedByLawInput)
    (hstat : inp.statutoryLegalBasisExists = .yes)
    (h1 : inp.manifestBreachOfDomesticLaw = .yes)
    (h2 : inp.breachPertainsToFundamentalRule = .yes)
    (h3 : inp.effectiveDomesticReviewAndRedress = .no) :
    (evalArt6TribunalEstablishedByLaw r inp).status = .viol := by
  unfold evalArt6TribunalEstablishedByLaw
  simp only [hstat, h1, h2, h3, Verdict.allOf, verdict_and_status]
  have hobj := requireEvaluative_ne_conf inp.compatibleWithObjectAndPurposeArt6
    "Art.6§1:tribunal_incompatible_with_object_and_purpose_astradsson_245"
    (.custom "astradsson_245_object_and_purpose_compatibility")
  cases hmode : r.astradsson <;>
    exact statusTag_and_viol_left rfl hobj

/-- Theorem 19 (B4 — *Ástráðsson* [GC] § 245 object-and-purpose safeguard): Even where
    there is NO manifest breach of domestic law (`manifestBreachOfDomesticLaw = .no`),
    an appointment incompatible with the object and purpose of Art. 6 § 1 violates Art. 6 § 1
    across ALL 16 readings, and `.unknown` yields `openTexture` rather than silent `.sat`. -/
theorem art6_tribunal_astradsson_245_object_and_purpose_guard
    (r : Articles6and7Reading) (inp : TribunalEstablishedByLawInput)
    (hstat : inp.statutoryLegalBasisExists = .yes)
    (hm : inp.manifestBreachOfDomesticLaw = .no) :
    (inp.compatibleWithObjectAndPurposeArt6 = .no →
      (evalArt6TribunalEstablishedByLaw r inp).status = .viol) ∧
    (inp.compatibleWithObjectAndPurposeArt6 = .unknown →
      inp.breachPertainsToFundamentalRule ≠ .yes →
      let v := evalArt6TribunalEstablishedByLaw r inp
      v.status = .undet ∧
      UncertaintyItem.openTexture (.custom "astradsson_245_object_and_purpose_compatibility") ∈ v.uncertain) := by
  constructor
  · intro hno
    unfold evalArt6TribunalEstablishedByLaw
    simp only [hstat, hm, hno, Verdict.allOf, verdict_and_status]
    cases inp.breachPertainsToFundamentalRule <;> decide
  · intro hunk hfund
    unfold evalArt6TribunalEstablishedByLaw
    cases hbr : inp.breachPertainsToFundamentalRule
    · exact absurd hbr hfund
    · simp [hstat, hm, hunk, Verdict.requireEvaluative, Verdict.allOf, Verdict.and,
        Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet, StatusTag.and]
    · simp [hstat, hm, hunk, Verdict.requireEvaluative, Verdict.allOf, Verdict.and,
        Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet, StatusTag.and]

/-- Theorem 20 (*Ástráðsson* Step 2 reading sensitivity): A manifest but non-fundamental
    technical breach without domestic redress (compatible with Art. 6 object and purpose)
    is `.sat` under `.astradssonThreeStep` and `.viol` under `.strictFormalAppointment`. -/
theorem art6_tribunal_astradsson_step2_reading_sensitivity :
    let technicalBreach : TribunalEstablishedByLawInput :=
      { statutoryLegalBasisExists := .yes
        manifestBreachOfDomesticLaw := .yes
        compatibleWithObjectAndPurposeArt6 := .yes
        breachPertainsToFundamentalRule := .no
        effectiveDomesticReviewAndRedress := .no }
    (evalArt6TribunalEstablishedByLaw r_canonical technicalBreach).status = .sat ∧
    (evalArt6TribunalEstablishedByLaw r_strictFormalTribunal technicalBreach).status = .viol := by
  decide

/-- Theorem 21 (*Micallef* [GC]): Failure of judicial independence, proved subjective bias,
    or objective impartiality failure always violates Art. 6 § 1. -/
theorem art6_independence_or_impartiality_breach_always_violates
    (inp : IndependenceImpartialityInput)
    (h : inp.independentFromExecutiveAndParties = .no ∨
         inp.subjectiveImpartialityPresumedIntact = .no ∨
         inp.objectiveImpartialitySatisfied = .no) :
    (evalArt6IndependenceImpartiality inp).status = .viol := by
  rcases h with h1 | h2 | h3
  · simp only [evalArt6IndependenceImpartiality, h1]
    cases inp.subjectiveImpartialityPresumedIntact <;>
    cases inp.objectiveImpartialitySatisfied <;> rfl
  · simp only [evalArt6IndependenceImpartiality, h2]
    cases inp.independentFromExecutiveAndParties <;>
    cases inp.objectiveImpartialitySatisfied <;> rfl
  · simp only [evalArt6IndependenceImpartiality, h3]
    cases inp.independentFromExecutiveAndParties <;>
    cases inp.subjectiveImpartialityPresumedIntact <;> rfl

/-- Theorem 22 (*Golder* / *Zubac* [GC]): Any limitation on access to a court that impairs
    the very essence of the right violates Art. 6 § 1 regardless of legitimate aim or
    proportionality. -/
theorem art6_access_to_court_essence_impairment_always_violates (inp : AccessToCourtInput)
    (hl : inp.limitationImposed = .yes) (he : inp.impairsVeryEssenceOfRight = .yes) :
    (evalArt6AccessToCourt inp).status = .viol := by
  simp only [evalArt6AccessToCourt, hl, he]
  cases inp.pursuesLegitimateAim <;> cases inp.proportionateRelationship <;> rfl

/-- Theorem 23 (B6 — Safe defaults & contradictory-input guard on access to a court):
    - Omitting justification/essence fields when `limitationImposed = .yes` yields `.undet`,
      never silent `.sat`.
    - Contradictory `limitationImposed = .no` with `impairsVeryEssenceOfRight = .yes`
      returns `.undet` flagged as a missing/inconsistent fact. -/
theorem art6_access_to_court_safe_defaults_and_inconsistency_guard :
    (evalArt6AccessToCourt { limitationImposed := .yes }).status = .undet ∧
    (evalArt6AccessToCourt { limitationImposed := .no, impairsVeryEssenceOfRight := .yes }).status = .undet ∧
    (evalArt6AccessToCourt { limitationImposed := .no, impairsVeryEssenceOfRight := .yes }).hasMissingFact = true := by
  decide

/-- Theorem 24 (B11 — Specific `reasonableTimeArt6` open-texture membership):
    Evaluative uncertainty on reasonable time never collapses to `.sat` or `.viol`;
    it produces `.undet` with `UncertaintyItem.openTexture .reasonableTimeArt6 ∈ v.uncertain`. -/
theorem art6_reasonable_time_unknown_yields_openTexture (inp : ReasonableTimePublicityInput)
    (ht : inp.reasonableTimeSatisfied = .unknown)
    (hp : inp.judgmentPronouncedPublicly = .yes)
    (he : inp.pressOrPublicExcludedFromTrial = .no)
    (hg : inp.exclusionGround = none) :
    let v := evalArt6ReasonableTimeAndPublicity inp
    v.status = .undet ∧
    v.hasOpenTexture = true ∧
    UncertaintyItem.openTexture .reasonableTimeArt6 ∈ v.uncertain := by
  simp [evalArt6ReasonableTimeAndPublicity, ht, hp, he, hg,
    Verdict.requireEvaluative, Verdict.requireFact, Verdict.allOf, Verdict.and,
    Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.hasOpenTexture,
    StatusTag.and]

/-- Theorem 25: Excluding the press or public from a trial on a ground outside the Art. 6 § 1
    exhaustive closed list always violates Art. 6 § 1; omitting the exclusion ground or
    necessity yields `.undet`, never silent `.sat`. -/
theorem art6_publicity_non_convention_ground_always_violates (inp : ReasonableTimePublicityInput)
    (he : inp.pressOrPublicExcludedFromTrial = .yes)
    (hg : inp.exclusionGround = some .nonConventionGround) :
    (evalArt6ReasonableTimeAndPublicity inp).status = .viol := by
  simp only [evalArt6ReasonableTimeAndPublicity, he, hg, Art6PublicityExclusionGround.inClosedList]
  cases inp.reasonableTimeSatisfied <;>
  cases inp.judgmentPronouncedPublicly <;>
  cases inp.exclusionGroundFactuallyGenuine <;>
  cases inp.exclusionStrictlyNecessary <;>
  rfl

/-- Theorem 26 (B7 — *Gäfgen v. Germany* [GC] §§ 166-178):
    - Admission of evidence obtained by torture (Art. 3) ALWAYS violates Art. 6 § 1 across
      ALL 16 readings regardless of overall fairness.
    - Admission of statements obtained by non-torture Art. 3 inhuman/degrading treatment
      ALWAYS violates Art. 6 § 1 across ALL 16 readings. -/
theorem art6_gafgen_torture_and_ill_treatment_statements_always_violate_all_readings
    (r : Articles6and7Reading) (inp : OverallFairnessInput)
    (h : inp.evidenceObtainedByTortureArt3 = .yes ∨
         inp.statementsObtainedByInhumanOrDegradingTreatmentArt3 = .yes) :
    (evalArt6OverallFairnessAndLawyer r inp).status = .viol := by
  unfold evalArt6OverallFairnessAndLawyer
  simp only [Verdict.allOf, verdict_and_status]
  have hextra := evalArt6CriminalFairnessExtras_ne_conf r inp
  have hciv : (evalArt6CivilOverallFairness inp).status = .viol := by
    unfold evalArt6CivilOverallFairness
    simp only [Verdict.allOf, verdict_and_status]
    rcases h with ht | hs
    · simp only [ht]
      have h2 : (match inp.statementsObtainedByInhumanOrDegradingTreatmentArt3 with
          | .no => Verdict.mkSat
          | .yes => Verdict.mkViol "Art.6§1:art3_ill_treatment_statements_automatic_unfairness_gafgen"
          | .unknown => Verdict.mkMissing "Art.6§1:art3_ill_treatment_statements_fact").status ≠ .conf := by
        cases inp.statementsObtainedByInhumanOrDegradingTreatmentArt3 <;> decide
      have h3 : (match inp.realEvidenceObtainedByNonTortureArt3IllTreatment with
          | .no =>
            match inp.nonTortureRealEvidenceImpactedConvictionOrSentence with
            | .yes => Verdict.mkMissing "Art.6§1:inconsistent_no_art3_real_evidence_with_impact"
            | .no | .unknown => Verdict.mkSat
          | .unknown => Verdict.mkMissing "Art.6§1:gafgen_non_torture_real_evidence_fact"
          | .yes =>
            match inp.nonTortureRealEvidenceImpactedConvictionOrSentence with
            | .no => Verdict.mkSat
            | .yes => Verdict.mkViol "Art.6§1:art3_non_torture_real_evidence_impacted_outcome_gafgen"
            | .unknown => Verdict.mkOpenTexture (.custom "gafgen_real_evidence_causal_impact_on_outcome")).status ≠ .conf := by
        cases inp.realEvidenceObtainedByNonTortureArt3IllTreatment <;>
        cases inp.nonTortureRealEvidenceImpactedConvictionOrSentence <;> decide
      have h4 := requireEvaluative_ne_conf inp.overallFairnessAssessed
        "Art.6§1:proceedings_overall_unfair" .overallFairnessArt6
      exact statusTag_and_viol_left rfl (statusTag_and_ne_conf h2 (statusTag_and_ne_conf h3 h4))
    · simp only [hs]
      have h1 : (match inp.evidenceObtainedByTortureArt3 with
          | .no => Verdict.mkSat
          | .yes => Verdict.mkViol "Art.6§1:torture_evidence_automatic_unfairness_gafgen"
          | .unknown => Verdict.mkMissing "Art.6§1:torture_evidence_fact").status ≠ .conf := by
        cases inp.evidenceObtainedByTortureArt3 <;> decide
      have h3 : (match inp.realEvidenceObtainedByNonTortureArt3IllTreatment with
          | .no =>
            match inp.nonTortureRealEvidenceImpactedConvictionOrSentence with
            | .yes => Verdict.mkMissing "Art.6§1:inconsistent_no_art3_real_evidence_with_impact"
            | .no | .unknown => Verdict.mkSat
          | .unknown => Verdict.mkMissing "Art.6§1:gafgen_non_torture_real_evidence_fact"
          | .yes =>
            match inp.nonTortureRealEvidenceImpactedConvictionOrSentence with
            | .no => Verdict.mkSat
            | .yes => Verdict.mkViol "Art.6§1:art3_non_torture_real_evidence_impacted_outcome_gafgen"
            | .unknown => Verdict.mkOpenTexture (.custom "gafgen_real_evidence_causal_impact_on_outcome")).status ≠ .conf := by
        cases inp.realEvidenceObtainedByNonTortureArt3IllTreatment <;>
        cases inp.nonTortureRealEvidenceImpactedConvictionOrSentence <;> decide
      have h4 := requireEvaluative_ne_conf inp.overallFairnessAssessed
        "Art.6§1:proceedings_overall_unfair" .overallFairnessArt6
      exact statusTag_and_viol_right h1 (statusTag_and_viol_left rfl (statusTag_and_ne_conf h3 h4))
  exact statusTag_and_viol_left hciv hextra

/-- Theorem 27 (*Salduz* [GC]): Custodial lawyer restriction causing irretrievable prejudice
    to defence rights always violates Art. 6 across ALL 16 readings. -/
theorem art6_irretrievable_prejudice_always_violates_all_readings
    (r : Articles6and7Reading) (inp : OverallFairnessInput)
    (hl : inp.lawyerAccessRestricted = .yes)
    (hp : inp.irretrievablePrejudiceCaused = .yes) :
    (evalArt6OverallFairnessAndLawyer r inp).status = .viol := by
  unfold evalArt6OverallFairnessAndLawyer
  simp only [Verdict.allOf, verdict_and_status]
  have hciv := evalArt6CivilOverallFairness_ne_conf inp
  have hextra : (evalArt6CriminalFairnessExtras r inp).status = .viol := by
    unfold evalArt6CriminalFairnessExtras
    simp only [hl, hp, Verdict.allOf, verdict_and_status]
    have hsi := requireFact_ne_conf inp.privilegeAgainstSelfIncrimination
      "Art6_1:privilege_against_self_incrimination_violated"
      "Art6_1:privilege_against_self_incrimination_fact"
    have hcomp : (match inp.compellingReasonsForRestriction with
        | .yes => Verdict.mkSat
        | .unknown => Verdict.mkMissing "Art.6§1+3c:compelling_reasons_fact"
        | .no =>
          match r.salduzIbrahim with
          | .salduzStrictPerSe =>
            Verdict.mkViol "Art.6§1+3c:lawyer_restricted_without_compelling_reasons_salduz"
          | .ibrahimBeuzeTwoStage =>
            Verdict.requireEvaluative inp.strictScrutinyStateDemonstratedOverallFairness
              "Art.6§1+3c:overall_unfairness_under_strict_scrutiny_ibrahim_beuze"
              (.custom "ibrahim_beuze_strict_scrutiny_overall_fairness")).status ≠ .conf := by
      cases inp.compellingReasonsForRestriction <;>
      cases r.salduzIbrahim <;>
      cases inp.strictScrutinyStateDemonstratedOverallFairness <;> decide
    exact statusTag_and_viol_right hsi (statusTag_and_viol_left rfl hcomp)
  exact statusTag_and_viol_right hciv hextra

/-- Theorem 28 (B8 — *Saunders v. UK* [GC] §§ 68-76 under Art. 6 § 1):
    Breaching the privilege against self-incrimination / right to silence always violates
    Art. 6 § 1 (tagged `"Art6_1:privilege_against_self_incrimination_violated"`, NOT Art. 6 § 2)
    across ALL 16 readings. -/
theorem art6_1_saunders_self_incrimination_violates_under_art6_1
    (r : Articles6and7Reading) (inp : OverallFairnessInput)
    (hs : inp.privilegeAgainstSelfIncrimination = .no) :
    let v := evalArt6OverallFairnessAndLawyer r inp
    v.status = .viol ∧
    "Art6_1:privilege_against_self_incrimination_violated" ∈ v.violations := by
  have hst : (evalArt6OverallFairnessAndLawyer r inp).status = .viol := by
    unfold evalArt6OverallFairnessAndLawyer
    simp only [Verdict.allOf, verdict_and_status]
    have hciv := evalArt6CivilOverallFairness_ne_conf inp
    have hextra : (evalArt6CriminalFairnessExtras r inp).status = .viol := by
      unfold evalArt6CriminalFairnessExtras
      simp only [hs, Verdict.allOf, verdict_and_status]
      have hlaw : (match inp.lawyerAccessRestricted with
          | .no =>
            match inp.irretrievablePrejudiceCaused with
            | .yes => Verdict.mkMissing "Art.6§1+3c:inconsistent_no_lawyer_restriction_with_prejudice"
            | .no | .unknown => Verdict.mkSat
          | .unknown => Verdict.mkMissing "Art.6§1+3c:lawyer_access_restriction_fact"
          | .yes =>
            Verdict.allOf [
              (match inp.irretrievablePrejudiceCaused with
              | .no => Verdict.mkSat
              | .yes => Verdict.mkViol "Art.6§1+3c:irretrievable_prejudice_defence_rights_salduz"
              | .unknown => Verdict.mkMissing "Art.6§1+3c:irretrievable_prejudice_fact"),
              (match inp.compellingReasonsForRestriction with
              | .yes => Verdict.mkSat
              | .unknown => Verdict.mkMissing "Art.6§1+3c:compelling_reasons_fact"
              | .no =>
                match r.salduzIbrahim with
                | .salduzStrictPerSe =>
                  Verdict.mkViol "Art.6§1+3c:lawyer_restricted_without_compelling_reasons_salduz"
                | .ibrahimBeuzeTwoStage =>
                  Verdict.requireEvaluative inp.strictScrutinyStateDemonstratedOverallFairness
                    "Art.6§1+3c:overall_unfairness_under_strict_scrutiny_ibrahim_beuze"
                    (.custom "ibrahim_beuze_strict_scrutiny_overall_fairness"))]).status ≠ .conf := by
        cases inp.lawyerAccessRestricted <;>
        cases inp.irretrievablePrejudiceCaused <;>
        cases inp.compellingReasonsForRestriction <;>
        cases r.salduzIbrahim <;>
        cases inp.strictScrutinyStateDemonstratedOverallFairness <;> decide
      exact statusTag_and_viol_left rfl hlaw
    exact statusTag_and_viol_right hciv hextra
  refine ⟨hst, ?_⟩
  simp [evalArt6OverallFairnessAndLawyer, evalArt6CriminalFairnessExtras, hs,
    Verdict.allOf, Verdict.and, Verdict.requireFact, Verdict.mkViol]

/-- Theorem 29 (B8 — Art. 6 § 2 premature guilt declaration & *Allen* [GC] post-acquittal
    imputation): Either a premature official declaration of guilt before conviction OR a
    linked post-acquittal / discontinuance imputation of guilt always violates Art. 6 § 2. -/
theorem art6_presumption_of_innocence_premature_or_post_acquittal_violates
    (inp : PresumptionOfInnocenceInput)
    (h : inp.noPrematureOfficialDeclarationOfGuilt = .no ∨
         inp.linkedPostAcquittalOrDiscontinuanceImputation = .yes) :
    (evalArt6PresumptionOfInnocence inp).status = .viol := by
  rcases h with hg | ha
  · simp only [evalArt6PresumptionOfInnocence, evalArt6PostAcquittalImputation, hg]
    cases inp.burdenOfProofAndReasonablePresumptions <;>
    cases inp.linkedPostAcquittalOrDiscontinuanceImputation <;> rfl
  · simp only [evalArt6PresumptionOfInnocence, evalArt6PostAcquittalImputation, ha]
    cases inp.burdenOfProofAndReasonablePresumptions <;>
    cases inp.noPrematureOfficialDeclarationOfGuilt <;> rfl

/-- Theorem 30 (*Al-Khawaja* / *Schatschaschwili* [GC], Art. 6 § 3(d)): Admitting untested
    sole/decisive witness testimony without sufficient counterbalancing safeguards always
    violates Art. 6 § 3(d). -/
theorem art6_witness_untested_decisive_no_counterbalancing_violates
    (inp : WitnessExaminationInput)
    (ha : inp.absentOrUntestedWitnessUsed = .yes)
    (hd : inp.evidenceSoleDecisiveOrSignificant = .yes)
    (hc : inp.sufficientCounterbalancingFactors = .no) :
    (evalArt6WitnessExamination inp).status = .viol := by
  simp only [evalArt6WitnessExamination, ha, hd, hc]
  cases inp.defenceWitnessEqualityRespected <;>
  cases inp.goodReasonForWitnessAbsence <;>
  rfl

/-- Theorem 31 (B9 — *Schatschaschwili* non-dropping of unknown steps): Even when
    `sufficientCounterbalancingFactors = .yes`, unknown good-reason adequacy or unknown
    sole-or-decisive weight is NEVER erased into `.sat`; both remain preserved as
    evaluative `openTexture` uncertainties. -/
theorem art6_witness_counterbalancing_does_not_erase_unknown_steps :
    let w : WitnessExaminationInput :=
      { absentOrUntestedWitnessUsed := .yes
        goodReasonForWitnessAbsence := .unknown
        evidenceSoleDecisiveOrSignificant := .unknown
        sufficientCounterbalancingFactors := .yes
        defenceWitnessEqualityRespected := .yes }
    let v := evalArt6WitnessExamination w
    v.status = .undet ∧
    UncertaintyItem.openTexture (.custom "art6_3d_schatschaschwili_good_reason") ∈ v.uncertain ∧
    UncertaintyItem.openTexture (.custom "art6_3d_schatschaschwili_decisive_weight") ∈ v.uncertain := by
  decide

/-- Theorem 31b (B9 — Preservation of BOTH missing-good-reason and decisive-weight
    counterbalancing violations): When an absent/untested witness has NO good reason for
    absence, carries sole/decisive/significant weight, AND lacks sufficient counterbalancing
    factors, BOTH violation codes are preserved in `v.violations` (no first-match dropping). -/
theorem art6_witness_preserves_both_no_good_reason_and_decisive_counterbalancing_violations
    (inp : WitnessExaminationInput)
    (ha : inp.absentOrUntestedWitnessUsed = .yes)
    (hg : inp.goodReasonForWitnessAbsence = .no)
    (hd : inp.evidenceSoleDecisiveOrSignificant = .yes)
    (hc : inp.sufficientCounterbalancingFactors = .no) :
    let v := evalArt6WitnessExamination inp
    v.status = .viol ∧
    "Art.6§3(d):untested_decisive_witness_without_counterbalancing" ∈ v.violations ∧
    "Art.6§3(d):absent_witness_no_good_reason_no_counterbalancing" ∈ v.violations := by
  cases heq : inp.defenceWitnessEqualityRespected <;>
    simp [evalArt6WitnessExamination, ha, hg, hd, hc, heq,
      Verdict.allOf, Verdict.and, Verdict.requireFact,
      Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet, StatusTag.and]

/-- Theorem 32 (Art. 6 § 3(e)): Failing to provide a free interpreter when the accused
    cannot understand or speak the court language always violates Art. 6 § 3(e). -/
theorem art6_interpreter_missing_when_language_not_understood_violates
    (inp : MinimumDefenceRightsInput)
    (hl : inp.accusedUnderstandsCourtLanguage = .no)
    (hi : inp.freeInterpreterProvided = .no) :
    (evalArt6MinimumDefenceRights inp).status = .viol := by
  unfold evalArt6MinimumDefenceRights
  simp only [hl, hi, Verdict.allOf, verdict_and_status]
  have h1 := requireFact_ne_conf inp.promptDetailedAccusationInfo
    "Art.6§3(a):accusation_not_informed_promptly_in_detail" "Art.6§3(a):accusation_information_fact"
  have h2 := requireFact_ne_conf inp.adequateTimeAndFacilities
    "Art.6§3(b):inadequate_time_or_facilities_for_defence" "Art.6§3(b):defence_time_facilities_fact"
  have h3 := requireFact_ne_conf inp.effectiveLegalAssistanceOrChoice
    "Art.6§3(c):legal_assistance_or_choice_denied" "Art.6§3(c):legal_assistance_fact"
  have h4 := evalArt6WitnessExamination_ne_conf inp.witnessExamination
  have h5 : (Verdict.requireFact .no "Art.6§3(e):free_interpreter_not_provided"
      "Art.6§3(e):free_interpreter_fact").status = .viol := rfl
  exact statusTag_and_viol_right h1
    (statusTag_and_viol_right h2
      (statusTag_and_viol_right h3
        (statusTag_and_viol_right h4 h5)))

/-- Theorem 33 (B8 & B11 — Universal civil-limb independence from criminal-trial Art. 6 § 3
    and non-post-acquittal Art. 6 § 2 fields): Quantified over ALL readings `r`, ALL inputs
    `inp`, and ALL arbitrary criminal-trial § 2 (`burden`, `premature`) and § 3 (`m3`) fields,
    whenever only the civil limb applies and `linkedPostAcquittalOrDiscontinuanceImputation = .no`,
    `evalArt6Full` is completely independent of criminal-trial § 2 and § 3 fields. -/
theorem art6_full_civil_limb_universal_independence_from_art6_2_and_3
    (r : Articles6and7Reading)
    (inp : Art6FullInput)
    (burden premature : TriBool)
    (m3 : MinimumDefenceRightsInput)
    (hlimb : classifyArt6Limb (evalArt6CivilLimb inp.civilLimb)
               (evalArt6CriminalLimb r inp.criminalLimb) = .civilOnly)
    (hnoAllen : inp.presumptionOfInnocence.linkedPostAcquittalOrDiscontinuanceImputation = .no) :
    evalArt6Full r { inp with
      presumptionOfInnocence :=
        { burdenOfProofAndReasonablePresumptions := burden
          noPrematureOfficialDeclarationOfGuilt := premature
          linkedPostAcquittalOrDiscontinuanceImputation := .no }
      minimumDefenceRights := m3 } =
    evalArt6Full r inp := by
  simp [evalArt6Full, hlimb, evalArt6PostAcquittalImputation, hnoAllen]

/-- Theorem 33b (B8 — *Allen v. the United Kingdom* [GC] post-acquittal Art. 6 § 2 protection
    preserved in `evalArt6Full` even under the civil limb): Quantified over ALL 16 readings
    and ALL inputs, whenever `classifyArt6Limb` is `.civilOnly` OR
    `.civilConfirmedCriminalUncertain` and `linkedPostAcquittalOrDiscontinuanceImputation = .yes`
    (e.g., civil compensation or linked proceedings imputing criminal guilt after acquittal
    or discontinuance), `evalArt6Full` ALWAYS yields `.viol` with the *Allen* Art. 6 § 2 code. -/
theorem art6_full_allen_post_acquittal_imputation_violates_even_under_civil_limb
    (r : Articles6and7Reading)
    (inp : Art6FullInput)
    (hlimb : classifyArt6Limb (evalArt6CivilLimb inp.civilLimb)
               (evalArt6CriminalLimb r inp.criminalLimb) = .civilOnly ∨
             ∃ h t, classifyArt6Limb (evalArt6CivilLimb inp.civilLimb)
               (evalArt6CriminalLimb r inp.criminalLimb) = .civilConfirmedCriminalUncertain h t)
    (hallen : inp.presumptionOfInnocence.linkedPostAcquittalOrDiscontinuanceImputation = .yes) :
    let v := evalArt6Full r inp
    v.status = .viol ∧
    "Art.6§2:post_acquittal_or_discontinuance_imputation_of_guilt_allen" ∈ v.violations := by
  have hcivNeConf : (Verdict.allOf [
      evalArt6TribunalEstablishedByLaw r inp.tribunalEstablishedByLaw,
      evalArt6IndependenceImpartiality inp.independenceImpartiality,
      evalArt6AccessToCourt inp.accessToCourt,
      evalArt6ReasonableTimeAndPublicity inp.reasonableTimePublicity,
      evalArt6CivilOverallFairness inp.overallFairness]).status ≠ .conf := by
    simp only [Verdict.allOf, verdict_and_status]
    exact statusTag_and_ne_conf (evalArt6TribunalEstablishedByLaw_ne_conf r inp.tribunalEstablishedByLaw)
      (statusTag_and_ne_conf (evalArt6IndependenceImpartiality_ne_conf inp.independenceImpartiality)
        (statusTag_and_ne_conf (evalArt6AccessToCourt_ne_conf inp.accessToCourt)
          (statusTag_and_ne_conf (evalArt6ReasonableTimeAndPublicity_ne_conf inp.reasonableTimePublicity)
            (evalArt6CivilOverallFairness_ne_conf inp.overallFairness))))
  rcases hlimb with hciv | ⟨h, t, hunc⟩
  · constructor
    · unfold evalArt6Full
      simp only [hciv, evalArt6PostAcquittalImputation, hallen, Verdict.allOf, verdict_and_status]
      exact statusTag_and_viol_right hcivNeConf rfl
    · simp [evalArt6Full, hciv, evalArt6PostAcquittalImputation, hallen,
        Verdict.allOf, Verdict.and, Verdict.mkViol]
  · have hvStatus : (Verdict.allOf [
        Verdict.allOf [
          evalArt6TribunalEstablishedByLaw r inp.tribunalEstablishedByLaw,
          evalArt6IndependenceImpartiality inp.independenceImpartiality,
          evalArt6AccessToCourt inp.accessToCourt,
          evalArt6ReasonableTimeAndPublicity inp.reasonableTimePublicity,
          evalArt6CivilOverallFairness inp.overallFairness],
        evalArt6PostAcquittalImputation inp.presumptionOfInnocence]).status = .viol := by
      simp only [evalArt6PostAcquittalImputation, hallen, Verdict.allOf, verdict_and_status]
      exact statusTag_and_viol_right hcivNeConf rfl
    unfold evalArt6Full
    simp only [hunc]
    cases (Verdict.allOf [
      evalArt6CriminalFairnessExtras r inp.overallFairness,
      evalArt6PresumptionOfInnocence inp.presumptionOfInnocence,
      evalArt6MinimumDefenceRights inp.minimumDefenceRights]).status
    · refine ⟨hvStatus, ?_⟩
      simp [evalArt6PostAcquittalImputation, hallen, Verdict.allOf, Verdict.and, Verdict.mkViol]
    · refine ⟨?_, ?_⟩
      · rw [verdict_and_status, hvStatus]; rfl
      · simp [evalArt6PostAcquittalImputation, hallen, Verdict.allOf, Verdict.and, Verdict.mkViol]
    · refine ⟨?_, ?_⟩
      · rw [verdict_and_status, hvStatus]; rfl
      · simp [evalArt6PostAcquittalImputation, hallen, Verdict.allOf, Verdict.and, Verdict.mkViol]
    · refine ⟨?_, ?_⟩
      · rw [verdict_and_status, hvStatus]; rfl
      · simp [evalArt6PostAcquittalImputation, hallen, Verdict.allOf, Verdict.and, Verdict.mkViol]

/-- Theorem 34 (B7 & B11 — Universal civil-limb independence from custodial lawyer access
    and criminal self-incrimination): Quantified over ALL readings and ALL inputs, a pure
    civil case never reads custodial lawyer-access or *Saunders* self-incrimination fields
    and therefore never emits `.undet` from them. -/
theorem art6_full_civil_limb_universal_independence_from_criminal_lawyer_access
    (r : Articles6and7Reading)
    (inp : Art6FullInput)
    (priv law comp prej strict : TriBool)
    (hlimb : classifyArt6Limb (evalArt6CivilLimb inp.civilLimb)
               (evalArt6CriminalLimb r inp.criminalLimb) = .civilOnly) :
    evalArt6Full r { inp with overallFairness := { inp.overallFairness with
      privilegeAgainstSelfIncrimination := priv
      lawyerAccessRestricted := law
      compellingReasonsForRestriction := comp
      irretrievablePrejudiceCaused := prej
      strictScrutinyStateDemonstratedOverallFairness := strict } } =
    evalArt6Full r inp := by
  simp [evalArt6Full, hlimb, evalArt6CivilOverallFairness]

/-- Theorem 35 (Concrete pure civil-only `.sat` sanity check & *Allen* [GC] contrast):
    A compliant pure civil case without post-acquittal imputation returns `.sat` even with
    all criminal-only lawyer-access fields left at default `.unknown` and all criminal-trial
    § 2 / § 3 fields set to `.no`; whereas flipping `linkedPostAcquittalOrDiscontinuanceImputation`
    to `.yes` on the same civil-only case triggers an Art. 6 § 2 *Allen* [GC] violation. -/
theorem art6_full_civil_only_concrete_sat :
    let civilOnlyCase : Art6FullInput :=
      { civilLimb :=
          { arguableRightInDomesticLaw := .yes
            genuineAndSeriousDispute := .yes
            outcomeDirectlyDecisive := .yes
            rightHasAutonomousCivilCharacter := .yes
            isCivilServantDispute := false }
        criminalLimb :=
          { domesticClassificationCriminal := .no
            ruleOfGeneralApplication := .no
            punitiveAndDeterrentPurpose := .no
            potentialPenaltySevere := .no }
        tribunalEstablishedByLaw :=
          { statutoryLegalBasisExists := .yes
            manifestBreachOfDomesticLaw := .no
            compatibleWithObjectAndPurposeArt6 := .yes
            breachPertainsToFundamentalRule := .no
            effectiveDomesticReviewAndRedress := .yes }
        independenceImpartiality :=
          { independentFromExecutiveAndParties := .yes
            subjectiveImpartialityPresumedIntact := .yes
            objectiveImpartialitySatisfied := .yes }
        accessToCourt :=
          { limitationImposed := .no }
        reasonableTimePublicity :=
          { reasonableTimeSatisfied := .yes
            judgmentPronouncedPublicly := .yes
            pressOrPublicExcludedFromTrial := .no }
        overallFairness :=
          { overallFairnessAssessed := .yes }
        presumptionOfInnocence :=
          { burdenOfProofAndReasonablePresumptions := .no
            noPrematureOfficialDeclarationOfGuilt := .no
            linkedPostAcquittalOrDiscontinuanceImputation := .no }
        minimumDefenceRights :=
          { promptDetailedAccusationInfo := .no
            adequateTimeAndFacilities := .no
            effectiveLegalAssistanceOrChoice := .no
            witnessExamination := {}
            accusedUnderstandsCourtLanguage := .no
            freeInterpreterProvided := .no } }
    let allenCivilCase : Art6FullInput :=
      { civilOnlyCase with
        presumptionOfInnocence :=
          { civilOnlyCase.presumptionOfInnocence with
            linkedPostAcquittalOrDiscontinuanceImputation := .yes } }
    (evalArt6Full r_canonical civilOnlyCase).status = .sat ∧
    (evalArt6Full r_canonical allenCivilCase).status = .viol ∧
    "Art.6§2:post_acquittal_or_discontinuance_imputation_of_guilt_allen" ∈
      (evalArt6Full r_canonical allenCivilCase).violations := by
  decide

/-! ### 7. Article 7 Universal Structural, Non-Derogability & Consistency Theorems -/

/-- Theorem 36 (Art. 15 § 2 strict non-derogability): Invoking an Art. 15 public-emergency
    derogation has ZERO effect on the Article 7 verdict across ALL 16 readings and ALL inputs. -/
theorem art7_non_derogable_under_art15_2 (r : Articles6and7Reading) (inp : Art7Input) :
    evalArt7 r { inp with stateOfEmergencyDerogationInvoked := true } =
    evalArt7 r { inp with stateOfEmergencyDerogationInvoked := false } := by
  rfl

/-- Theorem 37: Where no criminal conviction or autonomous criminal penalty is imposed
    (and `penaltyImposed = 0`), Article 7 is not engaged and returns `.sat`. -/
theorem art7_no_criminal_conviction_or_penalty_is_sat (r : Articles6and7Reading) (inp : Art7Input)
    (h : inp.criminalConvictionOrPenaltyImposed = .no) (hp : inp.penaltyImposed = 0) :
    (evalArt7 r inp).status = .sat := by
  simp [evalArt7, h, hp, Verdict.mkSat]

/-- Theorem 38 (B6 — Art. 7 contradictory-input guards):
    - `criminalConvictionOrPenaltyImposed = .no` with `penaltyImposed > 0` returns `.undet`
      (`missingFact`), never silent `.sat`.
    - `milderLawEnactedBeforeFinalJudgment = true` with `milderLawPenalty = none` returns
      `.undet` (`missingFact`), never silent `.sat` or `.viol`. -/
theorem art7_contradictory_input_guards (r : Articles6and7Reading) :
    let noConvWithPenalty : Art7Input :=
      { criminalConvictionOrPenaltyImposed := .no
        offenceDefinedByNationalOrIntlLawAtCommission := .yes
        offenceAccessibleAndForeseeableAtCommission := .yes
        penaltyApplicableAtCommission := 60
        penaltyImposed := 12 }
    let milderWithoutValue : Art7Input :=
      { criminalConvictionOrPenaltyImposed := .yes
        offenceDefinedByNationalOrIntlLawAtCommission := .yes
        offenceAccessibleAndForeseeableAtCommission := .yes
        penaltyApplicableAtCommission := 60
        penaltyImposed := 60
        milderLawEnactedBeforeFinalJudgment := true
        milderLawPenalty := none }
    (evalArt7 r noConvWithPenalty).status = .undet ∧
    (evalArt7 r noConvWithPenalty).hasMissingFact = true ∧
    (evalArt7 r milderWithoutValue).status = .undet ∧
    (evalArt7 r milderWithoutValue).hasMissingFact = true := by
  rcases r with ⟨lm, ast, si, eng⟩
  cases lm <;> simp [evalArt7, evalArt7NullumCrimen, evalArt7NoHeavierPenalty,
    evalArt7NoDetrimentalRedef, evalArt7LexMitior, Verdict.allOf, Verdict.and,
    Verdict.requireFact, Verdict.requireEvaluative, Verdict.mkSat, Verdict.mkMissing,
    Verdict.mkUndet, Verdict.hasMissingFact, StatusTag.and]

/-- Theorem 39 (B1 — Art. 7 § 2 NEVER overrides an Art. 7 § 1 violation):
    If an act was not defined as a criminal offence under national or international law at
    the time of commission OR was not accessible and foreseeable, Article 7 is violated
    across ALL 16 readings regardless of any `art7_2Category` or `art7_2ForeseeableAtCommission`
    value (*Kononov* [GC], *Vasiliauskas* [GC]). -/
theorem art7_2_cannot_override_art7_1_violation
    (r : Articles6and7Reading) (inp : Art7Input)
    (hc : inp.criminalConvictionOrPenaltyImposed = .yes)
    (hviol : inp.offenceDefinedByNationalOrIntlLawAtCommission = .no ∨
             inp.offenceAccessibleAndForeseeableAtCommission = .no) :
    (evalArt7 r inp).status = .viol := by
  unfold evalArt7
  simp only [hc, Verdict.allOf, verdict_and_status]
  have h1 : (evalArt7NullumCrimen inp).status = .viol := by
    unfold evalArt7NullumCrimen
    simp only [Verdict.allOf, verdict_and_status]
    have hnoAn : (match inp.retroactiveExtensionByAnalogy with
        | .no => Verdict.mkSat
        | .yes => Verdict.mkViol "Art.7§1:retroactive_extension_by_analogy_in_malam_partem"
        | .unknown => Verdict.mkMissing "Art.7§1:analogy_extension_fact").status ≠ .conf := by
      cases inp.retroactiveExtensionByAnalogy <;> decide
    have h72 := evalArt7_2Clarification_ne_conf inp
    rcases hviol with hdef | hfor
    · simp only [hdef] at h72 ⊢
      exact statusTag_and_viol_left rfl
        (statusTag_and_ne_conf (requireEvaluative_ne_conf _ _ _)
          (statusTag_and_ne_conf hnoAn h72))
    · simp only [hfor] at h72 ⊢
      exact statusTag_and_viol_right (requireFact_ne_conf _ _ _)
        (statusTag_and_viol_left rfl (statusTag_and_ne_conf hnoAn h72))
  have h2 := evalArt7NoHeavierPenalty_ne_conf inp
  have h3 := evalArt7NoDetrimentalRedef_ne_conf inp
  have h4 := evalArt7LexMitior_ne_conf r inp
  exact statusTag_and_viol_left h1
    (statusTag_and_ne_conf h2 (statusTag_and_ne_conf h3 h4))

/-- Theorem 39b (B1 — Art. 7 § 2 is NEVER an independent violation condition when Art. 7 § 1
    is satisfied): An ordinary domestic offence (`art7_2Category = .ordinaryDomesticOffenceNotIntlCrime`)
    clearly defined and foreseeable under national law at commission, without retroactive analogy
    or heavier penalty, satisfies `evalArt7NullumCrimen` and `evalArt7` (`.sat`) across ALL
    16 readings regardless of `art7_2ForeseeableAtCommission`. -/
theorem art7_ordinary_domestic_offence_satisfying_art7_1_is_sat
    (r : Articles6and7Reading) (inp : Art7Input)
    (hc : inp.criminalConvictionOrPenaltyImposed = .yes)
    (hdef : inp.offenceDefinedByNationalOrIntlLawAtCommission = .yes)
    (hfor : inp.offenceAccessibleAndForeseeableAtCommission = .yes)
    (han : inp.retroactiveExtensionByAnalogy = .no)
    (hcat : inp.art7_2Category = .ordinaryDomesticOffenceNotIntlCrime)
    (hmax : ¬ inp.penaltyImposed > inp.penaltyApplicableAtCommission)
    (hminC : inp.statutoryMinPenaltyAtCommission = none)
    (hminA : inp.statutoryMinPenaltyApplied = none)
    (hredef : inp.retroactivePenaltyRedefinitionDetrimental = .no)
    (hmild : inp.milderLawEnactedBeforeFinalJudgment = false)
    (hmildP : inp.milderLawPenalty = none) :
    (evalArt7NullumCrimen inp).status = .sat ∧
    (evalArt7 r inp).status = .sat := by
  constructor
  · simp [evalArt7NullumCrimen, hdef, hfor, han, hcat,
      Verdict.requireFact, Verdict.requireEvaluative, Verdict.allOf, Verdict.and,
      Verdict.mkSat, StatusTag.and]
  · simp [evalArt7, evalArt7NullumCrimen, evalArt7NoHeavierPenalty,
      evalArt7NoDetrimentalRedef, evalArt7LexMitior,
      hc, hdef, hfor, han, hcat, hmax, hminC, hminA, hredef, hmild, hmildP,
      Verdict.requireFact, Verdict.requireEvaluative, Verdict.allOf, Verdict.and,
      Verdict.mkSat, StatusTag.and]

/-- Theorem 40 (B1 — Universal prohibition of retroactive analogy *in malam partem*):
    Retroactive extension of a criminal offence by analogy *in malam partem* ALWAYS
    violates Article 7 across ALL 16 readings with ZERO Art. 7 § 2 carve-out. -/
theorem art7_retroactive_analogy_always_violates_all_readings
    (r : Articles6and7Reading) (inp : Art7Input)
    (hc : inp.criminalConvictionOrPenaltyImposed = .yes)
    (ha : inp.retroactiveExtensionByAnalogy = .yes) :
    (evalArt7 r inp).status = .viol := by
  unfold evalArt7
  simp only [hc, Verdict.allOf, verdict_and_status]
  have h1 : (evalArt7NullumCrimen inp).status = .viol := by
    unfold evalArt7NullumCrimen
    simp only [ha, Verdict.allOf, verdict_and_status]
    have h72 := evalArt7_2Clarification_ne_conf inp
    exact statusTag_and_viol_right (requireFact_ne_conf _ _ _)
      (statusTag_and_viol_right (requireEvaluative_ne_conf _ _ _)
        (statusTag_and_viol_left rfl h72))
  have h2 := evalArt7NoHeavierPenalty_ne_conf inp
  have h3 := evalArt7NoDetrimentalRedef_ne_conf inp
  have h4 := evalArt7LexMitior_ne_conf r inp
  exact statusTag_and_viol_left h1
    (statusTag_and_ne_conf h2 (statusTag_and_ne_conf h3 h4))

/-- Theorem 41 (Art. 7 § 1 sentence 2 universal core — maximum penalty): Imposing a heavier
    penalty than the one applicable at the time the criminal offence was committed ALWAYS
    violates Article 7 across ALL 16 readings — even during a state of emergency. -/
theorem art7_heavier_penalty_always_violates_all_readings
    (r : Articles6and7Reading) (inp : Art7Input)
    (hc : inp.criminalConvictionOrPenaltyImposed = .yes)
    (hh : inp.penaltyImposed > inp.penaltyApplicableAtCommission) :
    (evalArt7 r inp).status = .viol := by
  unfold evalArt7
  simp only [hc, Verdict.allOf, verdict_and_status]
  have h1 := evalArt7NullumCrimen_ne_conf inp
  have h2 : (evalArt7NoHeavierPenalty inp).status = .viol := by
    unfold evalArt7NoHeavierPenalty
    simp only [hh, ↓reduceIte, Verdict.allOf, verdict_and_status]
    exact statusTag_and_viol_left rfl (evalArt7NoHeavierPenalty_min_ne_conf inp)
  have h3 := evalArt7NoDetrimentalRedef_ne_conf inp
  have h4 := evalArt7LexMitior_ne_conf r inp
  exact statusTag_and_viol_right h1
    (statusTag_and_viol_left h2 (statusTag_and_ne_conf h3 h4))

/-- Theorem 42 (B10 — *Maktouf and Damjanović* [GC] universal lower-bound core):
    Retroactively applying a criminal statute with a higher statutory minimum penalty than
    applicable at commission (`minApp > minComm`) VIOLATES Article 7 across ALL 16 readings
    when there is a concrete real possibility that the applicant would have received a milder
    sentence under the prior law (`concreteRealPossibilityOfMilderSentenceUnderPriorLaw = .yes`),
    even when the imposed sentence falls within the overlap of both sentencing ranges. -/
theorem art7_higher_statutory_minimum_with_concrete_risk_violates
    (r : Articles6and7Reading) (inp : Art7Input)
    (minComm minApp : Nat)
    (hc : inp.criminalConvictionOrPenaltyImposed = .yes)
    (hminC : inp.statutoryMinPenaltyAtCommission = some minComm)
    (hminA : inp.statutoryMinPenaltyApplied = some minApp)
    (hle : ¬ minComm > inp.penaltyApplicableAtCommission)
    (hgt : minApp > minComm)
    (hreal : inp.concreteRealPossibilityOfMilderSentenceUnderPriorLaw = .yes) :
    let v := evalArt7 r inp
    v.status = .viol ∧
    "Art7_1+Maktouf:higher_statutory_minimum_real_risk_of_harsher_sentence" ∈ v.violations := by
  have hst : (evalArt7 r inp).status = .viol := by
    unfold evalArt7
    simp only [hc, Verdict.allOf, verdict_and_status]
    have h1 := evalArt7NullumCrimen_ne_conf inp
    have h2 : (evalArt7NoHeavierPenalty inp).status = .viol := by
      unfold evalArt7NoHeavierPenalty
      simp only [hminC, hminA, hle, hgt, hreal, ↓reduceIte, Verdict.allOf, verdict_and_status]
      have hmax : (if inp.penaltyImposed > inp.penaltyApplicableAtCommission then
          Verdict.mkViol "Art.7§1:heavier_penalty_than_applicable_at_commission"
        else Verdict.mkSat).status ≠ .conf := by
        split <;> decide
      exact statusTag_and_viol_right hmax rfl
    have h3 := evalArt7NoDetrimentalRedef_ne_conf inp
    have h4 := evalArt7LexMitior_ne_conf r inp
    exact statusTag_and_viol_right h1
      (statusTag_and_viol_left h2 (statusTag_and_ne_conf h3 h4))
  refine ⟨hst, ?_⟩
  simp [evalArt7, evalArt7NoHeavierPenalty, hc, hminC, hminA, hle, hgt, hreal,
    Verdict.allOf, Verdict.and, Verdict.mkViol]

/-- Theorem 42b (B10 — *Maktouf and Damjanović* [GC] concrete three-way sentencing-disadvantage
    distinction, ECtHR Art. 7 Guide § 53): When `minApp > minComm` in overlapping ranges,
    `evalArt7NoHeavierPenalty` is NOT a mechanical auto-violation:
    - `.yes` (concrete real risk of harsher sentence) -> `.viol`,
    - `.no` (no concrete disadvantage on the facts) -> `.sat`,
    - `.unknown` -> `.undet` with `.openTexture (.custom "art7_maktouf_concrete_sentencing_disadvantage")`. -/
theorem art7_higher_statutory_minimum_maktouf_three_way_distinction
    (inp : Art7Input)
    (minComm minApp : Nat)
    (hmax : ¬ inp.penaltyImposed > inp.penaltyApplicableAtCommission)
    (hminC : inp.statutoryMinPenaltyAtCommission = some minComm)
    (hminA : inp.statutoryMinPenaltyApplied = some minApp)
    (hle : ¬ minComm > inp.penaltyApplicableAtCommission)
    (hgt : minApp > minComm) :
    (evalArt7NoHeavierPenalty
      { inp with concreteRealPossibilityOfMilderSentenceUnderPriorLaw := .yes }).status = .viol ∧
    (evalArt7NoHeavierPenalty
      { inp with concreteRealPossibilityOfMilderSentenceUnderPriorLaw := .no }).status = .sat ∧
    (evalArt7NoHeavierPenalty
      { inp with concreteRealPossibilityOfMilderSentenceUnderPriorLaw := .unknown }).status = .undet ∧
    UncertaintyItem.openTexture (.custom "art7_maktouf_concrete_sentencing_disadvantage") ∈
      (evalArt7NoHeavierPenalty
        { inp with concreteRealPossibilityOfMilderSentenceUnderPriorLaw := .unknown }).uncertain := by
  simp [evalArt7NoHeavierPenalty, hmax, hminC, hminA, hle, hgt,
    Verdict.allOf, Verdict.and, Verdict.mkSat, Verdict.mkViol,
    Verdict.mkOpenTexture, Verdict.mkUndet, StatusTag.and]

/-- Theorem 43 (*Del Río Prada* [GC] universal core): Retroactively redefining the scope
    of a penalty to the convicted person's detriment always violates Article 7 across
    ALL 16 readings. -/
theorem art7_retroactive_penalty_redefinition_always_violates_all_readings
    (r : Articles6and7Reading) (inp : Art7Input)
    (hc : inp.criminalConvictionOrPenaltyImposed = .yes)
    (hd : inp.retroactivePenaltyRedefinitionDetrimental = .yes) :
    (evalArt7 r inp).status = .viol := by
  unfold evalArt7
  simp only [hc, Verdict.allOf, verdict_and_status]
  have h1 := evalArt7NullumCrimen_ne_conf inp
  have h2 := evalArt7NoHeavierPenalty_ne_conf inp
  have h3 : (evalArt7NoDetrimentalRedef inp).status = .viol := by
    simp [evalArt7NoDetrimentalRedef, hd, Verdict.mkViol]
  have h4 := evalArt7LexMitior_ne_conf r inp
  exact statusTag_and_viol_right h1
    (statusTag_and_viol_right h2 (statusTag_and_viol_left h3 h4))

/-- Theorem 44 (*Scoppola* [GC] reading sensitivity): Ignoring an intervening milder criminal
    law enacted before final judgment violates Art. 7 § 1 under `.scoppolaCanonical`, whereas
    it is `.sat` under the historical pre-2009 textual reading `.historicalPre2009Textual`. -/
theorem art7_lex_mitior_reading_sensitivity :
    let lexMitiorCase : Art7Input :=
      { criminalConvictionOrPenaltyImposed := .yes
        offenceDefinedByNationalOrIntlLawAtCommission := .yes
        offenceAccessibleAndForeseeableAtCommission := .yes
        retroactiveExtensionByAnalogy := .no
        penaltyApplicableAtCommission := 600
        penaltyImposed := 600
        retroactivePenaltyRedefinitionDetrimental := .no
        milderLawEnactedBeforeFinalJudgment := true
        milderLawPenalty := some 360 }
    (evalArt7 r_canonical lexMitiorCase).status = .viol ∧
    (evalArt7 r_preScoppolaTextual lexMitiorCase).status = .sat := by
  decide

/-! ### 8. Landmark Strasbourg & Grand Chamber Case Theorems -/

/-- Theorem 45 (B5 — *Engel and Others v. the Netherlands*, 1976, § 85):
    Faithfully distinguishes applicant **Engel** (2 days' strict arrest — NOT sufficiently
    severe to engage the Art. 6 criminal limb) from applicants **Dona and Schul** (committal
    to a disciplinary unit for 3-4 months — engages the Art. 6 criminal limb under Criterion 3
    across ALL 16 readings despite domestic military-disciplinary classification). -/
theorem landmark_engel_and_others_v_netherlands_sec85 :
    let applicantEngelTwoDaysStrictArrest : Art6CriminalLimbInput :=
      { domesticClassificationCriminal := .no
        ruleOfGeneralApplication := .no
        punitiveAndDeterrentPurpose := .yes
        potentialPenaltySevere := .no }
    let applicantsDonaAndSchulDisciplinaryUnit : Art6CriminalLimbInput :=
      { domesticClassificationCriminal := .no
        ruleOfGeneralApplication := .no
        punitiveAndDeterrentPurpose := .yes
        potentialPenaltySevere := .yes }
    allReadings.all (fun r =>
      evalArt6CriminalLimb r applicantEngelTwoDaysStrictArrest ==
        .inapplicablePrereq "Art.6§1:not_criminal_charge_under_engel") = true ∧
    allReadings.all (fun r =>
      evalArt6CriminalLimb r applicantsDonaAndSchulDisciplinaryUnit == .applicable) = true := by
  decide

/-- Theorem 46 (*Jussila v. Finland* [GC], 2006): Tax surcharge classified as administrative
    in domestic law, imposed under a general tax rule with a punitive and deterrent purpose,
    engages Art. 6 § 1 criminal limb under Criterion 2 across ALL 16 readings even though
    the monetary penalty was minor. -/
theorem landmark_jussila_v_finland_gc :
    let jussilaFacts : Art6CriminalLimbInput :=
      { domesticClassificationCriminal := .no
        ruleOfGeneralApplication := .yes
        punitiveAndDeterrentPurpose := .yes
        potentialPenaltySevere := .no }
    allReadings.all (fun r => evalArt6CriminalLimb r jussilaFacts == .applicable) = true := by
  decide

/-- Theorem 47 (B3 — *Vilho Eskelinen* [GC], 2007 & *Grzęda v. Poland* [GC], 2022 § 292):
    - *Vilho Eskelinen*: police officers' wage-supplement dispute with domestic access to
      administrative courts falls within Art. 6 § 1 civil limb (Condition 1 not met).
    - *Grzęda* [GC] § 292: even where domestic law excludes judicial review implicitly or
      expressly, absence of objective justification in the State's interest keeps Art. 6 § 1
      civil limb applicable. -/
theorem landmark_vilho_eskelinen_and_grzeda_gc :
    let eskelinenFacts : Art6CivilLimbInput :=
      { arguableRightInDomesticLaw := .yes
        genuineAndSeriousDispute := .yes
        outcomeDirectlyDecisive := .yes
        rightHasAutonomousCivilCharacter := .yes
        isCivilServantDispute := true
        domesticLawExcludesCourtAccess := .no
        exclusionObjectivelyJustifiedInStateInterest := .unknown }
    let grzedaFacts : Art6CivilLimbInput :=
      { arguableRightInDomesticLaw := .yes
        genuineAndSeriousDispute := .yes
        outcomeDirectlyDecisive := .yes
        rightHasAutonomousCivilCharacter := .yes
        isCivilServantDispute := true
        domesticLawExcludesCourtAccess := .yes
        exclusionObjectivelyJustifiedInStateInterest := .no }
    evalArt6CivilLimb eskelinenFacts = .applicable ∧
    evalArt6CivilLimb grzedaFacts = .applicable := by
  decide

/-- Theorem 48 (*Guðmundur Andri Ástráðsson v. Iceland* [GC], 2020): Appointment of a
    Landsréttur judge in manifest breach of fundamental domestic appointment rules, without
    effective Supreme Court review and redress of the Convention issue, violates Art. 6 § 1
    "tribunal established by law" across ALL 16 readings. -/
theorem landmark_gudmundur_andri_astradsson_v_iceland_gc :
    let astradssonFacts : TribunalEstablishedByLawInput :=
      { statutoryLegalBasisExists := .yes
        manifestBreachOfDomesticLaw := .yes
        compatibleWithObjectAndPurposeArt6 := .no
        breachPertainsToFundamentalRule := .yes
        effectiveDomesticReviewAndRedress := .no }
    allReadings.all (fun r =>
      (evalArt6TribunalEstablishedByLaw r astradssonFacts).status == .viol) = true := by
  decide

/-- Theorem 49 (B7 — *Gäfgen v. Germany* [GC], 2010, §§ 166-178):
    - Real/physical evidence recovered via a non-torture Art. 3 threat of torture that had
      NO causal impact on the conviction or sentence (because of the applicant's fresh trial
      confession — actual *Gäfgen* holding) is `.sat` across ALL 16 readings.
    - By contrast, the same non-torture real/physical evidence WITH causal impact on
      conviction or sentence violates Art. 6 § 1 across ALL 16 readings. -/
theorem landmark_gafgen_v_germany_gc :
    let gafgenNoImpact : OverallFairnessInput :=
      { evidenceObtainedByTortureArt3 := .no
        statementsObtainedByInhumanOrDegradingTreatmentArt3 := .no
        realEvidenceObtainedByNonTortureArt3IllTreatment := .yes
        nonTortureRealEvidenceImpactedConvictionOrSentence := .no
        privilegeAgainstSelfIncrimination := .yes
        lawyerAccessRestricted := .no
        overallFairnessAssessed := .yes }
    let gafgenWithImpact : OverallFairnessInput :=
      { gafgenNoImpact with nonTortureRealEvidenceImpactedConvictionOrSentence := .yes }
    allReadings.all (fun r =>
      (evalArt6OverallFairnessAndLawyer r gafgenNoImpact).status == .sat) = true ∧
    allReadings.all (fun r =>
      (evalArt6OverallFairnessAndLawyer r gafgenWithImpact).status == .viol) = true := by
  decide

/-- Theorem 50 (*Salduz v. Turkey* [GC], 2008): Systemic statutory denial of access to a
    lawyer during police custody combined with reliance on the resulting incriminating
    statement to convict causes irretrievable prejudice and violates Art. 6 §§ 1 and 3(c)
    across ALL 16 readings. -/
theorem landmark_salduz_v_turkey_gc :
    let salduzFacts : OverallFairnessInput :=
      { evidenceObtainedByTortureArt3 := .no
        statementsObtainedByInhumanOrDegradingTreatmentArt3 := .no
        realEvidenceObtainedByNonTortureArt3IllTreatment := .no
        privilegeAgainstSelfIncrimination := .no
        lawyerAccessRestricted := .yes
        compellingReasonsForRestriction := .no
        irretrievablePrejudiceCaused := .yes
        strictScrutinyStateDemonstratedOverallFairness := .no
        overallFairnessAssessed := .no }
    allReadings.all (fun r =>
      (evalArt6OverallFairnessAndLawyer r salduzFacts).status == .viol) = true := by
  decide

/-- Theorem 51 (*Ibrahim and Others v. the United Kingdom* [GC], 2016 — first three applicants):
    Temporary safety-interview delay of lawyer access justified by compelling reasons (urgent
    threat of further bombings) with overall fairness of the trial preserved is `.sat`
    across ALL 16 readings. -/
theorem landmark_ibrahim_v_uk_gc_compelling_reasons_sat :
    let ibrahimFirstThree : OverallFairnessInput :=
      { evidenceObtainedByTortureArt3 := .no
        statementsObtainedByInhumanOrDegradingTreatmentArt3 := .no
        realEvidenceObtainedByNonTortureArt3IllTreatment := .no
        privilegeAgainstSelfIncrimination := .yes
        lawyerAccessRestricted := .yes
        compellingReasonsForRestriction := .yes
        irretrievablePrejudiceCaused := .no
        overallFairnessAssessed := .yes }
    allReadings.all (fun r =>
      (evalArt6OverallFairnessAndLawyer r ibrahimFirstThree).status == .sat) = true := by
  decide

/-- Theorem 52 (B7 & B11 — *Beuze v. Belgium* [GC], 2018 & `SalduzIbrahimReading` sensitivity):
    1. Actual *Beuze* holding: general mandatory statutory restriction on lawyer access
       without compelling reasons, where overall fairness fails strict scrutiny, violates
       Art. 6 §§ 1 and 3(c) across ALL 16 readings.
    2. Mutation-resistant `evalArt6Full` strict-scrutiny check: even when ordinary
       `overallFairnessAssessed := .yes` and all other Art. 6 § 1, § 2, § 3 guarantees
       are satisfied, `strictScrutinyStateDemonstratedOverallFairness := .no` (with no
       compelling reasons) STILL causes `evalArt6Full r_canonical` to return `.viol`
       (whereas flipping strict scrutiny to `.yes` returns `.sat`).
    3. Strict-scrutiny open-texture divergence: when compelling reasons are absent and
       strict scrutiny is undetermined (`.unknown`), `r_salduzStrict` yields `.viol`
       whereas `r_canonical` yields `.undet` with distinct
       `ibrahim_beuze_strict_scrutiny_overall_fairness` open texture (zero duplicate
       `overallFairnessArt6` entries!).
    4. Strict-scrutiny compliance divergence: when compelling reasons are absent yet the
       State convincingly demonstrates overall fairness under strict scrutiny (`.yes`),
       `r_canonical` returns `.sat` whereas `r_salduzStrict` returns `.viol`. -/
theorem landmark_beuze_v_belgium_gc_and_reading_sensitivity :
    let beuzeActualViol : OverallFairnessInput :=
      { evidenceObtainedByTortureArt3 := .no
        statementsObtainedByInhumanOrDegradingTreatmentArt3 := .no
        realEvidenceObtainedByNonTortureArt3IllTreatment := .no
        privilegeAgainstSelfIncrimination := .yes
        lawyerAccessRestricted := .yes
        compellingReasonsForRestriction := .no
        irretrievablePrejudiceCaused := .no
        strictScrutinyStateDemonstratedOverallFairness := .no
        overallFairnessAssessed := .no }
    let beuzeStrictScrutinyFailOnly : OverallFairnessInput :=
      { beuzeActualViol with
        strictScrutinyStateDemonstratedOverallFairness := .no
        overallFairnessAssessed := .yes }
    let beuzeStrictScrutinyUndet : OverallFairnessInput :=
      { beuzeActualViol with
        strictScrutinyStateDemonstratedOverallFairness := .unknown
        overallFairnessAssessed := .yes }
    let beuzeStrictScrutinySat : OverallFairnessInput :=
      { beuzeActualViol with
        strictScrutinyStateDemonstratedOverallFairness := .yes
        overallFairnessAssessed := .yes }
    let beuzeFullStrictScrutinyFail : Art6FullInput :=
      { civilLimb :=
          { arguableRightInDomesticLaw := .no
            genuineAndSeriousDispute := .no
            outcomeDirectlyDecisive := .no
            rightHasAutonomousCivilCharacter := .no }
        criminalLimb :=
          { domesticClassificationCriminal := .yes
            ruleOfGeneralApplication := .yes
            punitiveAndDeterrentPurpose := .yes
            potentialPenaltySevere := .yes }
        tribunalEstablishedByLaw :=
          { statutoryLegalBasisExists := .yes
            manifestBreachOfDomesticLaw := .no
            compatibleWithObjectAndPurposeArt6 := .yes
            breachPertainsToFundamentalRule := .no
            effectiveDomesticReviewAndRedress := .yes }
        independenceImpartiality :=
          { independentFromExecutiveAndParties := .yes
            subjectiveImpartialityPresumedIntact := .yes
            objectiveImpartialitySatisfied := .yes }
        accessToCourt :=
          { limitationImposed := .no }
        reasonableTimePublicity :=
          { reasonableTimeSatisfied := .yes
            judgmentPronouncedPublicly := .yes
            pressOrPublicExcludedFromTrial := .no }
        overallFairness := beuzeStrictScrutinyFailOnly
        presumptionOfInnocence :=
          { burdenOfProofAndReasonablePresumptions := .yes
            noPrematureOfficialDeclarationOfGuilt := .yes
            linkedPostAcquittalOrDiscontinuanceImputation := .no }
        minimumDefenceRights :=
          { promptDetailedAccusationInfo := .yes
            adequateTimeAndFacilities := .yes
            effectiveLegalAssistanceOrChoice := .yes
            witnessExamination :=
              { absentOrUntestedWitnessUsed := .no
                defenceWitnessEqualityRespected := .yes }
            accusedUnderstandsCourtLanguage := .yes } }
    let beuzeFullStrictScrutinyPass : Art6FullInput :=
      { beuzeFullStrictScrutinyFail with overallFairness := beuzeStrictScrutinySat }
    let vUndet := evalArt6OverallFairnessAndLawyer r_canonical beuzeStrictScrutinyUndet
    let vFullFail := evalArt6Full r_canonical beuzeFullStrictScrutinyFail
    allReadings.all (fun r =>
      (evalArt6OverallFairnessAndLawyer r beuzeActualViol).status == .viol) = true ∧
    vFullFail.status = .viol ∧
    "Art.6§1+3c:overall_unfairness_under_strict_scrutiny_ibrahim_beuze" ∈ vFullFail.violations ∧
    (evalArt6Full r_canonical beuzeFullStrictScrutinyPass).status = .sat ∧
    vUndet.status = .undet ∧
    vUndet.uncertain = [.openTexture (.custom "ibrahim_beuze_strict_scrutiny_overall_fairness")] ∧
    (evalArt6OverallFairnessAndLawyer r_salduzStrict beuzeStrictScrutinyUndet).status = .viol ∧
    (evalArt6OverallFairnessAndLawyer r_canonical beuzeStrictScrutinySat).status = .sat ∧
    (evalArt6OverallFairnessAndLawyer r_salduzStrict beuzeStrictScrutinySat).status = .viol := by
  decide

/-- Theorem 53 (*Scoppola v. Italy (no. 2)* [GC], 2009): Imposing life imprisonment (modeled
    as 600 scale units) when an intervening statutory provision enacted before final judgment
    provided a milder 30-year penalty (360 units) violates Art. 7 § 1 under `r_canonical`. -/
theorem landmark_scoppola_v_italy_no2_gc :
    let scoppolaFacts : Art7Input :=
      { criminalConvictionOrPenaltyImposed := .yes
        offenceDefinedByNationalOrIntlLawAtCommission := .yes
        offenceAccessibleAndForeseeableAtCommission := .yes
        retroactiveExtensionByAnalogy := .no
        penaltyApplicableAtCommission := 600
        penaltyImposed := 600
        retroactivePenaltyRedefinitionDetrimental := .no
        milderLawEnactedBeforeFinalJudgment := true
        milderLawPenalty := some 360 }
    (evalArt7 r_canonical scoppolaFacts).status = .viol ∧
    (evalArt7 r_canonical { scoppolaFacts with penaltyImposed := 360 }).status = .sat := by
  decide

/-- Theorem 54 (B10 — *Maktouf and Damjanović v. Bosnia and Herzegovina* [GC], 2013):
    Applying the 2003 Criminal Code (statutory minimum 10 years = 120 months) retroactively
    instead of the 1976 SFRY Criminal Code (statutory minimum 5 years = 60 months, max 15
    years = 180 months) violates Art. 7 § 1 across ALL 16 readings when the circumstances
    created a concrete real possibility of a milder sentence under the 1976 Code
    (`concreteRealPossibilityOfMilderSentenceUnderPriorLaw := .yes`) — even though the
    imposed 11-year sentence (132 months) falls within the overlap of both ranges.
    By contrast, absent concrete sentencing disadvantage (`.no`), Art. 7 is `.sat`, and
    when undetermined (`.unknown`), it yields evaluative `openTexture`. -/
theorem landmark_maktouf_and_damjanovic_v_bosnia_gc :
    let damjanovicFacts : Art7Input :=
      { criminalConvictionOrPenaltyImposed := .yes
        offenceDefinedByNationalOrIntlLawAtCommission := .yes
        offenceAccessibleAndForeseeableAtCommission := .yes
        retroactiveExtensionByAnalogy := .no
        penaltyApplicableAtCommission := 180
        statutoryMinPenaltyAtCommission := some 60
        statutoryMinPenaltyApplied := some 120
        concreteRealPossibilityOfMilderSentenceUnderPriorLaw := .yes
        penaltyImposed := 132
        retroactivePenaltyRedefinitionDetrimental := .no }
    let noConcreteRiskFacts : Art7Input :=
      { damjanovicFacts with concreteRealPossibilityOfMilderSentenceUnderPriorLaw := .no }
    let unknownConcreteRiskFacts : Art7Input :=
      { damjanovicFacts with concreteRealPossibilityOfMilderSentenceUnderPriorLaw := .unknown }
    allReadings.all (fun r => (evalArt7 r damjanovicFacts).status == .viol) = true ∧
    "Art7_1+Maktouf:higher_statutory_minimum_real_risk_of_harsher_sentence" ∈
      (evalArt7 r_canonical damjanovicFacts).violations ∧
    allReadings.all (fun r => (evalArt7 r noConcreteRiskFacts).status == .sat) = true ∧
    (evalArt7 r_canonical unknownConcreteRiskFacts).status = .undet ∧
    UncertaintyItem.openTexture (.custom "art7_maktouf_concrete_sentencing_disadvantage") ∈
      (evalArt7 r_canonical unknownConcreteRiskFacts).uncertain := by
  decide

/-- Theorem 55 (*Del Río Prada v. Spain* [GC], 2013): Retroactive application of the 2006
    "Parot doctrine" re-interpreting remission-of-sentence rules so as to extend actual
    detention by nearly nine years redefined the scope of the penalty itself and violated
    Art. 7 § 1 across ALL 16 readings. -/
theorem landmark_del_rio_prada_v_spain_gc :
    let delRioPradaFacts : Art7Input :=
      { criminalConvictionOrPenaltyImposed := .yes
        offenceDefinedByNationalOrIntlLawAtCommission := .yes
        offenceAccessibleAndForeseeableAtCommission := .yes
        retroactiveExtensionByAnalogy := .no
        penaltyApplicableAtCommission := 360
        penaltyImposed := 360
        retroactivePenaltyRedefinitionDetrimental := .yes }
    allReadings.all (fun r => (evalArt7 r delRioPradaFacts).status == .viol) = true := by
  decide

/-- Theorem 56 (B1 — *Kononov v. Latvia* [GC], 2010): Conviction for 1944 war crimes that
    were ALREADY criminal and sufficiently accessible and foreseeable under international
    humanitarian law (1907 Hague Convention / laws and customs of war) at the time of
    commission satisfies Art. 7 § 1 (with Art. 7 § 2 as contextual clarification) across
    ALL 16 readings. -/
theorem landmark_kononov_v_latvia_gc :
    let kononovFacts : Art7Input :=
      { criminalConvictionOrPenaltyImposed := .yes
        offenceDefinedByNationalOrIntlLawAtCommission := .yes
        offenceAccessibleAndForeseeableAtCommission := .yes
        retroactiveExtensionByAnalogy := .no
        penaltyApplicableAtCommission := 72
        penaltyImposed := 20
        retroactivePenaltyRedefinitionDetrimental := .no
        art7_2Category := .warCrimeUnderCustomaryIntlLaw
        art7_2ForeseeableAtCommission := .yes }
    allReadings.all (fun r => (evalArt7 r kononovFacts).status == .sat) = true := by
  decide

/-- Theorem 57 (B1 — *Vasiliauskas v. Lithuania* [GC], 2015): Conviction for 1953 genocide
    of political groups, which was NOT defined or foreseeable under the 1948 Genocide
    Convention or customary international law at the time, violates Article 7 across ALL
    16 readings — and Art. 7 § 2 cannot rescue it. -/
theorem landmark_vasiliauskas_v_lithuania_gc :
    let vasiliauskasFacts : Art7Input :=
      { criminalConvictionOrPenaltyImposed := .yes
        offenceDefinedByNationalOrIntlLawAtCommission := .no
        offenceAccessibleAndForeseeableAtCommission := .no
        retroactiveExtensionByAnalogy := .no
        penaltyApplicableAtCommission := 72
        penaltyImposed := 72
        retroactivePenaltyRedefinitionDetrimental := .no
        art7_2Category := .genocideRecognisedAtTime
        art7_2ForeseeableAtCommission := .no }
    allReadings.all (fun r => (evalArt7 r vasiliauskasFacts).status == .viol) = true := by
  decide

end Echr.Reasoning.Articles6and7Defeasible

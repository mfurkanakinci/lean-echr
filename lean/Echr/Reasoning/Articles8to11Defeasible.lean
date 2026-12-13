/-
  Echr/Reasoning/Articles8to11Defeasible.lean
  Module M8 of `lean-echr` (Rev 2): Qualified Rights Architecture (Articles 8, 9, 10, 11 ECHR),
  Closed Legitimate Aim Lists, Article 9 Forum Internum Absoluteness (post *Campbell and Cosans* /
  *Eweida* cogency threshold), Art. 9 *Eweida* / Chaplin Preventive Health-Safety vs Third-Party Harm,
  Art. 8 Targeted (*Roman Zakharov* [GC]) vs Bulk (*Big Brother Watch* [GC]) Surveillance Quality-of-Law,
  Art. 8 Positive Obligation vs Art. 18 Predominant Ulterior Purpose (*Merabishvili* [GC]),
  Art. 10 Category-Independent Art. 17 Abuse Gate (*Garaudy* / *Perincek* [GC]),
  *Delfi* [GC] Intermediary Liability & *Magyar Helsinki Bizottsag* [GC] Access-to-Information Criteria,
  Art. 11 Peaceful Assembly Separation (*Kudrevicius* [GC]) & Art. 11 § 2 Sentence 2 Public-Service
  Restrictions (*Demir and Baykara* [GC]), Horizontal Art. 8 vs Art. 10 Normative Collision Balancing
  (*Von Hannover (no. 2)* [GC] / *Axel Springer* [GC]), and a 16-Reading Interpretive Coordinate Space
  (Lean 4, zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).

  Verbatim treaty anchors verified against `echr/data/corpus/convention_eng.txt`:
    - Art. 8 § 1–2 (lines 254–264): private life, family life, home, correspondence;
      6 closed-list aims ("in accordance with the law"):
        1. national security
        2. public safety
        3. the economic well-being of the country
        4. prevention of disorder or crime
        5. protection of health or morals
        6. protection of the rights and freedoms of others
    - Art. 9 § 1–2 (lines 266–277): thought, conscience, religion;
      SHARP BIFURCATION (once the *Campbell and Cosans* / *Eweida* cogency threshold is met):
        * forum internum (holding / changing religion or belief): STRICTLY ABSOLUTE
          (Art. 9 § 2 applies solely to "Freedom to manifest one's religion or beliefs")
        * forum externum (manifestation in worship, teaching, practice, observance):
          4 closed-list aims ("prescribed by law"):
            1. public safety
            2. protection of public order
            3. protection of health or morals
            4. protection of the rights and freedoms of others
          NOTE: NO national security (*Nolan and K. v. Russia* § 73),
                NO economic well-being of the country, NO territorial integrity!
    - Art. 10 § 1–2 (lines 288–315): freedom of expression;
      Art. 10 § 1 sentence 3: licensing of broadcasting, television or cinema enterprises;
      Art. 10 § 2: 8 closed-list aims ("prescribed by law"; 9 purposes incl. § 1 s.3):
        1. national security
        2. territorial integrity
        3. public safety
        4. prevention of disorder or crime
        5. protection of health or morals
        6. protection of the reputation or rights of others
        7. preventing the disclosure of information received in confidence
        8. maintaining the authority and impartiality of the judiciary
      NOTE: NO economic well-being of the country!
    - Art. 11 § 1–2 (lines 317–329): peaceful assembly & association (incl. trade unions);
      Art. 11 § 2 sentence 1: 5 closed-list aims ("prescribed by law"):
        1. national security
        2. public safety
        3. prevention of disorder or crime
        4. protection of health or morals
        5. protection of the rights and freedoms of others
      Art. 11 § 2 sentence 2: lawful restrictions on members of the armed forces,
      of the police, or of the administration of the State (*Demir and Baykara* [GC];
      ECtHR Art. 11 Guide §§ 302–305: still require a legitimate aim, pressing social need,
      and proportionality in addition to preserving the very essence of the right).
      NOTE: NO economic well-being of the country, NO territorial integrity!
    - Art. 17 (lines 397–409): prohibition of abuse of rights (*Garaudy*, *Perincek* [GC] § 114:
      extraordinary guillotine applicable independent of speech category only where expression
      unmistakably aims at destruction of Convention rights; otherwise examine under Art. 10 § 2).
    - Art. 18 (lines 411–415): limitation on use of restrictions on rights (*Merabishvili* [GC]
      §§ 45–48, 287–305: requires both an actual restriction on a right AND a predominant
      ulterior purpose).
    - Horizontal conflict Art. 8 vs Art. 10: *Von Hannover (no. 2)* [GC] §§ 107–113,
      *Axel Springer* [GC] §§ 89–95.
-/

import Echr.Core.Verdict
import Echr.Core.Defeasible

namespace Echr.Reasoning.Articles8to11Defeasible

open Echr.Core.Verdict
open Echr.Core.Defeasible

/-! ### 1. 16-Reading Interpretive Coordinate Space (`2^4 = 16` readings) -/

/-- Four orthogonal Strasbourg interpretive coordinates for Arts. 8–11 (`2^4 = 16` readings).
    No interpretive coordinate can ever override explicit treaty text:
      - Art. 9 § 1 *forum internum* remains strictly absolute (once the cogency threshold is met)
        across all 16 readings.
      - The closed legitimate-aim lists of Arts. 8 § 2, 9 § 2, 10 § 2, and 11 § 2
        remain invariant across all 16 readings. -/
structure Articles8to11Reading where
  /-- Axis 1 (Art. 8): Strict Strasbourg scrutiny on surveillance safeguards, positive-obligation
      proportionality, and privacy-protective horizontal balancing (*Roman Zakharov* [GC],
      *Big Brother Watch* [GC]) vs wider national margin on positive-obligation fair balance. -/
  strictArt8SurveillanceAndPositiveReview   : Bool
  /-- Axis 2 (Art. 9 *forum externum*): Narrow margin requiring aim-scoped concrete safety/health
      risk (*Eweida* — Chaplin) or concrete third-party harm (*Eweida*) vs wider margin for
      public-space neutrality (*S.A.S. v. France* [GC]). -/
  narrowArt9ManifestationMargin             : Bool
  /-- Axis 3 (Art. 10): Heightened "most careful scrutiny" for political/public-interest press,
      presumption against prior restraint / chilling sanctions (*Handyside*, *Sunday Times*,
      *Magyar Helsinki Bizottsag* [GC]), and full four-factor *Delfi*/*MTE* intermediary scrutiny
      vs wider margin on intermediary/reputational liability (*Delfi* [GC]). -/
  strictArt10PressAndPublicInterestScrutiny : Bool
  /-- Axis 4 (Art. 11): High tolerance for peaceful assembly minor disruption and broad trade-union
      protection (*Kudrevicius* [GC], *Demir and Baykara* [GC]) vs wider public-order margin. -/
  broadArt11AssemblyAndUnionProtection      : Bool
  deriving DecidableEq, Repr

/-- Mainstream Grand Chamber baseline reading. -/
def r_orthodox : Articles8to11Reading := ⟨true, false, true, true⟩

/-- Maximal Strasbourg scrutiny reading across all four axes. -/
def r_strictRights : Articles8to11Reading := ⟨true, true, true, true⟩

/-- Widest national margin of appreciation reading across all four axes. -/
def r_wideMargin : Articles8to11Reading := ⟨false, false, false, false⟩

/-- Deterministic enumeration of all `2^4 = 16` interpretive readings. -/
def allReadings : List Articles8to11Reading :=
  [false, true].flatMap fun a8 =>
    [false, true].flatMap fun a9 =>
      [false, true].flatMap fun a10 =>
        [false, true].map fun a11 =>
          ⟨a8, a9, a10, a11⟩

/-! ### 2. Unified Legitimate Aim Enum & Exact Per-Article Closed Membership Predicates -/

/-- Unified catalog of candidate legitimate aims across Articles 8, 9, 10, and 11 ECHR,
    preserving the exact verbatim distinctions in the Convention text. -/
inductive CandidateLegitimateAim where
  | nationalSecurity
  | territorialIntegrity
  | publicSafety
  | economicWellBeingOfCountry
  | preventionOfDisorderOrCrime
  | protectionOfPublicOrder
  | protectionOfHealthOrMorals
  | protectionOfRightsAndFreedomsOfOthers
  | protectionOfReputationOrRightsOfOthers
  | preventingDisclosureOfConfidentialInfo
  | maintainingAuthorityImpartialityOfJudiciary
  | broadcastingTelevisionCinemaLicensing
  | unlistedAdministrativeOrPoliticalAim
  deriving DecidableEq, Repr

/-- Complete deterministic list of all 13 `CandidateLegitimateAim` constructors. -/
def allCandidateAims : List CandidateLegitimateAim := [
  .nationalSecurity,
  .territorialIntegrity,
  .publicSafety,
  .economicWellBeingOfCountry,
  .preventionOfDisorderOrCrime,
  .protectionOfPublicOrder,
  .protectionOfHealthOrMorals,
  .protectionOfRightsAndFreedomsOfOthers,
  .protectionOfReputationOrRightsOfOthers,
  .preventingDisclosureOfConfidentialInfo,
  .maintainingAuthorityImpartialityOfJudiciary,
  .broadcastingTelevisionCinemaLicensing,
  .unlistedAdministrativeOrPoliticalAim
]

/-- Qualified-right article selector for cross-article membership queries. -/
inductive QualifiedArticle where
  | art8
  | art9
  | art10
  | art11
  deriving DecidableEq, Repr

/-- Art. 8 § 2 exhaustive closed list (exact 6 aims, `convention_eng.txt` lines 258–264). -/
def art8AllowedAim : CandidateLegitimateAim → Bool
  | .nationalSecurity                      => true
  | .publicSafety                          => true
  | .economicWellBeingOfCountry            => true
  | .preventionOfDisorderOrCrime           => true
  | .protectionOfHealthOrMorals            => true
  | .protectionOfRightsAndFreedomsOfOthers => true
  | _                                      => false

/-- Art. 9 § 2 exhaustive closed list (exact 4 aims, `convention_eng.txt` lines 273–277).
    Deliberately OMITS `nationalSecurity` (*Nolan and K. v. Russia* § 73),
    `economicWellBeingOfCountry`, and `territorialIntegrity`. -/
def art9AllowedAim : CandidateLegitimateAim → Bool
  | .publicSafety                          => true
  | .protectionOfPublicOrder               => true
  | .protectionOfHealthOrMorals            => true
  | .protectionOfRightsAndFreedomsOfOthers => true
  | _                                      => false

/-- Art. 10 § 2 exhaustive closed list (exact 8 aims, `convention_eng.txt` lines 307–315).
    Deliberately OMITS `economicWellBeingOfCountry`. -/
def art10AllowedAim : CandidateLegitimateAim → Bool
  | .nationalSecurity                           => true
  | .territorialIntegrity                       => true
  | .publicSafety                               => true
  | .preventionOfDisorderOrCrime                => true
  | .protectionOfHealthOrMorals                 => true
  | .protectionOfReputationOrRightsOfOthers     => true
  | .preventingDisclosureOfConfidentialInfo     => true
  | .maintainingAuthorityImpartialityOfJudiciary => true
  | _                                           => false

/-- Art. 10 § 2 closed list augmented by the separate Art. 10 § 1 sentence 3
    broadcasting, television, and cinema licensing purpose (9 total Art. 10 purposes;
    still strictly OMITS `economicWellBeingOfCountry`). -/
def art10PermittedAimOrLicensing (aim : CandidateLegitimateAim) : Bool :=
  art10AllowedAim aim || (aim == .broadcastingTelevisionCinemaLicensing)

/-- Art. 11 § 2 sentence 1 exhaustive closed list (exact 5 aims, `convention_eng.txt`
    lines 322–327). Deliberately OMITS `economicWellBeingOfCountry` and
    `territorialIntegrity`. (Art. 11 § 2 sentence 2 special public-service restrictions
    layer *Demir and Baykara* essence protection on top of this three-stage test.) -/
def art11AllowedAim : CandidateLegitimateAim → Bool
  | .nationalSecurity                      => true
  | .publicSafety                          => true
  | .preventionOfDisorderOrCrime           => true
  | .protectionOfHealthOrMorals            => true
  | .protectionOfRightsAndFreedomsOfOthers => true
  | _                                      => false

/-- Dispatch per-article closed legitimate-aim membership predicate. -/
def allowedAimForArticle : QualifiedArticle → CandidateLegitimateAim → Bool
  | .art8  => art8AllowedAim
  | .art9  => art9AllowedAim
  | .art10 => art10AllowedAim
  | .art11 => art11AllowedAim

/-! ### 3. Article 8 — Private & Family Life, Home, Correspondence -/

/-- The four protected limbs in Art. 8 § 1 verbatim. -/
inductive Art8ProtectedLimb where
  | privateLife
  | familyLife
  | home
  | correspondence
  deriving DecidableEq, Repr

/-- Negative obligation (interference by public authority under Art. 8 § 2) vs
    positive obligation (fair balance between competing individual and community interests). -/
inductive Art8ObligationKind where
  | negativeInterference
  | positiveObligation
  deriving DecidableEq, Repr

/-- Secret surveillance regime profile distinguishing targeted interception
    (*Roman Zakharov v. Russia* [GC]) from bulk interception (*Big Brother Watch* [GC]). -/
inductive Art8SurveillanceProfile where
  | none
  | targetedInterception
  | bulkInterception
  deriving DecidableEq, Repr

/-- Input record for an Article 8 ECHR evaluation.
    All decisive surveillance safeguard fields default to `.unknown` so omitted evidence
    never silently defaults to compliant. Art. 18 fields separate the existence of a state
    restriction (`hasStateRestrictionForArt18`) from predominant ulterior purpose
    (`ulteriorPurposePredominant`) per *Merabishvili* [GC] §§ 45–48, 303–305. -/
structure Art8Input where
  limb                                  : Art8ProtectedLimb
  obligationKind                        : Art8ObligationKind
  withinProtectedScope                  : TriBool
  interferenceOrStateFailure            : TriBool
  domesticLegalBasis                    : TriBool
  lawAccessibleAndForeseeable           : TriBool
  surveillanceProfile                   : Art8SurveillanceProfile := .none
  /-- *Roman Zakharov* [GC] §§ 260–267: prior independent authorisation verifying
      reasonable suspicion and necessity for targeted secret surveillance. -/
  targetedReasonableSuspicionPriorAuth  : TriBool := .unknown
  /-- *Roman Zakharov* [GC] §§ 286–298: ex post notification (once compatible with security)
      and/or effective independent ex post remedy for targeted secret surveillance. -/
  targetedExPostNotificationAndRemedy   : TriBool := .unknown
  /-- *Big Brother Watch* [GC] §§ 347–364 / *Centrum for Rattvisa* [GC]: end-to-end
      safeguards across all stages of a bulk interception regime. -/
  bulkEndToEndSafeguards                : TriBool := .unknown
  invokedAim                            : CandidateLegitimateAim
  aimFactuallyGenuine                   : TriBool
  pressingSocialNeed                    : TriBool
  proportionateOrFairBalance            : TriBool
  /-- *Merabishvili* [GC] §§ 45–48, 287–292: whether an actual state restriction on the
      right exists (prerequisite for Art. 18 in the positive-obligation branch). -/
  hasStateRestrictionForArt18           : TriBool := .no
  /-- *Merabishvili* [GC] § 305: whether an ulterior purpose outside the Convention's
      permitted aims was predominant. -/
  ulteriorPurposePredominant            : TriBool := .no
  deriving DecidableEq, Repr

/-- Helper: evaluate Art. 18 in a positive-obligation context (*Merabishvili* [GC] §§ 45–48, 303–305).
    Art. 18 NEVER triggers without an actual restriction on a right AND predominant ulterior purpose. -/
def evalArt18PositiveObligationGuard (articleCode : String)
    (hasRestriction : TriBool) (ulteriorPredominant : TriBool) : Verdict :=
  match hasRestriction with
  | .no => Verdict.mkSat
  | .unknown =>
    match ulteriorPredominant with
    | .no => Verdict.mkSat
    | .yes | .unknown =>
      Verdict.mkMissing s!"{articleCode}+Art18:state_restriction_prerequisite_fact"
  | .yes =>
    match ulteriorPredominant with
    | .no => Verdict.mkSat
    | .yes => Verdict.mkViol s!"{articleCode}+Art18:predominant_ulterior_purpose_restriction"
    | .unknown => Verdict.mkOpenTexture .ulteriorPurposeProofArt18

/-- Evaluate Art. 8 secret-surveillance regime safeguards as an independent `Verdict`
    (factual prongs via `Verdict.requireFact`), combined with the base three-stage verdict
    via `Verdict.and` so `.viol` (e.g. unforeseeable law) ALWAYS dominates `.undet` and
    factual/evaluative uncertainties are preserved side-by-side. -/
def evalArt8SurveillanceSafeguards (inp : Art8Input) : Verdict :=
  match inp.surveillanceProfile with
  | .none => Verdict.mkSat
  | .targetedInterception =>
    let vPriorAuth :=
      Verdict.requireFact inp.targetedReasonableSuspicionPriorAuth
        "Art.8_Zakharov:no_reasonable_suspicion_prior_authorisation"
        "Art.8_Zakharov:targeted_prior_authorisation_fact"
    let vExPost :=
      Verdict.requireFact inp.targetedExPostNotificationAndRemedy
        "Art.8_Zakharov:no_ex_post_notification_or_remedy"
        "Art.8_Zakharov:targeted_ex_post_remedy_fact"
    vPriorAuth.and vExPost
  | .bulkInterception =>
    Verdict.requireFact inp.bulkEndToEndSafeguards
      "Art.8_BBW:no_bulk_end_to_end_safeguards"
      "Art.8_BBW:bulk_end_to_end_safeguards_fact"

/-- Evaluate Article 8 under reading `r`:
    - Negative obligation: checks interference consistency, evaluates `evalThreeStageInterference`
      with `inp.lawAccessibleAndForeseeable` untouched, and conjoins regime-specific surveillance
      safeguards (`evalArt8SurveillanceSafeguards`) via `Verdict.and` (so `.viol` always dominates
      `.undet` across all 16 readings).
    - Positive obligation: evaluates fair balance with reading-sensitive open texture
      (`.proportionalityStrictoSensu` vs `.marginOfAppreciation`) and guards Art. 18 strictly
      behind an actual state restriction + predominant ulterior purpose. -/
def evalArt8 (r : Articles8to11Reading) (inp : Art8Input) : Verdict :=
  match inp.withinProtectedScope with
  | .no => Verdict.mkSat
  | .unknown => Verdict.mkMissing "Art.8:protected_scope_fact"
  | .yes =>
    match inp.obligationKind with
    | .negativeInterference =>
      match inp.interferenceOrStateFailure with
      | .no =>
        if inp.hasStateRestrictionForArt18 == .yes then
          Verdict.mkMissing "Art.8:inconsistent_art18_restriction_without_interference"
        else
          Verdict.mkSat
      | .unknown => Verdict.mkMissing "Art.8:interference_fact"
      | .yes =>
        let vBase := evalThreeStageInterference {
          articleCode                 := "Art.8"
          interference                := .yes
          domesticLegalBasis          := inp.domesticLegalBasis
          lawAccessibleAndForeseeable := inp.lawAccessibleAndForeseeable
          aimInArticleClosedList      := art8AllowedAim inp.invokedAim
          aimFactuallyGenuine         := inp.aimFactuallyGenuine
          pressingSocialNeed          := inp.pressingSocialNeed
          proportionateMeasure        := inp.proportionateOrFairBalance
          ulteriorPurposeArt18        := inp.ulteriorPurposePredominant
        }
        let vSurv := evalArt8SurveillanceSafeguards inp
        vBase.and vSurv
    | .positiveObligation =>
      match inp.interferenceOrStateFailure with
      | .no =>
        evalArt18PositiveObligationGuard "Art.8"
          inp.hasStateRestrictionForArt18 inp.ulteriorPurposePredominant
      | .unknown =>
        (Verdict.mkMissing "Art.8:positive_obligation_failure_fact").and
          (evalArt18PositiveObligationGuard "Art.8"
            inp.hasStateRestrictionForArt18 inp.ulteriorPurposePredominant)
      | .yes =>
        let openReason : OpenTextureReason :=
          if r.strictArt8SurveillanceAndPositiveReview then .proportionalityStrictoSensu
          else .marginOfAppreciation
        let vBalance :=
          Verdict.requireEvaluative inp.proportionateOrFairBalance
            "Art.8:positive_obligation_fair_balance_breach"
            openReason
        let vArt18 :=
          evalArt18PositiveObligationGuard "Art.8"
            inp.hasStateRestrictionForArt18 inp.ulteriorPurposePredominant
        vBalance.and vArt18

/-! ### 4. Article 9 — Thought, Conscience, and Religion (`forumInternum` vs `forumExternum`) -/

/-- The four verbatim forms of manifestation in Art. 9 § 1. -/
inductive ManifestationForm where
  | worship
  | teaching
  | practice
  | observance
  deriving DecidableEq, Repr

/-- Sharp structural bifurcation of Article 9 ECHR (once the *Campbell and Cosans* /
    *Eweida* § 81 cogency, seriousness, cohesion, and importance threshold is satisfied):
    - `forumInternum` (holding or changing thought, conscience, religion or belief):
      STRICTLY ABSOLUTE — Art. 9 § 2 limitations NEVER apply (*Kokkinakis*, *Ivanova*).
    - `forumExternum` (manifesting religion or beliefs):
      QUALIFIED under Art. 9 § 2's 4-aim closed list (NO national security!). -/
inductive Art9Dimension where
  | forumInternum
  | forumExternum (form : ManifestationForm)
  deriving DecidableEq, Repr

/-- Input record for an Article 9 ECHR evaluation.
    Decisive factual fields (`cogencySeriousnessCohesion`, `concreteThirdPartyHarmShown`,
    `concreteSafetyOrHealthRisk`) default to `.unknown` so omitted evidence never silently
    defaults to compliant. -/
structure Art9Input where
  dimension                   : Art9Dimension
  /-- *Campbell and Cosans* / *Eweida* § 81 threshold: belief attains sufficient cogency,
      seriousness, cohesion, and importance. *Forum internum* absoluteness attaches once
      this threshold is met (`= .yes`). -/
  cogencySeriousnessCohesion  : TriBool := .unknown
  interferenceOrCoercion      : TriBool
  domesticLegalBasis          : TriBool
  lawAccessibleAndForeseeable : TriBool
  invokedAim                  : CandidateLegitimateAim
  aimFactuallyGenuine         : TriBool
  pressingSocialNeed          : TriBool
  proportionateMeasure        : TriBool
  /-- Whether concrete harm/encroachment on rights of others was shown (*Eweida* corporate
      uniform policy vs *S.A.S. v. France* [GC]). Scoped to rights-of-others / public-order aims. -/
  concreteThirdPartyHarmShown : TriBool := .unknown
  /-- Whether a concrete *risk* to health or safety was shown (*Eweida* — Chaplin hospital
      hygiene / clinical safety). Scoped to `publicSafety` and `protectionOfHealthOrMorals`,
      allowing proportionate preventive measures even without actual realized harm. -/
  concreteSafetyOrHealthRisk  : TriBool := .unknown
  ulteriorPurposeArt18        : TriBool := .no
  deriving DecidableEq, Repr

/-- Evaluate Article 9 under reading `r`:
    - First checks the *Campbell and Cosans* / *Eweida* cogency threshold.
    - Once met (`cogencySeriousnessCohesion = .yes`), `forumInternum` coercion is unconditionally
      `.viol` — Art. 9 § 2 never applies.
    - `forumExternum` runs `evalThreeStageInterference` using `art9AllowedAim` AND conjoins the
      aim-scoped factual evidence verdict under Axis 2 via `Verdict.and` (keeping factual
      `missingFact` separate from evaluative `openTexture`). -/
def evalArt9 (r : Articles8to11Reading) (inp : Art9Input) : Verdict :=
  match inp.cogencySeriousnessCohesion with
  | .no => Verdict.mkSat
  | .unknown => Verdict.mkMissing "Art.9:belief_cogency_threshold_fact"
  | .yes =>
    match inp.dimension with
    | .forumInternum =>
      -- STRICTLY ABSOLUTE once the Campbell & Cosans / Eweida cogency threshold is met:
      -- Art. 9 § 2 limitations NEVER apply to forum internum.
      match inp.interferenceOrCoercion with
      | .no => Verdict.mkSat
      | .unknown => Verdict.mkMissing "Art.9:forum_internum_coercion_fact"
      | .yes => Verdict.mkViol "Art.9_1:absolute_forum_internum_coercion"
    | .forumExternum _ =>
      match inp.interferenceOrCoercion with
      | .no => Verdict.mkSat
      | .unknown => Verdict.mkMissing "Art.9:interference_fact"
      | .yes =>
        let vBase := evalThreeStageInterference {
          articleCode                 := "Art.9"
          interference                := .yes
          domesticLegalBasis          := inp.domesticLegalBasis
          lawAccessibleAndForeseeable := inp.lawAccessibleAndForeseeable
          aimInArticleClosedList      := art9AllowedAim inp.invokedAim
          aimFactuallyGenuine         := inp.aimFactuallyGenuine
          pressingSocialNeed          := inp.pressingSocialNeed
          proportionateMeasure        := inp.proportionateMeasure
          ulteriorPurposeArt18        := inp.ulteriorPurposeArt18
        }
        let vAimScopedEvidence : Verdict :=
          if !r.narrowArt9ManifestationMargin then
            Verdict.mkSat
          else
            match inp.invokedAim with
            | .publicSafety | .protectionOfHealthOrMorals =>
              -- Preventive health/safety (*Eweida* — Chaplin): concrete risk suffices
              -- even without actual realized harm to third parties.
              Verdict.requireFact inp.concreteSafetyOrHealthRisk
                "Art.9_Eweida_Chaplin:no_concrete_safety_or_health_risk"
                "Art.9_Eweida_Chaplin:concrete_safety_or_health_risk_fact"
            | .protectionOfRightsAndFreedomsOfOthers | .protectionOfPublicOrder =>
              -- Non-safety rights-of-others / public-order (*Eweida* vs *S.A.S.*):
              -- narrow margin requires concrete third-party harm/encroachment.
              Verdict.requireFact inp.concreteThirdPartyHarmShown
                "Art.9_Eweida:no_concrete_third_party_harm_shown"
                "Art.9_Eweida:concrete_third_party_harm_fact"
            | _ =>
              -- Unlisted aim already yields `.viol` inside `vBase`.
              Verdict.mkSat
        vBase.and vAimScopedEvidence

/-! ### 5. Article 10 — Freedom of Expression, Press Protection, *Delfi* [GC],
        *Magyar Helsinki* [GC], Licensing & Category-Independent Art. 17 Gate -/

/-- The four *Magyar Helsinki Bizottsag v. Hungary* [GC] (§§ 157–170) threshold criteria
    governing whether Art. 10 § 1 encompasses a right of access to State-held information.
    All four fields default to `.unknown`. -/
structure MagyarHelsinkiCriteria where
  purposeOfRequestContributesToPublicDebate : TriBool := .unknown
  natureOfInfoMeetsPublicInterestTest       : TriBool := .unknown
  roleOfApplicantSocialWatchdog             : TriBool := .unknown
  informationReadyAndAvailable              : TriBool := .unknown
  deriving DecidableEq, Repr

/-- The four *Delfi AS v. Estonia* [GC] (§§ 142–162) factors governing internet-portal
    intermediary liability for third-party user comments under Art. 10 § 2.
    All four fields default to `.unknown`. -/
structure DelfiIntermediaryCriteria where
  contextManifestlyUnlawfulHateOrViolence    : TriBool := .unknown
  intermediaryPreventiveMeasuresInsufficient : TriBool := .unknown
  actualAuthorLiabilityUnfeasible            : TriBool := .unknown
  sanctionModerateNotChilling                : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Doctrinal speech categories governing Strasbourg margin, *Magyar Helsinki* [GC] access
    threshold, and *Delfi* [GC] intermediary-liability scrutiny.
    NOTE: Art. 17 (`art17DestructionOfRightsAimed`) is evaluated INDEPENDENTLY of
    `speechCategory` (*Perincek* [GC] § 114). -/
inductive Art10SpeechCategory where
  /-- Political debate, investigative journalism, and public-watchdog reporting
      (*Handyside*, *Sunday Times*). -/
  | politicalOrPublicInterestPress
  /-- Public-watchdog request for access to State-held information
      (*Magyar Helsinki Bizottsag v. Hungary* [GC] §§ 157–170). -/
  | publicInterestAccessToInformation (criteria : MagyarHelsinkiCriteria)
  /-- Internet news portal / intermediary liability for user-generated comments
      (*Delfi AS v. Estonia* [GC] §§ 142–162; *MTE and Index.hu*). -/
  | intermediaryPlatformLiability (criteria : DelfiIntermediaryCriteria)
  | artisticOrAcademic
  | commercial
  /-- Speech alleged to constitute hate speech / incitement to hatred or totalitarian
      negationism (*Garaudy*, *Norwood* vs *Perincek* [GC]). -/
  | hateSpeechAllegation
  deriving DecidableEq, Repr

/-- Predicate indicating that an `Art10SpeechCategory` satisfies Art. 10 § 1 scope
    (automatically true for standard expression categories; requires all four
    *Magyar Helsinki* [GC] criteria for access-to-information claims). -/
def art10CategoryInScope : Art10SpeechCategory → Bool
  | .publicInterestAccessToInformation c =>
    c.purposeOfRequestContributesToPublicDebate == .yes &&
    c.natureOfInfoMeetsPublicInterestTest == .yes &&
    c.roleOfApplicantSocialWatchdog == .yes &&
    c.informationReadyAndAvailable == .yes
  | _ => true

/-- Input record for an Article 10 ECHR evaluation.
    `publicWatchdogCompellingReasonsShown` defaults to `.unknown` so omitted evidence
    never silently defaults to compliant. -/
structure Art10Input where
  speechCategory                           : Art10SpeechCategory
  /-- Strict *Perincek* [GC] § 114 Art. 17 extraordinary guillotine threshold: is the
      expression decisively and unmistakably aimed at the destruction of Convention rights?
      Evaluated INDEPENDENTLY of `speechCategory` whenever `interference = .yes`.
      When `.no`, the interference must be examined in full under Art. 10 § 2. -/
  art17DestructionOfRightsAimed            : TriBool := .no
  /-- Whether the measure is a broadcasting, television, or cinema licensing requirement
      under Art. 10 § 1 sentence 3 (*Informationsverein Lentia*). -/
  broadcastingLicensingMeasure             : Bool := false
  interference                             : TriBool
  /-- Prior restraint or chilling criminal/disproportionate sanction (*Sunday Times*,
      *Cumpana and Mazare* [GC]). Must not be `true` when `interference = .no`. -/
  priorRestraintOrChillingCriminalSanction : Bool := false
  domesticLegalBasis                       : TriBool
  lawAccessibleAndForeseeable              : TriBool
  invokedAim                               : CandidateLegitimateAim
  aimFactuallyGenuine                      : TriBool
  pressingSocialNeed                       : TriBool
  proportionateMeasure                     : TriBool
  /-- Whether compelling overriding reasons were shown to justify prior restraint or
      chilling criminal sanction on public-watchdog expression (*Handyside*, *Sunday Times*). -/
  publicWatchdogCompellingReasonsShown     : TriBool := .unknown
  ulteriorPurposeArt18                     : TriBool := .no
  deriving DecidableEq, Repr

/-- Evaluate the four *Delfi AS v. Estonia* [GC] intermediary-liability factors as a `Verdict`,
    keeping factual factors (`requireFact`) separate from evaluative factors (`requireEvaluative`). -/
def evalDelfiIntermediaryFactors (r : Articles8to11Reading)
    (d : DelfiIntermediaryCriteria) : Verdict :=
  let vContext :=
    Verdict.requireEvaluative d.contextManifestlyUnlawfulHateOrViolence
      "Art.10_Delfi:comments_not_manifestly_unlawful_mte"
      .proportionalityStrictoSensu
  let vSanction :=
    Verdict.requireEvaluative d.sanctionModerateNotChilling
      "Art.10_Delfi:chilling_sanction_on_intermediary"
      .proportionalityStrictoSensu
  if r.strictArt10PressAndPublicInterestScrutiny then
    let vMeasures :=
      Verdict.requireFact d.intermediaryPreventiveMeasuresInsufficient
        "Art.10_Delfi:intermediary_preventive_measures_sufficient"
        "Art.10_Delfi:intermediary_measures_fact"
    let vAuthors :=
      Verdict.requireFact d.actualAuthorLiabilityUnfeasible
        "Art.10_Delfi:actual_authors_identifiable_and_liable"
        "Art.10_Delfi:actual_author_liability_fact"
    Verdict.allOf [vContext, vMeasures, vAuthors, vSanction]
  else
    Verdict.allOf [vContext, vSanction]

/-- Evaluate the four *Magyar Helsinki Bizottsag* [GC] threshold criteria when `interference = .yes`
    and Art. 17 is not triggered. Returns `none` when outside Art. 10 § 1 scope (any criterion `.no`),
    `some Verdict.mkSat` when all four criteria are `.yes`, or `some vUndet` accumulating all
    missing facts and evaluative open-texture items when undetermined. -/
def evalMagyarHelsinkiScope (c : MagyarHelsinkiCriteria) : Option Verdict :=
  if c.purposeOfRequestContributesToPublicDebate == .no ||
     c.natureOfInfoMeetsPublicInterestTest == .no ||
     c.roleOfApplicantSocialWatchdog == .no ||
     c.informationReadyAndAvailable == .no then
    none
  else
    let uPurpose :=
      if c.purposeOfRequestContributesToPublicDebate == .unknown then
        Verdict.mkOpenTexture (.custom "Art.10_MagyarHelsinki:public_debate_purpose")
      else Verdict.mkSat
    let uNature :=
      if c.natureOfInfoMeetsPublicInterestTest == .unknown then
        Verdict.mkOpenTexture (.custom "Art.10_MagyarHelsinki:public_interest_nature")
      else Verdict.mkSat
    let uRole :=
      if c.roleOfApplicantSocialWatchdog == .unknown then
        Verdict.mkMissing "Art.10_MagyarHelsinki:social_watchdog_role_fact"
      else Verdict.mkSat
    let uReady :=
      if c.informationReadyAndAvailable == .unknown then
        Verdict.mkMissing "Art.10_MagyarHelsinki:information_ready_and_available_fact"
      else Verdict.mkSat
    some (Verdict.allOf [uPurpose, uNature, uRole, uReady])

/-- Evaluate Article 10 under reading `r`:
    1. Interference gate FIRST (with inconsistent-input guard for prior restraint without
       interference): when `interference = .no` (and consistent), returns `.sat` directly
       without stalling on an irrelevant Art. 17 threshold.
    2. Category-independent Art. 17 extraordinary guillotine (*Garaudy*, *Perincek* [GC] § 114):
       evaluated for ALL `speechCategory` values (including `politicalOrPublicInterestPress`).
       Only unambiguous destruction of Convention rights bars the claim; otherwise Art. 10 § 2
       applies in full.
    3. Category-specific doctrine: *Magyar Helsinki* [GC] four-criterion scope check for
       access-to-information claims; *Delfi* [GC] four-factor scrutiny for intermediary liability;
       separate factual `Verdict.requireFact` check for public-watchdog compelling reasons under
       Axis 3 combined with `evalThreeStageInterference` via `Verdict.and`. -/
def evalArt10 (r : Articles8to11Reading) (inp : Art10Input) : Verdict :=
  match inp.interference with
  | .no =>
    if inp.priorRestraintOrChillingCriminalSanction then
      Verdict.mkMissing "Art10:inconsistent_prior_restraint_without_interference"
    else
      Verdict.mkSat
  | .unknown =>
    Verdict.mkMissing "Art.10:interference_fact"
  | .yes =>
    -- Category-independent Art. 17 gate (*Perincek* [GC] § 114): extraordinary guillotine
    -- only where speech unmistakably aims at destruction of Convention rights.
    match inp.art17DestructionOfRightsAimed with
    | .yes =>
      Verdict.mkSat
    | .unknown =>
      Verdict.mkOpenTexture (.custom "Art.17:perincek_abuse_threshold")
    | .no =>
      let aimAllowed : Bool :=
        if inp.broadcastingLicensingMeasure then
          art10PermittedAimOrLicensing inp.invokedAim
        else
          art10AllowedAim inp.invokedAim
      let mkBase : Unit → Verdict := fun () =>
        evalThreeStageInterference {
          articleCode                 := "Art.10"
          interference                := .yes
          domesticLegalBasis          := inp.domesticLegalBasis
          lawAccessibleAndForeseeable := inp.lawAccessibleAndForeseeable
          aimInArticleClosedList      := aimAllowed
          aimFactuallyGenuine         := inp.aimFactuallyGenuine
          pressingSocialNeed          := inp.pressingSocialNeed
          proportionateMeasure        := inp.proportionateMeasure
          ulteriorPurposeArt18        := inp.ulteriorPurposeArt18
        }
      let mkWatchdogExtra : Unit → Verdict := fun () =>
        if r.strictArt10PressAndPublicInterestScrutiny &&
           inp.priorRestraintOrChillingCriminalSanction then
          Verdict.requireFact inp.publicWatchdogCompellingReasonsShown
            "Art.10:no_compelling_reasons_for_watchdog_chilling_interference"
            "Art.10:public_watchdog_compelling_reasons_fact"
        else
          Verdict.mkSat
      match inp.speechCategory with
      | .publicInterestAccessToInformation c =>
        match evalMagyarHelsinkiScope c with
        | none =>
          -- Outside Art. 10 § 1 scope of access to State-held information.
          Verdict.mkSat
        | some vScope =>
          if vScope.status == .sat then
            (mkBase ()).and (mkWatchdogExtra ())
          else
            vScope
      | .intermediaryPlatformLiability d =>
        (mkBase ()).and (evalDelfiIntermediaryFactors r d)
      | .politicalOrPublicInterestPress =>
        (mkBase ()).and (mkWatchdogExtra ())
      | .artisticOrAcademic | .commercial | .hateSpeechAllegation =>
        mkBase ()

/-! ### 6. Article 11 — Peaceful Assembly, Association & Trade Unions -/

/-- Protected forms of collective action in Art. 11 § 1. -/
inductive Art11ActivityKind where
  | peacefulAssembly
  | associationGeneral
  | tradeUnionAndCollectiveBargaining
  deriving DecidableEq, Repr

/-- Art. 11 § 2 sentence 2 special public-service categories verbatim (`convention_eng.txt`
    lines 327–329): armed forces, police, administration of the State. -/
inductive Art11SpecialCategory where
  | ordinaryCivilian
  | armedForces
  | police
  | administrationOfState
  deriving DecidableEq, Repr

/-- Input record for an Article 11 ECHR evaluation.
    Separates peacefulness into three distinct prongs (*Kudrevicius* [GC] §§ 92–94;
    ECtHR Art. 11 Guide §§ 25–31):
      1. `applicantPeacefulIntentAndConduct` (own peaceful intentions & non-violent conduct),
      2. `applicantIncitementToViolence` (incitement to violence / rejection of democracy),
      3. `sporadicViolenceByOthers` (violence by OTHER participants — NEVER strips a peaceful
         individual applicant of Art. 11 § 1 protection!).
    Decisive factual peacefulness fields default to `.unknown`. -/
structure Art11Input where
  activityKind                         : Art11ActivityKind
  /-- Organiser/applicant's own peaceful intentions and non-violent personal conduct
      (*Kudrevicius* [GC] § 92). -/
  applicantPeacefulIntentAndConduct    : TriBool := .unknown
  /-- Whether the organiser/applicant incited violence or rejected democratic foundations
      (ECtHR Art. 11 Guide §§ 25–28). -/
  applicantIncitementToViolence        : TriBool := .unknown
  /-- Whether *other* participants engaged in sporadic violence (*Kudrevicius* [GC] § 94;
      *Ziliberberg*). Does NOT strip a peaceful individual applicant of Art. 11 protection. -/
  sporadicViolenceByOthers             : TriBool := .unknown
  specialCategory                      : Art11SpecialCategory := .ordinaryCivilian
  /-- *Demir and Baykara* [GC] §§ 97, 119: applies to BOTH ordinary civilians AND
      Art. 11 § 2 sentence 2 public-service categories — a restriction destroying the very
      essence of the right ALWAYS violates Art. 11. -/
  destroysEssenceOfRight               : Bool := false
  interference                         : TriBool
  domesticLegalBasis                   : TriBool
  lawAccessibleAndForeseeable          : TriBool
  invokedAim                           : CandidateLegitimateAim
  aimFactuallyGenuine                  : TriBool
  pressingSocialNeed                   : TriBool
  proportionateMeasure                 : TriBool
  /-- Dispersal or punitive sanction triggered solely by ordinary/minor disruption of
      a peaceful assembly (*Kudrevicius* [GC]). -/
  punitiveDispersalForMinorDisruption  : Bool := false
  ulteriorPurposeArt18                 : TriBool := .no
  deriving DecidableEq, Repr

/-- Evaluate Article 11 under reading `r`:
    1. Peacefulness scope gate for assemblies (*Kudrevicius* [GC], Art. 11 Guide §§ 25–31):
       - Applicant's own non-peaceful conduct (`= .no`) OR applicant's incitement to violence
         (`= .yes`) places the applicant outside Art. 11 § 1 (`.sat`).
       - `sporadicViolenceByOthers` NEVER strips a peaceful individual applicant of Art. 11 § 1!
       - Unknown peacefulness facts are accumulated via `Verdict.and`.
    2. Inconsistency guard: `interference = .no` with `destroysEssenceOfRight = true` or
       `punitiveDispersalForMinorDisruption = true` yields `.undet (.missingFact ...)`.
    3. Full Art. 11 § 2 three-stage test (`evalThreeStageInterference` with `art11AllowedAim`,
       `aimFactuallyGenuine`, `pressingSocialNeed`, `proportionateMeasure`, `ulteriorPurposeArt18`)
       applies to ALL categories — including `armedForces`, `police`, and `administrationOfState`
       per ECtHR Art. 11 Guide §§ 302–305!
    4. Essence-of-right protection (*Demir and Baykara* [GC]) is layered ON TOP of the three-stage
       test via `Verdict.and` for BOTH ordinary civilians AND special categories. -/
def evalArt11 (r : Articles8to11Reading) (inp : Art11Input) : Verdict :=
  let evalProtected : Unit → Verdict := fun () =>
    match inp.interference with
    | .no =>
      if inp.destroysEssenceOfRight || inp.punitiveDispersalForMinorDisruption then
        Verdict.mkMissing "Art.11:inconsistent_sanction_or_essence_destruction_without_interference"
      else
        Verdict.mkSat
    | .unknown =>
      Verdict.mkMissing "Art.11:interference_fact"
    | .yes =>
      let vBase := evalThreeStageInterference {
        articleCode                 := "Art.11"
        interference                := .yes
        domesticLegalBasis          := inp.domesticLegalBasis
        lawAccessibleAndForeseeable := inp.lawAccessibleAndForeseeable
        aimInArticleClosedList      := art11AllowedAim inp.invokedAim
        aimFactuallyGenuine         := inp.aimFactuallyGenuine
        pressingSocialNeed          := inp.pressingSocialNeed
        proportionateMeasure        := inp.proportionateMeasure
        ulteriorPurposeArt18        := inp.ulteriorPurposeArt18
      }
      let vEssence : Verdict :=
        if inp.destroysEssenceOfRight then
          match inp.specialCategory with
          | .ordinaryCivilian =>
            Verdict.mkViol "Art.11:destroys_essence_of_right"
          | .armedForces | .police | .administrationOfState =>
            Verdict.mkViol "Art.11_2_s2:destroys_essence_of_right"
        else
          Verdict.mkSat
      let vMinorDisruption : Verdict :=
        match inp.specialCategory with
        | .ordinaryCivilian =>
          if r.broadArt11AssemblyAndUnionProtection &&
             inp.activityKind == .peacefulAssembly &&
             inp.punitiveDispersalForMinorDisruption then
            match inp.sporadicViolenceByOthers with
            | .no =>
              Verdict.mkViol "Art.11_Kudrevicius:punitive_dispersal_for_minor_disruption"
            | .yes =>
              -- Where sporadic violence by others occurred, dispersal necessity is evaluated
              -- under ordinary Art. 11 § 2 proportionality in `vBase` (while the peaceful
              -- individual applicant remains fully protected by Art. 11!).
              Verdict.mkSat
            | .unknown =>
              Verdict.mkMissing "Art.11:sporadic_violence_by_others_fact"
          else
            Verdict.mkSat
        | .armedForces | .police | .administrationOfState =>
          Verdict.mkSat
      Verdict.allOf [vBase, vEssence, vMinorDisruption]
  match inp.activityKind with
  | .associationGeneral | .tradeUnionAndCollectiveBargaining =>
    evalProtected ()
  | .peacefulAssembly =>
    match inp.applicantPeacefulIntentAndConduct, inp.applicantIncitementToViolence with
    | .no, _ => Verdict.mkSat
    | _, .yes => Verdict.mkSat
    | .yes, .no => evalProtected ()
    | ownP, inciteP =>
      let vOwn :=
        if ownP == .unknown then
          Verdict.mkMissing "Art.11:applicant_peaceful_intent_and_conduct_fact"
        else Verdict.mkSat
      let vIncite :=
        if inciteP == .unknown then
          Verdict.mkMissing "Art.11:applicant_incitement_to_violence_fact"
        else Verdict.mkSat
      vOwn.and vIncite

/-! ### 7. Horizontal Rights Conflict — Art. 8 Privacy vs Art. 10 Press Freedom
        (*Von Hannover (no. 2)* [GC] & *Axel Springer* [GC]) -/

/-- Explicit direction of the domestic court's horizontal balancing judgment. -/
inductive HorizontalFavouredRight where
  | favouredArt8Privacy
  | favouredArt10Expression
  | notYetBalanced
  deriving DecidableEq, Repr

/-- The six *Von Hannover (no. 2)* [GC] (§§ 108–113) / *Axel Springer* [GC] (§§ 89–95)
    criteria for balancing Art. 8 private life against Art. 10 freedom of expression.
    Polarity convention for the first five substantive factors:
      - `.yes`: criterion leans toward Art. 10 publication/expression (public-interest debate,
        public figure, prior publicity, lawful/verified journalism, proportionate presentation).
      - `.no`: criterion leans toward Art. 8 privacy protection (pure private gossip, private
        individual, guarded privacy, clandestine/unverified method, severely intrusive form).
    Polarity for the sixth factor (`severityOfSanctionImposed`):
      - `.yes`: sanction/remedy (or refusal of sanction) is proportionate to the chosen balance.
      - `.no`: sanction is chilling/disproportionate (if favouring Art. 8) or privacy remedy is
        manifestly inadequate (if favouring Art. 10).
    All six fields default to `.unknown`; ALL SIX are evaluated in `evalArt8Art10HorizontalConflict`. -/
structure VonHannoverCriteria where
  contributionToPublicInterestDebate       : TriBool := .unknown
  notorietyAndSubjectMatter                : TriBool := .unknown
  priorConductOfPersonConcerned            : TriBool := .unknown
  methodOfObtainingInformationAndVeracity  : TriBool := .unknown
  contentFormAndConsequencesOfPublication  : TriBool := .unknown
  severityOfSanctionImposed                : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Input record for a horizontal collision between Art. 8 privacy/reputation and
    Art. 10 press freedom. -/
structure HorizontalConflictInput where
  actorAndCaseLabel                          : String
  art8PrivacyClaimEngaged                    : TriBool
  art10ExpressionClaimEngaged                : TriBool
  /-- Did domestic courts carry out an explicit balancing exercise applying the
      *Von Hannover (no. 2)* / *Axel Springer* criteria? -/
  domesticCourtsAppliedVonHannoverBalancing  : TriBool
  /-- Explicit direction of the domestic balancing outcome (`favouredArt8Privacy`,
      `favouredArt10Expression`, or `notYetBalanced`). -/
  domesticBalanceFavoured                    : HorizontalFavouredRight
  /-- If domestic courts performed the balancing, is their outcome within Strasbourg's
      margin of appreciation (`.yes`), manifestly outside it (`.no`), or evaluative/open
      (`.unknown`)? -/
  domesticBalanceWithinStrasbourgMargin      : TriBool
  criteria                                   : VonHannoverCriteria
  deriving DecidableEq, Repr

/-- Canonical normative collision record for an unmediated Art. 8 vs Art. 10 clash. -/
def mkArt8Art10Collision (label : String) : NormativeCollision := {
  leftRule    := "ECHR Art. 8 § 1 (positive obligation to protect private life & reputation)"
  rightRule   := "ECHR Art. 10 § 1 (freedom of press to impart information of public interest)"
  leftMod     := .obligatory
  rightMod    := .prohibited
  context     := ⟨"RespondentState", "publication_or_restraint_measure", label⟩
  description := "Equal-rank Convention rights (Art. 8 vs Art. 10) collide without domestic Von Hannover (no. 2) / Axel Springer criteria balancing"
}

/-- Evaluate all six *Von Hannover (no. 2)* / *Axel Springer* criteria against the explicit
    domestic direction (`favoured`), separating factual gaps (`missingFact`) from evaluative
    criteria (`openTexture`) and checking directional coherence. No field is unread, and
    unknown criteria NEVER collapse to `.sat`. -/
def evalVonHannoverSixCriteria (r : Articles8to11Reading)
    (favoured : HorizontalFavouredRight) (c : VonHannoverCriteria) : Verdict :=
  let u1 :=
    if c.contributionToPublicInterestDebate == .unknown then
      Verdict.mkOpenTexture (.custom "Art.8-10:vh_public_interest_debate")
    else Verdict.mkSat
  let u2 :=
    if c.notorietyAndSubjectMatter == .unknown then
      Verdict.mkOpenTexture (.custom "Art.8-10:vh_notoriety_and_subject_matter")
    else Verdict.mkSat
  let u3 :=
    if c.priorConductOfPersonConcerned == .unknown then
      Verdict.mkMissing "Art.8-10:vh_prior_conduct_fact"
    else Verdict.mkSat
  let u4 :=
    if c.methodOfObtainingInformationAndVeracity == .unknown then
      Verdict.mkMissing "Art.8-10:vh_method_and_veracity_fact"
    else Verdict.mkSat
  let u5 :=
    if c.contentFormAndConsequencesOfPublication == .unknown then
      Verdict.mkOpenTexture (.custom "Art.8-10:vh_content_form_and_consequences")
    else Verdict.mkSat
  let u6 :=
    if c.severityOfSanctionImposed == .unknown then
      Verdict.mkOpenTexture .proportionalityStrictoSensu
    else Verdict.mkSat
  let vSanction : Verdict :=
    if c.severityOfSanctionImposed == .no then
      match favoured with
      | .favouredArt8Privacy =>
        Verdict.mkViol "Art.8-10:disproportionate_chilling_sanction_against_press"
      | .favouredArt10Expression =>
        Verdict.mkViol "Art.8-10:manifestly_inadequate_privacy_remedy"
      | .notYetBalanced => Verdict.mkSat
    else Verdict.mkSat
  let allFiveProArt10 : Bool :=
    c.contributionToPublicInterestDebate == .yes &&
    c.notorietyAndSubjectMatter == .yes &&
    c.priorConductOfPersonConcerned == .yes &&
    c.methodOfObtainingInformationAndVeracity == .yes &&
    c.contentFormAndConsequencesOfPublication == .yes
  let allFiveProArt8 : Bool :=
    c.contributionToPublicInterestDebate == .no &&
    c.notorietyAndSubjectMatter == .no &&
    c.priorConductOfPersonConcerned == .no &&
    c.methodOfObtainingInformationAndVeracity == .no &&
    c.contentFormAndConsequencesOfPublication == .no
  let vDirection : Verdict :=
    match favoured with
    | .favouredArt10Expression =>
      if allFiveProArt8 then
        Verdict.mkViol "Art.8-10:all_von_hannover_factors_contradict_art10_priority"
      else if c.contributionToPublicInterestDebate == .no &&
              c.methodOfObtainingInformationAndVeracity == .no then
        if r.strictArt8SurveillanceAndPositiveReview then
          Verdict.mkViol "Art.8-10:unjustified_privacy_intrusion_no_public_interest_and_unlawful_method"
        else
          Verdict.mkOpenTexture .proportionalityStrictoSensu
      else Verdict.mkSat
    | .favouredArt8Privacy =>
      if allFiveProArt10 then
        Verdict.mkViol "Art.8-10:all_von_hannover_factors_contradict_art8_priority"
      else if r.strictArt10PressAndPublicInterestScrutiny &&
              c.contributionToPublicInterestDebate == .yes &&
              c.notorietyAndSubjectMatter == .yes &&
              c.methodOfObtainingInformationAndVeracity == .yes &&
              c.contentFormAndConsequencesOfPublication == .yes then
        Verdict.mkOpenTexture .proportionalityStrictoSensu
      else Verdict.mkSat
    | .notYetBalanced => Verdict.mkSat
  Verdict.allOf [u1, u2, u3, u4, u5, u6, vSanction, vDirection]

/-- Evaluate an Art. 8 vs Art. 10 horizontal rights collision under reading `r`:
    - If either right is `.no` -> `.sat` (no horizontal collision).
    - If neither is `.no` and one or both are `.unknown` -> accumulate BOTH missing facts
      via `Verdict.and`.
    - If both rights are engaged and domestic courts FAILED to perform *Von Hannover (no. 2)*
      balancing -> explicit `.conf` (`NormativeCollision`)!
    - If domestic courts applied balancing without a directional outcome (`.notYetBalanced`) ->
      inconsistent input `.undet (.missingFact ...)`.
    - Otherwise evaluate `domesticBalanceWithinStrasbourgMargin` AND all six
      `VonHannoverCriteria` via `Verdict.and`. -/
def evalArt8Art10HorizontalConflict (r : Articles8to11Reading)
    (inp : HorizontalConflictInput) : Verdict :=
  match inp.art8PrivacyClaimEngaged, inp.art10ExpressionClaimEngaged with
  | .no, _ => Verdict.mkSat
  | _, .no => Verdict.mkSat
  | .yes, .yes =>
    match inp.domesticCourtsAppliedVonHannoverBalancing with
    | .no =>
      Verdict.mkConf (mkArt8Art10Collision inp.actorAndCaseLabel)
    | .unknown =>
      Verdict.mkMissing "Art.8-10:domestic_von_hannover_balancing_fact"
    | .yes =>
      match inp.domesticBalanceFavoured with
      | .notYetBalanced =>
        Verdict.mkMissing "Art.8-10:inconsistent_balancing_without_favoured_right"
      | favoured =>
        let vMargin :=
          Verdict.requireEvaluative inp.domesticBalanceWithinStrasbourgMargin
            "Art.8-10:manifestly_unreasonable_horizontal_balancing"
            .marginOfAppreciation
        let vCriteria := evalVonHannoverSixCriteria r favoured inp.criteria
        vMargin.and vCriteria
  | e8, e10 =>
    let v8 :=
      if e8 == .unknown then Verdict.mkMissing "Art.8-10:art8_engagement_fact"
      else Verdict.mkSat
    let v10 :=
      if e10 == .unknown then Verdict.mkMissing "Art.8-10:art10_engagement_fact"
      else Verdict.mkSat
    v8.and v10

/-! ### 8. Unified Qualified-Rights Claim Dispatcher -/

/-- Unified sum type dispatching across Articles 8, 9, 10, 11 and horizontal Art. 8–10. -/
inductive QualifiedRightClaim where
  | art8 (inp : Art8Input)
  | art9 (inp : Art9Input)
  | art10 (inp : Art10Input)
  | art11 (inp : Art11Input)
  | horizontalArt8Art10 (inp : HorizontalConflictInput)
  deriving DecidableEq, Repr

def evalQualifiedRight (r : Articles8to11Reading) : QualifiedRightClaim → Verdict
  | .art8 inp                => evalArt8 r inp
  | .art9 inp                => evalArt9 r inp
  | .art10 inp               => evalArt10 r inp
  | .art11 inp               => evalArt11 r inp
  | .horizontalArt8Art10 inp => evalArt8Art10HorizontalConflict r inp

/-! ### 9. Verified Structural & Doctrinal Theorems -/

/-! #### 9.1 Interpretive Coordinate Space Theorems -/

theorem readings_count_is_16 : allReadings.length = 16 := by
  decide

theorem readings_no_duplicates : allReadings.eraseDups.length = 16 := by
  decide

theorem all_candidate_aims_count : allCandidateAims.length = 13 := by
  decide

/-! #### 9.2 Exact Closed Legitimate-Aim List Theorems (Arts. 8, 9, 10, 11) -/

theorem art8_closed_list_exact_cardinality :
    (allCandidateAims.filter art8AllowedAim).length = 6 := by
  decide

theorem art9_closed_list_exact_cardinality :
    (allCandidateAims.filter art9AllowedAim).length = 4 := by
  decide

theorem art10_par2_closed_list_exact_cardinality :
    (allCandidateAims.filter art10AllowedAim).length = 8 := by
  decide

theorem art10_including_par1_licensing_cardinality :
    (allCandidateAims.filter art10PermittedAimOrLicensing).length = 9 := by
  decide

theorem art11_closed_list_exact_cardinality :
    (allCandidateAims.filter art11AllowedAim).length = 5 := by
  decide

/-- *Nolan and K. v. Russia* (§ 73): national security is NOT a legitimate aim under Art. 9 § 2,
    even though it IS a legitimate aim under Arts. 8 § 2, 10 § 2, and 11 § 2. -/
theorem nolan_and_k_art9_excludes_national_security :
    art9AllowedAim .nationalSecurity = false ∧
    art8AllowedAim .nationalSecurity = true ∧
    art10AllowedAim .nationalSecurity = true ∧
    art11AllowedAim .nationalSecurity = true := by
  decide

/-- "The economic well-being of the country" is exclusive to Art. 8 § 2 and absent from
    Arts. 9 § 2, 10 §§ 1–2, and 11 § 2. -/
theorem economic_well_being_exclusive_to_art8 :
    art8AllowedAim .economicWellBeingOfCountry = true ∧
    art9AllowedAim .economicWellBeingOfCountry = false ∧
    art10AllowedAim .economicWellBeingOfCountry = false ∧
    art10PermittedAimOrLicensing .economicWellBeingOfCountry = false ∧
    art11AllowedAim .economicWellBeingOfCountry = false := by
  decide

/-- "Territorial integrity" is exclusive to Art. 10 § 2 and absent from Arts. 8, 9, and 11. -/
theorem territorial_integrity_exclusive_to_art10 :
    art10AllowedAim .territorialIntegrity = true ∧
    art8AllowedAim .territorialIntegrity = false ∧
    art9AllowedAim .territorialIntegrity = false ∧
    art11AllowedAim .territorialIntegrity = false := by
  decide

/-- Reputation/rights of others, confidential information, and authority/impartiality of the
    judiciary belong exclusively to Art. 10 § 2 among Articles 8–11. -/
theorem art10_unique_expression_aims :
    (art10AllowedAim .protectionOfReputationOrRightsOfOthers = true ∧
     art8AllowedAim .protectionOfReputationOrRightsOfOthers = false ∧
     art9AllowedAim .protectionOfReputationOrRightsOfOthers = false ∧
     art11AllowedAim .protectionOfReputationOrRightsOfOthers = false) ∧
    (art10AllowedAim .preventingDisclosureOfConfidentialInfo = true ∧
     art8AllowedAim .preventingDisclosureOfConfidentialInfo = false ∧
     art9AllowedAim .preventingDisclosureOfConfidentialInfo = false ∧
     art11AllowedAim .preventingDisclosureOfConfidentialInfo = false) ∧
    (art10AllowedAim .maintainingAuthorityImpartialityOfJudiciary = true ∧
     art8AllowedAim .maintainingAuthorityImpartialityOfJudiciary = false ∧
     art9AllowedAim .maintainingAuthorityImpartialityOfJudiciary = false ∧
     art11AllowedAim .maintainingAuthorityImpartialityOfJudiciary = false) := by
  decide

/-- Art. 9 § 2 specifies "protection of public order" verbatim rather than
    "prevention of disorder or crime" (used in Arts. 8, 10, 11). -/
theorem art9_public_order_distinct_from_disorder_or_crime :
    art9AllowedAim .protectionOfPublicOrder = true ∧
    art9AllowedAim .preventionOfDisorderOrCrime = false ∧
    art8AllowedAim .protectionOfPublicOrder = false ∧
    art8AllowedAim .preventionOfDisorderOrCrime = true ∧
    art10AllowedAim .preventionOfDisorderOrCrime = true ∧
    art11AllowedAim .preventionOfDisorderOrCrime = true := by
  decide

/-- Every aim permitted under Art. 11 § 2 sentence 1 is also permitted under Art. 8 § 2,
    and the inclusion is strict (`economicWellBeingOfCountry` separates Art. 8 from Art. 11). -/
theorem art11_aims_strict_subset_of_art8_aims :
    (∀ aim, art11AllowedAim aim = true → art8AllowedAim aim = true) ∧
    (∃ aim, art8AllowedAim aim = true ∧ art11AllowedAim aim = false) := by
  refine ⟨?_, ⟨.economicWellBeingOfCountry, rfl, rfl⟩⟩
  intro aim h
  cases aim <;> simp_all [art11AllowedAim, art8AllowedAim]

/-- Exactly two aims (`publicSafety` and `protectionOfHealthOrMorals`) appear verbatim
    in all four closed lists (Arts. 8 § 2, 9 § 2, 10 § 2, 11 § 2). -/
theorem universal_shared_aims_across_arts_8_to_11 (aim : CandidateLegitimateAim) :
    (art8AllowedAim aim && art9AllowedAim aim && art10AllowedAim aim && art11AllowedAim aim) = true ↔
    (aim = .publicSafety ∨ aim = .protectionOfHealthOrMorals) := by
  cases aim <;> decide

/-- An unlisted administrative or political aim is rejected by all four articles. -/
theorem unlisted_aim_rejected_by_all_four_articles (a : QualifiedArticle) :
    allowedAimForArticle a .unlistedAdministrativeOrPoliticalAim = false := by
  cases a <;> rfl

/-- Art. 10 § 1 sentence 3 licensing is never admitted under Arts. 8, 9, 10 § 2, or 11. -/
theorem broadcasting_licensing_distinct_from_par2_lists (a : QualifiedArticle) :
    allowedAimForArticle a .broadcastingTelevisionCinemaLicensing = false ∧
    art10PermittedAimOrLicensing .broadcastingTelevisionCinemaLicensing = true := by
  cases a <;> decide

/-! #### 9.3 Article 8 Theorems (Negative, Positive, *Zakharov*, *Big Brother Watch*, & Art. 18) -/

private theorem statusTag_and_viol_left_no_conf {v1 v2 : Verdict}
    (h1 : v1.status = .viol) (h2 : v2.status ≠ .conf) :
    (v1.and v2).status = .viol := by
  rw [verdict_and_status, h1]
  cases h : v2.status with
  | sat => rfl
  | viol => rfl
  | undet => rfl
  | conf => exact absurd h h2

private theorem statusTag_and_viol_right_no_conf {v1 v2 : Verdict}
    (h1 : v1.status ≠ .conf) (h2 : v2.status = .viol) :
    (v1.and v2).status = .viol := by
  rw [verdict_and_status, h2]
  cases h : v1.status with
  | sat => rfl
  | viol => rfl
  | undet => rfl
  | conf => exact absurd h h1

private theorem evalThreeStage_never_conf (inp : ThreeStageInput) :
    (evalThreeStageInterference inp).status ≠ .conf := by
  cases h0 : inp.interference with
  | no => simp [evalThreeStageInterference, h0, Verdict.mkSat]
  | unknown => simp [evalThreeStageInterference, h0, Verdict.mkMissing, Verdict.mkUndet]
  | yes =>
    simp only [evalThreeStageInterference, h0]
    cases inp.domesticLegalBasis <;>
    cases inp.lawAccessibleAndForeseeable <;>
    cases inp.aimInArticleClosedList <;>
    cases inp.aimFactuallyGenuine <;>
    cases inp.pressingSocialNeed <;>
    cases inp.proportionateMeasure <;>
    cases inp.ulteriorPurposeArt18 <;>
    exact fun h => nomatch h

private theorem evalArt8SurveillanceSafeguards_never_conf (inp : Art8Input) :
    (evalArt8SurveillanceSafeguards inp).status ≠ .conf := by
  cases hsp : inp.surveillanceProfile
  · simp [evalArt8SurveillanceSafeguards, hsp, Verdict.mkSat]
  · simp only [evalArt8SurveillanceSafeguards, hsp]
    cases inp.targetedReasonableSuspicionPriorAuth <;>
    cases inp.targetedExPostNotificationAndRemedy <;>
    decide
  · simp only [evalArt8SurveillanceSafeguards, hsp]
    cases inp.bulkEndToEndSafeguards <;> decide

theorem art8_negative_unlisted_aim_always_violates (r : Articles8to11Reading) (inp : Art8Input)
    (hs : inp.withinProtectedScope = .yes)
    (hk : inp.obligationKind = .negativeInterference)
    (hi : inp.interferenceOrStateFailure = .yes)
    (ha : art8AllowedAim inp.invokedAim = false) :
    (evalArt8 r inp).status = .viol := by
  simp only [evalArt8, hs, hk, hi]
  apply statusTag_and_viol_left_no_conf
  · exact threeStage_aim_outside_closed_list_always_violates _ rfl ha
  · exact evalArt8SurveillanceSafeguards_never_conf inp

/-- **B2 Fix Theorem**: A known unforeseeable law (`lawAccessibleAndForeseeable = .no`) is NEVER
    downgraded to `.undet` by unknown surveillance safeguards — even under `r_strictRights` —
    for both targeted (*Zakharov*) and bulk (*Big Brother Watch*) interception. -/
theorem art8_surveillance_unforeseeable_law_never_downgraded_by_unknown_safeguards
    (r : Articles8to11Reading) (inp : Art8Input)
    (hs : inp.withinProtectedScope = .yes)
    (hk : inp.obligationKind = .negativeInterference)
    (hi : inp.interferenceOrStateFailure = .yes)
    (hlq : inp.lawAccessibleAndForeseeable = .no) :
    (evalArt8 r inp).status = .viol := by
  simp only [evalArt8, hs, hk, hi]
  apply statusTag_and_viol_left_no_conf
  · simp only [evalThreeStageInterference, hlq]
    cases inp.domesticLegalBasis <;>
    cases art8AllowedAim inp.invokedAim <;>
    cases inp.aimFactuallyGenuine <;>
    cases inp.pressingSocialNeed <;>
    cases inp.proportionateOrFairBalance <;>
    cases inp.ulteriorPurposePredominant <;>
    rfl
  · exact evalArt8SurveillanceSafeguards_never_conf inp

/-- *Roman Zakharov v. Russia* [GC]: targeted secret surveillance lacking prior independent
    authorisation based on reasonable suspicion ALWAYS violates Art. 8 across all 16 readings. -/
theorem art8_zakharov_targeted_without_prior_auth_always_violates
    (r : Articles8to11Reading) (inp : Art8Input)
    (hs : inp.withinProtectedScope = .yes)
    (hk : inp.obligationKind = .negativeInterference)
    (hi : inp.interferenceOrStateFailure = .yes)
    (hsp : inp.surveillanceProfile = .targetedInterception)
    (hpa : inp.targetedReasonableSuspicionPriorAuth = .no) :
    (evalArt8 r inp).status = .viol := by
  simp only [evalArt8, hs, hk, hi]
  apply statusTag_and_viol_right_no_conf
  · exact evalThreeStage_never_conf _
  · simp only [evalArt8SurveillanceSafeguards, hsp, hpa]
    cases inp.targetedExPostNotificationAndRemedy <;> rfl

/-- *Roman Zakharov v. Russia* [GC]: targeted secret surveillance lacking ex post notification
    and effective independent remedy ALWAYS violates Art. 8 across all 16 readings. -/
theorem art8_zakharov_targeted_without_ex_post_remedy_always_violates
    (r : Articles8to11Reading) (inp : Art8Input)
    (hs : inp.withinProtectedScope = .yes)
    (hk : inp.obligationKind = .negativeInterference)
    (hi : inp.interferenceOrStateFailure = .yes)
    (hsp : inp.surveillanceProfile = .targetedInterception)
    (hep : inp.targetedExPostNotificationAndRemedy = .no) :
    (evalArt8 r inp).status = .viol := by
  simp only [evalArt8, hs, hk, hi]
  apply statusTag_and_viol_right_no_conf
  · exact evalThreeStage_never_conf _
  · simp only [evalArt8SurveillanceSafeguards, hsp, hep]
    cases inp.targetedReasonableSuspicionPriorAuth <;> rfl

/-- *Big Brother Watch* [GC]: bulk interception lacking end-to-end safeguards across all stages
    ALWAYS violates Art. 8 across all 16 readings. -/
theorem art8_bbw_bulk_without_end_to_end_safeguards_always_violates
    (r : Articles8to11Reading) (inp : Art8Input)
    (hs : inp.withinProtectedScope = .yes)
    (hk : inp.obligationKind = .negativeInterference)
    (hi : inp.interferenceOrStateFailure = .yes)
    (hsp : inp.surveillanceProfile = .bulkInterception)
    (hsg : inp.bulkEndToEndSafeguards = .no) :
    (evalArt8 r inp).status = .viol := by
  simp only [evalArt8, hs, hk, hi]
  apply statusTag_and_viol_right_no_conf
  · exact evalThreeStage_never_conf _
  · simp [evalArt8SurveillanceSafeguards, hsp, hsg, Verdict.requireFact, Verdict.mkViol]

/-- **B7 Reason Preservation Theorem (Art. 8)**: When both evaluative foreseeability and factual
    bulk safeguards are `.unknown`, BOTH `.openTexture` and `.missingFact` are preserved in `.uncertain`. -/
theorem art8_bulk_unknown_law_and_unknown_safeguards_preserves_both_reasons
    (r : Articles8to11Reading) :
    let v := evalArt8 r {
      limb := .correspondence
      obligationKind := .negativeInterference
      withinProtectedScope := .yes
      interferenceOrStateFailure := .yes
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .unknown
      surveillanceProfile := .bulkInterception
      bulkEndToEndSafeguards := .unknown
      invokedAim := .nationalSecurity
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateOrFairBalance := .yes
      ulteriorPurposePredominant := .no
    }
    v.status = .undet ∧ v.hasOpenTexture = true ∧ v.hasMissingFact = true := by
  exact ⟨rfl, rfl, rfl⟩

theorem art8_economic_well_being_can_justify_proportionate_interference (r : Articles8to11Reading) :
    (evalArt8 r {
      limb := .home
      obligationKind := .negativeInterference
      withinProtectedScope := .yes
      interferenceOrStateFailure := .yes
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      surveillanceProfile := .none
      invokedAim := .economicWellBeingOfCountry
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateOrFairBalance := .yes
      ulteriorPurposePredominant := .no
    }).status = .sat := by
  cases r; rfl

theorem art8_positive_obligation_unknown_balance_is_openTexture (r : Articles8to11Reading) (inp : Art8Input)
    (hs : inp.withinProtectedScope = .yes)
    (hk : inp.obligationKind = .positiveObligation)
    (hi : inp.interferenceOrStateFailure = .yes)
    (hb : inp.proportionateOrFairBalance = .unknown)
    (hr18 : inp.hasStateRestrictionForArt18 = .no) :
    (evalArt8 r inp).status = .undet ∧ (evalArt8 r inp).hasOpenTexture = true := by
  cases r with
  | mk a8 a9 a10 a11 =>
    cases a8 <;>
    simp [evalArt8, evalArt18PositiveObligationGuard, hs, hk, hi, hb, hr18,
      Verdict.requireEvaluative, Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.mkSat,
      Verdict.and, StatusTag.and, Verdict.hasOpenTexture]

theorem art8_positive_obligation_reading_sensitivity (inp : Art8Input)
    (hs : inp.withinProtectedScope = .yes)
    (hk : inp.obligationKind = .positiveObligation)
    (hi : inp.interferenceOrStateFailure = .yes)
    (hb : inp.proportionateOrFairBalance = .unknown)
    (hr18 : inp.hasStateRestrictionForArt18 = .no) :
    (evalArt8 r_strictRights inp).uncertain = [.openTexture .proportionalityStrictoSensu] ∧
    (evalArt8 r_wideMargin inp).uncertain = [.openTexture .marginOfAppreciation] := by
  simp [evalArt8, evalArt18PositiveObligationGuard, r_strictRights, r_wideMargin,
    hs, hk, hi, hb, hr18, Verdict.requireEvaluative, Verdict.mkOpenTexture,
    Verdict.mkUndet, Verdict.mkSat, Verdict.and]

/-- **B6 Fix Theorem (*Merabishvili* [GC] §§ 45–48, 303–305)**: In the Art. 8 positive-obligation
    branch, Art. 18 NEVER triggers when `hasStateRestrictionForArt18 = .no`, even if
    `ulteriorPurposePredominant = .yes`. -/
theorem art8_positive_obligation_no_restriction_never_triggers_art18
    (r : Articles8to11Reading) (inp : Art8Input)
    (hs : inp.withinProtectedScope = .yes)
    (hk : inp.obligationKind = .positiveObligation)
    (hi : inp.interferenceOrStateFailure = .yes)
    (hb : inp.proportionateOrFairBalance = .yes)
    (hr18 : inp.hasStateRestrictionForArt18 = .no) :
    (evalArt8 r inp).status = .sat := by
  simp [evalArt8, evalArt18PositiveObligationGuard, hs, hk, hi, hb, hr18,
    Verdict.requireEvaluative, Verdict.mkSat, Verdict.and, StatusTag.and]

/-- **B6 Contrast Theorem**: When an actual state restriction (`hasStateRestrictionForArt18 = .yes`)
    AND predominant ulterior purpose (`ulteriorPurposePredominant = .yes`) are both present in the
    Art. 8 positive-obligation branch, Art. 18 yields `.viol` across all 16 readings. -/
theorem art8_positive_obligation_with_restriction_and_predominant_ulterior_violates_art18
    (r : Articles8to11Reading) (inp : Art8Input)
    (hs : inp.withinProtectedScope = .yes)
    (hk : inp.obligationKind = .positiveObligation)
    (hi : inp.interferenceOrStateFailure = .yes)
    (hr18 : inp.hasStateRestrictionForArt18 = .yes)
    (hu18 : inp.ulteriorPurposePredominant = .yes) :
    (evalArt8 r inp).status = .viol := by
  simp only [evalArt8, evalArt18PositiveObligationGuard, hs, hk, hi, hr18, hu18]
  cases inp.proportionateOrFairBalance <;> cases r.strictArt8SurveillanceAndPositiveReview <;> rfl

/-- **B8 Consistency Theorem (Art. 8)**: Claiming an Art. 18 state restriction while denying
    any interference under negative obligation yields `.undet (.missingFact ...)`. -/
theorem art8_inconsistent_art18_restriction_without_interference_is_missingFact
    (r : Articles8to11Reading) (inp : Art8Input)
    (hs : inp.withinProtectedScope = .yes)
    (hk : inp.obligationKind = .negativeInterference)
    (hi : inp.interferenceOrStateFailure = .no)
    (hr18 : inp.hasStateRestrictionForArt18 = .yes) :
    (evalArt8 r inp).status = .undet ∧ (evalArt8 r inp).hasMissingFact = true := by
  simp [evalArt8, hs, hk, hi, hr18, Verdict.mkMissing, Verdict.mkUndet, Verdict.hasMissingFact]

theorem art8_outside_scope_is_sat (r : Articles8to11Reading) (inp : Art8Input)
    (hs : inp.withinProtectedScope = .no) :
    (evalArt8 r inp).status = .sat := by
  simp [evalArt8, hs, Verdict.mkSat]

/-! #### 9.4 Article 9 Theorems (*Forum Internum* Absoluteness, *Nolan and K.*, & *Eweida* / Chaplin) -/

/-- **Core Art. 9 § 1 Absoluteness Theorem** (*Kokkinakis*, *Ivanova*, *Buscarini* [GC]):
    Once a belief satisfies the *Campbell and Cosans* / *Eweida* § 81 cogency threshold
    (`cogencySeriousnessCohesion = .yes`), state coercion of *forum internum* ALWAYS yields
    `.viol` across ALL 16 readings, regardless of domestic legal basis, legitimate aim,
    or proportionality. -/
theorem art9_forum_internum_coercion_unconditionally_violates (r : Articles8to11Reading) (inp : Art9Input)
    (hc : inp.cogencySeriousnessCohesion = .yes)
    (hd : inp.dimension = .forumInternum)
    (hi : inp.interferenceOrCoercion = .yes) :
    (evalArt9 r inp).status = .viol := by
  simp [evalArt9, hc, hd, hi, Verdict.mkViol]

/-- **B9.1 Threshold Scope Theorem**: When a belief does NOT satisfy the *Campbell and Cosans* /
    *Eweida* cogency threshold (`cogencySeriousnessCohesion = .no`), Art. 9 § 1 is not engaged. -/
theorem art9_forum_internum_below_cogency_threshold_outside_scope
    (r : Articles8to11Reading) (inp : Art9Input)
    (hc : inp.cogencySeriousnessCohesion = .no) :
    (evalArt9 r inp).status = .sat := by
  simp [evalArt9, hc, Verdict.mkSat]

/-- Art. 9 *forum internum* evaluation is completely invariant across all 16 readings. -/
theorem art9_forum_internum_invariant_across_all_readings (r1 r2 : Articles8to11Reading) (inp : Art9Input)
    (hd : inp.dimension = .forumInternum) :
    evalArt9 r1 inp = evalArt9 r2 inp := by
  simp [evalArt9, hd]

/-- Even when domestic law, foreseeability, `publicSafety`, genuineness, pressing social need,
    proportionality, safety risk, and third-party harm are all `.yes`, coercing *forum internum*
    (once cogency threshold is met) STILL violates Art. 9 § 1. -/
theorem art9_forum_internum_not_defeated_by_proportionality_or_public_safety (r : Articles8to11Reading) :
    (evalArt9 r {
      dimension := .forumInternum
      cogencySeriousnessCohesion := .yes
      interferenceOrCoercion := .yes
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .publicSafety
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateMeasure := .yes
      concreteThirdPartyHarmShown := .yes
      concreteSafetyOrHealthRisk := .yes
      ulteriorPurposeArt18 := .no
    }).status = .viol := by
  rfl

/-- **Nolan and K. v. Russia (§ 73) Theorem**: Invoking `.nationalSecurity` to justify
    an Art. 9 § 2 *forum externum* restriction ALWAYS yields `.viol` across all 16 readings,
    regardless of legality, genuineness, or proportionality. -/
theorem art9_forum_externum_national_security_always_violates (r : Articles8to11Reading)
    (inp : Art9Input) (form : ManifestationForm)
    (hc : inp.cogencySeriousnessCohesion = .yes)
    (hd : inp.dimension = .forumExternum form)
    (hi : inp.interferenceOrCoercion = .yes)
    (ha : inp.invokedAim = .nationalSecurity) :
    (evalArt9 r inp).status = .viol := by
  simp only [evalArt9, hc, hd, hi, ha]
  apply statusTag_and_viol_left_no_conf
  · exact threeStage_aim_outside_closed_list_always_violates _ rfl (by rfl)
  · cases r.narrowArt9ManifestationMargin <;> decide

/-- Invoking `.economicWellBeingOfCountry` under Art. 9 § 2 ALWAYS yields `.viol`. -/
theorem art9_forum_externum_economic_well_being_always_violates (r : Articles8to11Reading)
    (inp : Art9Input) (form : ManifestationForm)
    (hc : inp.cogencySeriousnessCohesion = .yes)
    (hd : inp.dimension = .forumExternum form)
    (hi : inp.interferenceOrCoercion = .yes)
    (ha : inp.invokedAim = .economicWellBeingOfCountry) :
    (evalArt9 r inp).status = .viol := by
  simp only [evalArt9, hc, hd, hi, ha]
  apply statusTag_and_viol_left_no_conf
  · exact threeStage_aim_outside_closed_list_always_violates _ rfl (by rfl)
  · cases r.narrowArt9ManifestationMargin <;> decide

/-- **B5 Fix Theorem (*Eweida* — Chaplin Hospital Hygiene)**: A proportionate preventive health
    or safety restriction (`protectionOfHealthOrMorals` or `publicSafety`) backed by a concrete
    *risk* (`concreteSafetyOrHealthRisk := .yes`) succeeds (`.sat`) across ALL 16 readings even
    when NO actual realized third-party harm has occurred (`concreteThirdPartyHarmShown := .no`). -/
theorem art9_eweida_chaplin_preventive_health_risk_without_realized_harm_is_sat
    (r : Articles8to11Reading) (form : ManifestationForm) :
    (evalArt9 r {
      dimension := .forumExternum form
      cogencySeriousnessCohesion := .yes
      interferenceOrCoercion := .yes
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .protectionOfHealthOrMorals
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateMeasure := .yes
      concreteThirdPartyHarmShown := .no
      concreteSafetyOrHealthRisk := .yes
      ulteriorPurposeArt18 := .no
    }).status = .sat := by
  cases r with
  | mk a8 a9 a10 a11 =>
    cases a9 <;> rfl

/-- Contrast theorem: a lawful, genuine, proportionate restriction on *forum externum*
    pursuing `.publicSafety` with concrete safety risk yields `.sat` across all 16 readings. -/
theorem art9_forum_externum_public_safety_can_be_sat (r : Articles8to11Reading) (form : ManifestationForm) :
    (evalArt9 r {
      dimension := .forumExternum form
      cogencySeriousnessCohesion := .yes
      interferenceOrCoercion := .yes
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .publicSafety
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateMeasure := .yes
      concreteThirdPartyHarmShown := .no
      concreteSafetyOrHealthRisk := .yes
      ulteriorPurposeArt18 := .no
    }).status = .sat := by
  cases r with
  | mk a8 a9 a10 a11 =>
    cases a9 <;> rfl

/-- Axis 2 interpretive sensitivity (*Eweida* vs *S.A.S. v. France* [GC]):
    under `.protectionOfRightsAndFreedomsOfOthers`, when no concrete third-party harm is shown,
    narrow manifestation margin yields `.viol` whereas wide margin yields `.sat`. -/
theorem art9_margin_sensitivity_eweida_vs_sas :
    let inp : Art9Input := {
      dimension := .forumExternum .practice
      cogencySeriousnessCohesion := .yes
      interferenceOrCoercion := .yes
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .protectionOfRightsAndFreedomsOfOthers
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateMeasure := .yes
      concreteThirdPartyHarmShown := .no
      concreteSafetyOrHealthRisk := .unknown
      ulteriorPurposeArt18 := .no
    }
    (evalArt9 r_strictRights inp).status = .viol ∧
    (evalArt9 r_wideMargin inp).status = .sat := by
  decide

/-- **B7 Reason Preservation Theorem (Art. 9)**: Under narrow margin, unknown factual harm and
    unknown evaluative proportionality preserve BOTH `.missingFact` and `.openTexture`. -/
theorem art9_unknown_harm_and_proportionality_preserves_both_reasons :
    let v := evalArt9 r_strictRights {
      dimension := .forumExternum .practice
      cogencySeriousnessCohesion := .yes
      interferenceOrCoercion := .yes
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .protectionOfRightsAndFreedomsOfOthers
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateMeasure := .unknown
      concreteThirdPartyHarmShown := .unknown
      ulteriorPurposeArt18 := .no
    }
    v.status = .undet ∧ v.hasOpenTexture = true ∧ v.hasMissingFact = true := by
  decide

/-! #### 9.5 Article 10 Theorems (*Handyside*, *Sunday Times*, *Garaudy*, *Perincek* [GC],
        *Delfi* [GC], & *Magyar Helsinki Bizottsag* [GC]) -/

private theorem evalDelfi_never_conf (r : Articles8to11Reading) (d : DelfiIntermediaryCriteria) :
    (evalDelfiIntermediaryFactors r d).status ≠ .conf := by
  simp only [evalDelfiIntermediaryFactors]
  cases r.strictArt10PressAndPublicInterestScrutiny <;>
  cases d.contextManifestlyUnlawfulHateOrViolence <;>
  cases d.intermediaryPreventiveMeasuresInsufficient <;>
  cases d.actualAuthorLiabilityUnfeasible <;>
  cases d.sanctionModerateNotChilling <;>
  decide

/-- Invoking `.economicWellBeingOfCountry` under Art. 10 (whether under § 2 or § 1 s.3
    broadcasting licensing) ALWAYS yields `.viol` for in-scope non-Art.-17 expression across
    all 16 readings. -/
theorem art10_economic_well_being_always_violates (r : Articles8to11Reading) (inp : Art10Input)
    (hscope : art10CategoryInScope inp.speechCategory = true)
    (h17 : inp.art17DestructionOfRightsAimed = .no)
    (hi : inp.interference = .yes)
    (ha : inp.invokedAim = .economicWellBeingOfCountry) :
    (evalArt10 r inp).status = .viol := by
  have hAimFalse :
      (if inp.broadcastingLicensingMeasure then art10PermittedAimOrLicensing inp.invokedAim
       else art10AllowedAim inp.invokedAim) = false := by
    cases inp.broadcastingLicensingMeasure <;>
      simp [ha, art10AllowedAim, art10PermittedAimOrLicensing]
  cases hcat : inp.speechCategory with
  | politicalOrPublicInterestPress =>
    simp only [evalArt10, hi, h17, hcat]
    apply statusTag_and_viol_left_no_conf
    · exact threeStage_aim_outside_closed_list_always_violates _ rfl hAimFalse
    · cases r.strictArt10PressAndPublicInterestScrutiny <;>
      cases inp.priorRestraintOrChillingCriminalSanction <;>
      cases inp.publicWatchdogCompellingReasonsShown <;> decide
  | publicInterestAccessToInformation c =>
    simp only [art10CategoryInScope, hcat, Bool.and_eq_true, beq_iff_eq] at hscope
    rcases hscope with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    simp only [evalArt10, hi, h17, hcat, evalMagyarHelsinkiScope, h1, h2, h3, h4]
    change (evalThreeStageInterference _ |>.and _).status = .viol
    apply statusTag_and_viol_left_no_conf
    · exact threeStage_aim_outside_closed_list_always_violates _ rfl hAimFalse
    · cases r.strictArt10PressAndPublicInterestScrutiny <;>
      cases inp.priorRestraintOrChillingCriminalSanction <;>
      cases inp.publicWatchdogCompellingReasonsShown <;> decide
  | intermediaryPlatformLiability d =>
    simp only [evalArt10, hi, h17, hcat]
    apply statusTag_and_viol_left_no_conf
    · exact threeStage_aim_outside_closed_list_always_violates _ rfl hAimFalse
    · exact evalDelfi_never_conf r d
  | artisticOrAcademic =>
    simp only [evalArt10, hi, h17, hcat]
    exact threeStage_aim_outside_closed_list_always_violates _ rfl hAimFalse
  | commercial =>
    simp only [evalArt10, hi, h17, hcat]
    exact threeStage_aim_outside_closed_list_always_violates _ rfl hAimFalse
  | hateSpeechAllegation =>
    simp only [evalArt10, hi, h17, hcat]
    exact threeStage_aim_outside_closed_list_always_violates _ rfl hAimFalse

/-- **B3 Fix Theorem (Category-Independent Art. 17 Gate)**: *Garaudy* / *Norwood* / *Perincek* [GC]
    Art. 17 guillotine applies INDEPENDENTLY of `speechCategory` (including
    `politicalOrPublicInterestPress`) whenever `interference = .yes` and
    `art17DestructionOfRightsAimed = .yes`. -/
theorem art10_art17_applies_independent_of_speech_category (r : Articles8to11Reading) (inp : Art10Input)
    (hi : inp.interference = .yes)
    (h17 : inp.art17DestructionOfRightsAimed = .yes) :
    (evalArt10 r inp).status = .sat := by
  simp [evalArt10, hi, h17, Verdict.mkSat]

/-- **B3 Fix Theorem (No Interference Shortcut)**: When there is NO state interference
    (`interference = .no` and no inconsistent prior restraint), `evalArt10` returns `.sat`
    directly — NEVER returning `.undet` solely from an irrelevant `.unknown` Art. 17 threshold. -/
theorem art10_no_interference_is_sat_even_with_unknown_art17 (r : Articles8to11Reading) (inp : Art10Input)
    (hi : inp.interference = .no)
    (hpr : inp.priorRestraintOrChillingCriminalSanction = false) :
    (evalArt10 r inp).status = .sat := by
  simp [evalArt10, hi, hpr, Verdict.mkSat]

/-- **B8 Consistency Theorem (Art. 10)**: Claiming a prior restraint or chilling criminal
    sanction while denying any interference (`interference = .no`) yields `.undet` with
    the explicit missing-fact label `"Art10:inconsistent_prior_restraint_without_interference"`. -/
theorem art10_inconsistent_prior_restraint_without_interference_is_missingFact
    (r : Articles8to11Reading) (inp : Art10Input)
    (hi : inp.interference = .no)
    (hpr : inp.priorRestraintOrChillingCriminalSanction = true) :
    (evalArt10 r inp).status = .undet ∧
    (evalArt10 r inp).uncertain = [.missingFact "Art10:inconsistent_prior_restraint_without_interference"] := by
  simp [evalArt10, hi, hpr, Verdict.mkMissing, Verdict.mkUndet]

/-- *Perincek v. Switzerland* [GC] (§ 114): when the extraordinary Art. 17 threshold is NOT met
    (`art17DestructionOfRightsAimed = .no`), Art. 10 § 2 three-stage scrutiny applies in full
    and a disproportionate sanction yields `.viol`. -/
theorem art10_perincek_no_art17_disproportionate_sanction_violates (r : Articles8to11Reading)
    (inp : Art10Input)
    (hcat : inp.speechCategory = .hateSpeechAllegation)
    (h17 : inp.art17DestructionOfRightsAimed = .no)
    (hi : inp.interference = .yes)
    (hp : inp.proportionateMeasure = .no) :
    (evalArt10 r inp).status = .viol := by
  simp only [evalArt10, hi, h17, hcat, evalThreeStageInterference, hp]
  cases inp.domesticLegalBasis <;>
  cases inp.lawAccessibleAndForeseeable <;>
  cases inp.broadcastingLicensingMeasure <;>
  cases art10AllowedAim inp.invokedAim <;>
  cases art10PermittedAimOrLicensing inp.invokedAim <;>
  cases inp.aimFactuallyGenuine <;>
  cases inp.pressingSocialNeed <;>
  cases inp.ulteriorPurposeArt18 <;>
  rfl

/-- Uncertain Art. 17 threshold (when `interference = .yes`) yields explicit `openTexture`
    across ALL speech categories, never silently triggering the Art. 17 guillotine. -/
theorem art10_uncertain_art17_threshold_is_openTexture (r : Articles8to11Reading) (inp : Art10Input)
    (hi : inp.interference = .yes)
    (h17 : inp.art17DestructionOfRightsAimed = .unknown) :
    (evalArt10 r inp).status = .undet ∧ (evalArt10 r inp).hasOpenTexture = true := by
  simp [evalArt10, hi, h17, Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.hasOpenTexture]

/-- *Handyside* / *Sunday Times*: under strict press scrutiny
    (`strictArt10PressAndPublicInterestScrutiny = true`), prior restraint or chilling criminal
    sanction on public-interest press without compelling reasons yields `.viol`. -/
theorem art10_sunday_times_prior_restraint_without_compelling_reasons_violates
    (r : Articles8to11Reading) (inp : Art10Input)
    (hr : r.strictArt10PressAndPublicInterestScrutiny = true)
    (hcat : inp.speechCategory = .politicalOrPublicInterestPress)
    (h17 : inp.art17DestructionOfRightsAimed = .no)
    (hpr : inp.priorRestraintOrChillingCriminalSanction = true)
    (hi : inp.interference = .yes)
    (hcr : inp.publicWatchdogCompellingReasonsShown = .no) :
    (evalArt10 r inp).status = .viol := by
  simp only [evalArt10, hi, h17, hcat, hr, hpr, hcr, Bool.and_self, ↓reduceIte]
  apply statusTag_and_viol_right_no_conf
  · exact evalThreeStage_never_conf _
  · rfl

/-- **B7 Reason Preservation Theorem (Art. 10)**: On a prior restraint of public-interest press
    under `r_strictRights`, unknown proportionality AND unknown compelling reasons preserve BOTH
    `.openTexture` and `.missingFact`. -/
theorem art10_unknown_prop_and_compelling_reasons_preserves_both_reasons :
    let v := evalArt10 r_strictRights {
      speechCategory := .politicalOrPublicInterestPress
      art17DestructionOfRightsAimed := .no
      interference := .yes
      priorRestraintOrChillingCriminalSanction := true
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .protectionOfReputationOrRightsOfOthers
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateMeasure := .unknown
      publicWatchdogCompellingReasonsShown := .unknown
      ulteriorPurposeArt18 := .no
    }
    v.status = .undet ∧ v.hasOpenTexture = true ∧ v.hasMissingFact = true := by
  decide

/-- **B9.2 Theorem (*Delfi AS v. Estonia* [GC] vs *MTE and Index.hu*)**:
    1. When all four *Delfi* factors hold (manifestly unlawful hate speech, insufficient portal
       measures, unfeasible author liability, moderate sanction), intermediary liability is `.sat`.
    2. When comments are NOT manifestly unlawful hate speech/violence (*MTE*), intermediary
       liability yields `.viol` across all 16 readings.
    3. When intermediary preventive measures WERE sufficient, Axis 3 separates strict *MTE*
       scrutiny (`.viol`) from wider *Delfi* margin (`.sat`). -/
theorem art10_delfi_gc_and_mte_intermediary_liability :
    let mkDelfi (ctx meas : TriBool) : Art10Input := {
      speechCategory := .intermediaryPlatformLiability {
        contextManifestlyUnlawfulHateOrViolence := ctx
        intermediaryPreventiveMeasuresInsufficient := meas
        actualAuthorLiabilityUnfeasible := .yes
        sanctionModerateNotChilling := .yes
      }
      art17DestructionOfRightsAimed := .no
      interference := .yes
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .protectionOfReputationOrRightsOfOthers
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateMeasure := .yes
      ulteriorPurposeArt18 := .no
    }
    (evalArt10 r_strictRights (mkDelfi .yes .yes)).status = .sat ∧
    (evalArt10 r_wideMargin (mkDelfi .no .yes)).status = .viol ∧
    (evalArt10 r_strictRights (mkDelfi .yes .no)).status = .viol ∧
    (evalArt10 r_wideMargin (mkDelfi .yes .no)).status = .sat := by
  decide

/-- **B9.2 Theorem (*Magyar Helsinki Bizottsag v. Hungary* [GC] §§ 157–170)**:
    1. When all four threshold criteria are met, refusing State-held information without a
       proportionate Art. 10 § 2 justification yields `.viol`.
    2. When the requested information is NOT ready and available (`.no`), the claim falls
       outside Art. 10 § 1 scope (`.sat`).
    3. When criteria are `.unknown`, the evaluator returns `.undet` preserving BOTH
       `.openTexture` and `.missingFact` (never silently `.sat`). -/
theorem art10_magyar_helsinki_gc_access_to_information :
    let mkAccess (c : MagyarHelsinkiCriteria) (prop : TriBool) : Art10Input := {
      speechCategory := .publicInterestAccessToInformation c
      art17DestructionOfRightsAimed := .no
      interference := .yes
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .protectionOfReputationOrRightsOfOthers
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateMeasure := prop
      ulteriorPurposeArt18 := .no
    }
    let allYes : MagyarHelsinkiCriteria := ⟨.yes, .yes, .yes, .yes⟩
    let notReady : MagyarHelsinkiCriteria := ⟨.yes, .yes, .yes, .no⟩
    let allUnk : MagyarHelsinkiCriteria := ⟨.unknown, .unknown, .unknown, .unknown⟩
    let vUnk := evalArt10 r_orthodox (mkAccess allUnk .yes)
    (evalArt10 r_orthodox (mkAccess allYes .no)).status = .viol ∧
    (evalArt10 r_orthodox (mkAccess notReady .no)).status = .sat ∧
    vUnk.status = .undet ∧ vUnk.hasOpenTexture = true ∧ vUnk.hasMissingFact = true := by
  decide

/-- Art. 10 § 1 sentence 3 permits lawful, proportionate broadcasting/television/cinema
    licensing, whereas invoking that aim outside a licensing regime is rejected under § 2. -/
theorem art10_broadcasting_licensing_par1_s3_vs_par2 (r : Articles8to11Reading) :
    let base (isLic : Bool) : Art10Input := {
      speechCategory := .commercial
      art17DestructionOfRightsAimed := .no
      broadcastingLicensingMeasure := isLic
      interference := .yes
      priorRestraintOrChillingCriminalSanction := false
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .broadcastingTelevisionCinemaLicensing
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateMeasure := .yes
      ulteriorPurposeArt18 := .no
    }
    (evalArt10 r (base true)).status = .sat ∧
    (evalArt10 r (base false)).status = .viol := by
  exact ⟨rfl, rfl⟩

/-! #### 9.6 Article 11 Theorems (*Kudrevicius* [GC], *Demir and Baykara* [GC],
        & Art. 11 § 2 Sentence 2 Full Three-Stage Scrutiny) -/

private theorem evalArt11_extra_never_conf (r : Articles8to11Reading) (inp : Art11Input) :
    let vEssence : Verdict :=
      if inp.destroysEssenceOfRight then
        match inp.specialCategory with
        | .ordinaryCivilian => Verdict.mkViol "Art.11:destroys_essence_of_right"
        | .armedForces | .police | .administrationOfState =>
          Verdict.mkViol "Art.11_2_s2:destroys_essence_of_right"
      else Verdict.mkSat
    let vMinorDisruption : Verdict :=
      match inp.specialCategory with
      | .ordinaryCivilian =>
        if r.broadArt11AssemblyAndUnionProtection &&
           inp.activityKind == .peacefulAssembly &&
           inp.punitiveDispersalForMinorDisruption then
          match inp.sporadicViolenceByOthers with
          | .no => Verdict.mkViol "Art.11_Kudrevicius:punitive_dispersal_for_minor_disruption"
          | .yes => Verdict.mkSat
          | .unknown => Verdict.mkMissing "Art.11:sporadic_violence_by_others_fact"
        else Verdict.mkSat
      | .armedForces | .police | .administrationOfState => Verdict.mkSat
    (vEssence.and vMinorDisruption).status ≠ .conf := by
  cases inp.destroysEssenceOfRight <;>
  cases inp.specialCategory <;>
  cases r.broadArt11AssemblyAndUnionProtection <;>
  cases inp.activityKind <;>
  cases inp.punitiveDispersalForMinorDisruption <;>
  cases inp.sporadicViolenceByOthers <;>
  decide

/-- **B9.3 Theorem (*Kudrevicius* [GC] § 92)**: An assembly where the applicant personally has
    non-peaceful intentions/conduct falls outside Art. 11 § 1's scope of "peaceful assembly". -/
theorem art11_non_peaceful_assembly_outside_scope (r : Articles8to11Reading) (inp : Art11Input)
    (hk : inp.activityKind = .peacefulAssembly)
    (hp : inp.applicantPeacefulIntentAndConduct = .no) :
    (evalArt11 r inp).status = .sat := by
  simp [evalArt11, hk, hp, Verdict.mkSat]

/-- **B9.3 Theorem (ECtHR Art. 11 Guide §§ 25–28)**: An applicant who incites violence falls
    outside Art. 11 § 1's scope of "peaceful assembly". -/
theorem art11_incitement_to_violence_outside_scope (r : Articles8to11Reading) (inp : Art11Input)
    (hk : inp.activityKind = .peacefulAssembly)
    (hinc : inp.applicantIncitementToViolence = .yes) :
    (evalArt11 r inp).status = .sat := by
  cases hown : inp.applicantPeacefulIntentAndConduct <;>
    simp [evalArt11, hk, hown, hinc, Verdict.mkSat]

/-- **B9.3 Theorem (*Kudrevicius* [GC] § 94 / *Ziliberberg*)**: Sporadic violence by OTHER
    participants does NOT strip a peaceful, non-inciting individual applicant of Art. 11 § 1
    protection: a disproportionate sanction against that peaceful individual STILL yields `.viol`
    across all 16 readings even when `sporadicViolenceByOthers = .yes`. -/
theorem art11_sporadic_violence_by_others_does_not_strip_protection
    (r : Articles8to11Reading) (inp : Art11Input)
    (hk : inp.activityKind = .peacefulAssembly)
    (hown : inp.applicantPeacefulIntentAndConduct = .yes)
    (hinc : inp.applicantIncitementToViolence = .no)
    (hoth : inp.sporadicViolenceByOthers = .yes)
    (hi : inp.interference = .yes)
    (hprop : inp.proportionateMeasure = .no) :
    (evalArt11 r inp).status = .viol := by
  simp only [evalArt11, hk, hown, hinc, hi, Verdict.allOf]
  apply statusTag_and_viol_left_no_conf
  · simp only [evalThreeStageInterference, hprop]
    cases inp.domesticLegalBasis <;>
    cases inp.lawAccessibleAndForeseeable <;>
    cases art11AllowedAim inp.invokedAim <;>
    cases inp.aimFactuallyGenuine <;>
    cases inp.pressingSocialNeed <;>
    cases inp.ulteriorPurposeArt18 <;>
    rfl
  · simpa [hk, hoth] using evalArt11_extra_never_conf r inp

/-- Invoking `.economicWellBeingOfCountry` under Art. 11 (for BOTH ordinary civilians AND
    Art. 11 § 2 sentence 2 special categories) ALWAYS yields `.viol` across all 16 readings. -/
theorem art11_economic_well_being_always_violates (r : Articles8to11Reading) (inp : Art11Input)
    (hown : inp.applicantPeacefulIntentAndConduct = .yes)
    (hinc : inp.applicantIncitementToViolence = .no)
    (hi : inp.interference = .yes)
    (ha : inp.invokedAim = .economicWellBeingOfCountry) :
    (evalArt11 r inp).status = .viol := by
  cases hk : inp.activityKind <;>
  · simp only [evalArt11, hk, hown, hinc, hi, Verdict.allOf]
    apply statusTag_and_viol_left_no_conf
    · exact threeStage_aim_outside_closed_list_always_violates _ rfl (by simp [ha, art11AllowedAim])
    · simpa [hk] using evalArt11_extra_never_conf r inp

/-- Unlike Art. 10 § 2, invoking `.territorialIntegrity` under Art. 11 § 2 ALWAYS yields `.viol`. -/
theorem art11_territorial_integrity_always_violates (r : Articles8to11Reading) (inp : Art11Input)
    (hown : inp.applicantPeacefulIntentAndConduct = .yes)
    (hinc : inp.applicantIncitementToViolence = .no)
    (hi : inp.interference = .yes)
    (ha : inp.invokedAim = .territorialIntegrity) :
    (evalArt11 r inp).status = .viol := by
  cases hk : inp.activityKind <;>
  · simp only [evalArt11, hk, hown, hinc, hi, Verdict.allOf]
    apply statusTag_and_viol_left_no_conf
    · exact threeStage_aim_outside_closed_list_always_violates _ rfl (by simp [ha, art11AllowedAim])
    · simpa [hk] using evalArt11_extra_never_conf r inp

/-- **B1 Fix Theorem (ECtHR Art. 11 Guide §§ 302–305)**: A restriction on a police trade union
    under Art. 11 § 2 sentence 2 STILL requires a pressing social need; when
    `pressingSocialNeed := .no`, it ALWAYS yields `.viol` across all 16 readings. -/
theorem art11_police_union_no_pressing_social_need_violates
    (r : Articles8to11Reading) (inp : Art11Input)
    (hk : inp.activityKind = .tradeUnionAndCollectiveBargaining)
    (hs : inp.specialCategory = .police)
    (hi : inp.interference = .yes)
    (hneed : inp.pressingSocialNeed = .no) :
    (evalArt11 r inp).status = .viol := by
  simp only [evalArt11, hk, hs, hi, Verdict.allOf]
  apply statusTag_and_viol_left_no_conf
  · simp only [evalThreeStageInterference, hneed]
    cases inp.domesticLegalBasis <;>
    cases inp.lawAccessibleAndForeseeable <;>
    cases art11AllowedAim inp.invokedAim <;>
    cases inp.aimFactuallyGenuine <;>
    cases inp.proportionateMeasure <;>
    cases inp.ulteriorPurposeArt18 <;>
    rfl
  · cases inp.destroysEssenceOfRight <;> decide

/-- **B1 Fix Theorem (Genuine Aim Required under Art. 11 § 2 s.2)**: Restrictions on armed forces,
    police, or state administration STILL require a factually genuine legitimate aim from Art. 11's
    closed list (`aimFactuallyGenuine = .no` yields `.viol`). -/
theorem art11_special_category_aim_not_genuine_violates
    (r : Articles8to11Reading) (inp : Art11Input)
    (hk : inp.activityKind = .tradeUnionAndCollectiveBargaining)
    (hs : inp.specialCategory = .administrationOfState ∨
          inp.specialCategory = .armedForces ∨
          inp.specialCategory = .police)
    (hi : inp.interference = .yes)
    (hg : inp.aimFactuallyGenuine = .no) :
    (evalArt11 r inp).status = .viol := by
  rcases hs with hs | hs | hs <;>
  · simp only [evalArt11, hk, hs, hi, Verdict.allOf]
    apply statusTag_and_viol_left_no_conf
    · simp only [evalThreeStageInterference, hg]
      cases inp.domesticLegalBasis <;>
      cases inp.lawAccessibleAndForeseeable <;>
      cases art11AllowedAim inp.invokedAim <;>
      cases inp.pressingSocialNeed <;>
      cases inp.proportionateMeasure <;>
      cases inp.ulteriorPurposeArt18 <;>
      rfl
    · cases inp.destroysEssenceOfRight <;> decide

/-- *Demir and Baykara v. Turkey* [GC] (§§ 97, 119) + **B8 Fix**: Destroying the very essence
    of trade-union/association rights ALWAYS yields `.viol` across ALL categories — BOTH
    `ordinaryCivilian` AND `administrationOfState` / `armedForces` / `police`. -/
theorem art11_demir_and_baykara_essence_protection_all_categories
    (r : Articles8to11Reading) (inp : Art11Input)
    (hk : inp.activityKind = .tradeUnionAndCollectiveBargaining)
    (hi : inp.interference = .yes)
    (he : inp.destroysEssenceOfRight = true) :
    (evalArt11 r inp).status = .viol := by
  simp only [evalArt11, hk, hi, he, ↓reduceIte, Verdict.allOf]
  apply statusTag_and_viol_right_no_conf
  · exact evalThreeStage_never_conf _
  · cases inp.specialCategory <;>
    cases r.broadArt11AssemblyAndUnionProtection <;>
    cases inp.punitiveDispersalForMinorDisruption <;>
    cases inp.sporadicViolenceByOthers <;>
    rfl

/-- Art. 11 § 2 sentence 2 ("lawful restrictions") STILL requires a domestic legal basis;
    a lawless restriction on armed forces, police, or state administration violates Art. 11. -/
theorem art11_special_category_still_requires_lawfulness (r : Articles8to11Reading) (inp : Art11Input)
    (hk : inp.activityKind = .tradeUnionAndCollectiveBargaining)
    (hs : inp.specialCategory = .police)
    (hi : inp.interference = .yes)
    (hl : inp.domesticLegalBasis = .no) :
    (evalArt11 r inp).status = .viol := by
  simp only [evalArt11, hk, hs, hi, Verdict.allOf]
  apply statusTag_and_viol_left_no_conf
  · exact threeStage_no_legal_basis_always_violates _ rfl hl
  · cases inp.destroysEssenceOfRight <;> decide

/-- **B8 Consistency Theorem (Art. 11)**: Claiming essence destruction or punitive dispersal while
    denying any interference (`interference = .no`) yields `.undet (.missingFact ...)`. -/
theorem art11_inconsistent_essence_destruction_without_interference_is_missingFact
    (r : Articles8to11Reading) (inp : Art11Input)
    (hk : inp.activityKind = .tradeUnionAndCollectiveBargaining)
    (hi : inp.interference = .no)
    (he : inp.destroysEssenceOfRight = true) :
    (evalArt11 r inp).status = .undet ∧ (evalArt11 r inp).hasMissingFact = true := by
  simp [evalArt11, hk, hi, he, Verdict.mkMissing, Verdict.mkUndet, Verdict.hasMissingFact]

/-- Axis 4 interpretive sensitivity (*Kudrevicius* [GC]): punitive dispersal solely for
    minor non-violent disruption of a peaceful assembly yields `.viol` under broad assembly
    protection vs `.sat` under wide public-order margin when otherwise proportionate. -/
theorem art11_kudrevicius_reading_sensitivity :
    let inp : Art11Input := {
      activityKind := .peacefulAssembly
      applicantPeacefulIntentAndConduct := .yes
      applicantIncitementToViolence := .no
      sporadicViolenceByOthers := .no
      specialCategory := .ordinaryCivilian
      destroysEssenceOfRight := false
      interference := .yes
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .preventionOfDisorderOrCrime
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateMeasure := .yes
      punitiveDispersalForMinorDisruption := true
      ulteriorPurposeArt18 := .no
    }
    (evalArt11 r_strictRights inp).status = .viol ∧
    (evalArt11 r_wideMargin inp).status = .sat := by
  decide

/-! #### 9.7 Horizontal Rights Conflict Theorems (*Von Hannover (no. 2)* [GC] & *Axel Springer* [GC]) -/

/-- When Art. 8 privacy and Art. 10 press freedom BOTH engage and domestic courts FAILED
    to conduct *Von Hannover (no. 2)* / *Axel Springer* criteria balancing, the verdict
    is ALWAYS `.conf` with a non-empty `NormativeCollision` list across all 16 readings. -/
theorem horizontal_conflict_without_domestic_balancing_is_conf (r : Articles8to11Reading)
    (inp : HorizontalConflictInput)
    (h8 : inp.art8PrivacyClaimEngaged = .yes)
    (h10 : inp.art10ExpressionClaimEngaged = .yes)
    (hbal : inp.domesticCourtsAppliedVonHannoverBalancing = .no) :
    (evalArt8Art10HorizontalConflict r inp).status = .conf ∧
    (evalArt8Art10HorizontalConflict r inp).collisions ≠ [] := by
  simp [evalArt8Art10HorizontalConflict, h8, h10, hbal, Verdict.mkConf]

/-- **B4.4 & B7.2 Fix Theorem**: When BOTH Art. 8 and Art. 10 applicability are `.unknown`,
    BOTH missing facts are accumulated via `Verdict.and`. -/
theorem horizontal_conflict_both_unknown_engagement_accumulates_both_missing_facts
    (r : Articles8to11Reading) (inp : HorizontalConflictInput)
    (h8 : inp.art8PrivacyClaimEngaged = .unknown)
    (h10 : inp.art10ExpressionClaimEngaged = .unknown) :
    (evalArt8Art10HorizontalConflict r inp).status = .undet ∧
    (evalArt8Art10HorizontalConflict r inp).uncertain =
      [.missingFact "Art.8-10:art8_engagement_fact",
       .missingFact "Art.8-10:art10_engagement_fact"] := by
  simp [evalArt8Art10HorizontalConflict, h8, h10, Verdict.mkMissing, Verdict.mkUndet,
    Verdict.and, StatusTag.and]

/-- **B4.3 Fix Theorem**: When all six *Von Hannover* / *Axel Springer* criteria are `.unknown`
    (after domestic balancing was performed), `evalArt8Art10HorizontalConflict` NEVER returns `.sat`;
    it returns `.undet` with BOTH `.missingFact` and `.openTexture` preserved across all 16 readings. -/
theorem horizontal_conflict_all_unknown_criteria_never_sat (r : Articles8to11Reading)
    (fav : HorizontalFavouredRight) (hfav : fav ≠ .notYetBalanced) :
    let v := evalArt8Art10HorizontalConflict r {
      actorAndCaseLabel := "AllUnknownCriteria"
      art8PrivacyClaimEngaged := .yes
      art10ExpressionClaimEngaged := .yes
      domesticCourtsAppliedVonHannoverBalancing := .yes
      domesticBalanceFavoured := fav
      domesticBalanceWithinStrasbourgMargin := .yes
      criteria := {}
    }
    v.status = .undet ∧ v.hasMissingFact = true ∧ v.hasOpenTexture = true := by
  cases fav with
  | notYetBalanced => exact absurd rfl hfav
  | favouredArt8Privacy =>
    cases r with
    | mk a8 a9 a10 a11 =>
      cases a8 <;> cases a9 <;> cases a10 <;> cases a11 <;> decide
  | favouredArt10Expression =>
    cases r with
    | mk a8 a9 a10 a11 =>
      cases a8 <;> cases a9 <;> cases a10 <;> cases a11 <;> decide

/-- **B8 Consistency Theorem (Horizontal Conflict)**: Claiming domestic balancing was applied
    while setting `domesticBalanceFavoured = .notYetBalanced` yields `.undet (.missingFact ...)`. -/
theorem horizontal_conflict_balanced_without_direction_is_missingFact
    (r : Articles8to11Reading) (inp : HorizontalConflictInput)
    (h8 : inp.art8PrivacyClaimEngaged = .yes)
    (h10 : inp.art10ExpressionClaimEngaged = .yes)
    (hbal : inp.domesticCourtsAppliedVonHannoverBalancing = .yes)
    (hfav : inp.domesticBalanceFavoured = .notYetBalanced) :
    (evalArt8Art10HorizontalConflict r inp).status = .undet ∧
    (evalArt8Art10HorizontalConflict r inp).hasMissingFact = true := by
  simp [evalArt8Art10HorizontalConflict, h8, h10, hbal, hfav,
    Verdict.mkMissing, Verdict.mkUndet, Verdict.hasMissingFact]

/-- When domestic courts performed *Von Hannover* balancing with all criteria known and compliant
    but compliance with Strasbourg's margin remains evaluative (`.unknown`), the verdict is
    `.undet` with `hasOpenTexture = true`. -/
theorem horizontal_conflict_unresolved_evaluative_balance_is_openTexture (r : Articles8to11Reading) :
    let v := evalArt8Art10HorizontalConflict r {
      actorAndCaseLabel := "MarginEvaluative"
      art8PrivacyClaimEngaged := .yes
      art10ExpressionClaimEngaged := .yes
      domesticCourtsAppliedVonHannoverBalancing := .yes
      domesticBalanceFavoured := .favouredArt10Expression
      domesticBalanceWithinStrasbourgMargin := .unknown
      criteria := {
        contributionToPublicInterestDebate := .yes
        notorietyAndSubjectMatter := .yes
        priorConductOfPersonConcerned := .yes
        methodOfObtainingInformationAndVeracity := .yes
        contentFormAndConsequencesOfPublication := .yes
        severityOfSanctionImposed := .yes
      }
    }
    v.status = .undet ∧ v.hasOpenTexture = true := by
  cases r with
  | mk a8 a9 a10 a11 =>
    cases a8 <;> cases a9 <;> cases a10 <;> cases a11 <;> decide

/-- *Von Hannover (no. 2)* [GC] (§ 107) deference: when domestic courts properly applied all six
    criteria favouring Art. 10 on a matter of general-interest debate with lawful newsgathering
    and stayed within the margin of appreciation, the verdict is `.sat` across all 16 readings. -/
theorem horizontal_conflict_proper_von_hannover_balancing_is_sat (r : Articles8to11Reading) :
    (evalArt8Art10HorizontalConflict r {
      actorAndCaseLabel := "VonHannoverNo2_GC"
      art8PrivacyClaimEngaged := .yes
      art10ExpressionClaimEngaged := .yes
      domesticCourtsAppliedVonHannoverBalancing := .yes
      domesticBalanceFavoured := .favouredArt10Expression
      domesticBalanceWithinStrasbourgMargin := .yes
      criteria := {
        contributionToPublicInterestDebate := .yes
        notorietyAndSubjectMatter := .yes
        priorConductOfPersonConcerned := .yes
        methodOfObtainingInformationAndVeracity := .yes
        contentFormAndConsequencesOfPublication := .yes
        severityOfSanctionImposed := .yes
      }
    }).status = .sat := by
  cases r; rfl

/-- *Axel Springer* [GC] directional contradiction: when domestic courts favoured Art. 8 privacy
    despite ALL FIVE substantive criteria favouring Art. 10 press freedom, the verdict is `.viol`
    across all 16 readings. -/
theorem horizontal_conflict_axel_springer_all_press_factors_contradict_art8_priority
    (r : Articles8to11Reading) :
    (evalArt8Art10HorizontalConflict r {
      actorAndCaseLabel := "AxelSpringer_GC"
      art8PrivacyClaimEngaged := .yes
      art10ExpressionClaimEngaged := .yes
      domesticCourtsAppliedVonHannoverBalancing := .yes
      domesticBalanceFavoured := .favouredArt8Privacy
      domesticBalanceWithinStrasbourgMargin := .yes
      criteria := {
        contributionToPublicInterestDebate := .yes
        notorietyAndSubjectMatter := .yes
        priorConductOfPersonConcerned := .yes
        methodOfObtainingInformationAndVeracity := .yes
        contentFormAndConsequencesOfPublication := .yes
        severityOfSanctionImposed := .yes
      }
    }).status = .viol := by
  cases r; rfl

/-- Mirror directional contradiction: when domestic courts favoured Art. 10 expression despite
    ALL FIVE substantive criteria favouring Art. 8 privacy, the verdict is `.viol` across all
    16 readings. -/
theorem horizontal_conflict_all_privacy_factors_contradict_art10_priority
    (r : Articles8to11Reading) :
    (evalArt8Art10HorizontalConflict r {
      actorAndCaseLabel := "PurePrivacyIntrusion"
      art8PrivacyClaimEngaged := .yes
      art10ExpressionClaimEngaged := .yes
      domesticCourtsAppliedVonHannoverBalancing := .yes
      domesticBalanceFavoured := .favouredArt10Expression
      domesticBalanceWithinStrasbourgMargin := .yes
      criteria := {
        contributionToPublicInterestDebate := .no
        notorietyAndSubjectMatter := .no
        priorConductOfPersonConcerned := .no
        methodOfObtainingInformationAndVeracity := .no
        contentFormAndConsequencesOfPublication := .no
        severityOfSanctionImposed := .yes
      }
    }).status = .viol := by
  cases r; rfl

/-- When only one of Art. 8 or Art. 10 is engaged, no horizontal collision arises. -/
theorem horizontal_conflict_single_right_no_collision (r : Articles8to11Reading)
    (inp : HorizontalConflictInput)
    (h : inp.art8PrivacyClaimEngaged = .no ∨ inp.art10ExpressionClaimEngaged = .no) :
    (evalArt8Art10HorizontalConflict r inp).status = .sat := by
  rcases h with h8 | h10
  · simp [evalArt8Art10HorizontalConflict, h8, Verdict.mkSat]
  · cases h8 : inp.art8PrivacyClaimEngaged <;>
      simp [evalArt8Art10HorizontalConflict, h8, h10, Verdict.mkSat]

/-- An unresolved Art. 8–10 horizontal `.conf` dominates any conjunctive composition. -/
theorem horizontal_conflict_conf_dominates_conjunction (r : Articles8to11Reading)
    (inp : HorizontalConflictInput) (other : Verdict)
    (h8 : inp.art8PrivacyClaimEngaged = .yes)
    (h10 : inp.art10ExpressionClaimEngaged = .yes)
    (hbal : inp.domesticCourtsAppliedVonHannoverBalancing = .no) :
    ((evalArt8Art10HorizontalConflict r inp).and other).status = .conf := by
  have hc := (horizontal_conflict_without_domestic_balancing_is_conf r inp h8 h10 hbal).1
  rw [verdict_and_status, hc, statusTag_and_conf_absorbs]

/-! #### 9.8 Cross-Article Structural Contrast Theorems -/

/-- Exact cross-article asymmetry for `.nationalSecurity`: on an identical lawful,
    genuine, proportionate interference, Arts. 8, 10, and 11 evaluate to `.sat`,
    while Art. 9 *forum externum* evaluates to `.viol` (*Nolan and K. v. Russia* § 73). -/
theorem cross_article_national_security_asymmetry (r : Articles8to11Reading) :
    (evalArt8 r {
      limb := .correspondence, obligationKind := .negativeInterference,
      withinProtectedScope := .yes, interferenceOrStateFailure := .yes,
      domesticLegalBasis := .yes, lawAccessibleAndForeseeable := .yes,
      invokedAim := .nationalSecurity, aimFactuallyGenuine := .yes,
      pressingSocialNeed := .yes, proportionateOrFairBalance := .yes
    }).status = .sat ∧
    (evalArt9 r {
      dimension := .forumExternum .practice, cogencySeriousnessCohesion := .yes,
      interferenceOrCoercion := .yes, domesticLegalBasis := .yes,
      lawAccessibleAndForeseeable := .yes, invokedAim := .nationalSecurity,
      aimFactuallyGenuine := .yes, pressingSocialNeed := .yes,
      proportionateMeasure := .yes
    }).status = .viol ∧
    (evalArt10 r {
      speechCategory := .commercial, interference := .yes,
      domesticLegalBasis := .yes, lawAccessibleAndForeseeable := .yes,
      invokedAim := .nationalSecurity, aimFactuallyGenuine := .yes,
      pressingSocialNeed := .yes, proportionateMeasure := .yes
    }).status = .sat ∧
    (evalArt11 r {
      activityKind := .associationGeneral, interference := .yes,
      domesticLegalBasis := .yes, lawAccessibleAndForeseeable := .yes,
      invokedAim := .nationalSecurity, aimFactuallyGenuine := .yes,
      pressingSocialNeed := .yes, proportionateMeasure := .yes
    }).status = .sat := by
  cases r with
  | mk a8 a9 a10 a11 =>
    cases a8 <;> cases a9 <;> cases a10 <;> cases a11 <;> decide

/-- Exact cross-article asymmetry for `.economicWellBeingOfCountry`: on an identical
    lawful, genuine, proportionate interference, Art. 8 evaluates to `.sat`, while
    Arts. 9, 10, and 11 ALL evaluate to `.viol`. -/
theorem cross_article_economic_well_being_asymmetry (r : Articles8to11Reading) :
    (evalArt8 r {
      limb := .home, obligationKind := .negativeInterference,
      withinProtectedScope := .yes, interferenceOrStateFailure := .yes,
      domesticLegalBasis := .yes, lawAccessibleAndForeseeable := .yes,
      invokedAim := .economicWellBeingOfCountry, aimFactuallyGenuine := .yes,
      pressingSocialNeed := .yes, proportionateOrFairBalance := .yes
    }).status = .sat ∧
    (evalArt9 r {
      dimension := .forumExternum .practice, cogencySeriousnessCohesion := .yes,
      interferenceOrCoercion := .yes, domesticLegalBasis := .yes,
      lawAccessibleAndForeseeable := .yes, invokedAim := .economicWellBeingOfCountry,
      aimFactuallyGenuine := .yes, pressingSocialNeed := .yes,
      proportionateMeasure := .yes
    }).status = .viol ∧
    (evalArt10 r {
      speechCategory := .commercial, interference := .yes,
      domesticLegalBasis := .yes, lawAccessibleAndForeseeable := .yes,
      invokedAim := .economicWellBeingOfCountry, aimFactuallyGenuine := .yes,
      pressingSocialNeed := .yes, proportionateMeasure := .yes
    }).status = .viol ∧
    (evalArt11 r {
      activityKind := .associationGeneral, interference := .yes,
      domesticLegalBasis := .yes, lawAccessibleAndForeseeable := .yes,
      invokedAim := .economicWellBeingOfCountry, aimFactuallyGenuine := .yes,
      pressingSocialNeed := .yes, proportionateMeasure := .yes
    }).status = .viol := by
  cases r with
  | mk a8 a9 a10 a11 =>
    cases a8 <;> cases a9 <;> cases a10 <;> cases a11 <;> decide

/-- Exact internal Art. 9 bifurcation asymmetry (once cogency threshold is met): on identical
    lawful, proportionate, public-safety-aimed inputs with concrete safety risk, `forumInternum`
    yields `.viol` while `forumExternum` yields `.sat` across all 16 readings. -/
theorem art9_forum_internum_vs_externum_asymmetry (r : Articles8to11Reading) :
    (evalArt9 r {
      dimension := .forumInternum, cogencySeriousnessCohesion := .yes,
      interferenceOrCoercion := .yes, domesticLegalBasis := .yes,
      lawAccessibleAndForeseeable := .yes, invokedAim := .publicSafety,
      aimFactuallyGenuine := .yes, pressingSocialNeed := .yes,
      proportionateMeasure := .yes, concreteSafetyOrHealthRisk := .yes
    }).status = .viol ∧
    (evalArt9 r {
      dimension := .forumExternum .worship, cogencySeriousnessCohesion := .yes,
      interferenceOrCoercion := .yes, domesticLegalBasis := .yes,
      lawAccessibleAndForeseeable := .yes, invokedAim := .publicSafety,
      aimFactuallyGenuine := .yes, pressingSocialNeed := .yes,
      proportionateMeasure := .yes, concreteSafetyOrHealthRisk := .yes
    }).status = .sat := by
  cases r with
  | mk a8 a9 a10 a11 =>
    cases a9 <;> exact ⟨rfl, rfl⟩

/-! ### Objective-Only Non-Circular Evaluators (Judicial Balancing Locked to `.unknown`) -/

/-- Strip all evaluative judicial-balancing fields from `Art8Input`, forcing them to
    `.unknown` so callers cannot pre-supply proportionality or necessity conclusions. -/
def stripEvaluativeArt8 (inp : Art8Input) : Art8Input :=
  { inp with
    pressingSocialNeed := .unknown
    proportionateOrFairBalance := .unknown }

/-- Strip all evaluative judicial-balancing fields from `Art9Input`. -/
def stripEvaluativeArt9 (inp : Art9Input) : Art9Input :=
  { inp with
    pressingSocialNeed := .unknown
    proportionateMeasure := .unknown
    concreteThirdPartyHarmShown := .unknown
    concreteSafetyOrHealthRisk := .unknown }

/-- Strip all evaluative judicial-balancing fields from `Art10Input`, including
    evaluative *Delfi* intermediary-liability factors (`contextManifestlyUnlawfulHateOrViolence`,
    `intermediaryPreventiveMeasuresInsufficient`, `sanctionModerateNotChilling`),
    evaluative *Magyar Helsinki* access-to-information factors (`purposeOfRequestContributesToPublicDebate`,
    `natureOfInfoMeetsPublicInterestTest`) so callers cannot force an out-of-scope `.sat`
    bypass over hard legality violations, and preventing callers from smuggling an evaluative
    Art. 17 guillotine (`art17DestructionOfRightsAimed = .yes`). -/
def stripEvaluativeArt10 (inp : Art10Input) : Art10Input :=
  let cleanedCat :=
    match inp.speechCategory with
    | .intermediaryPlatformLiability c =>
      .intermediaryPlatformLiability
        { c with
          contextManifestlyUnlawfulHateOrViolence := .unknown
          intermediaryPreventiveMeasuresInsufficient := .unknown
          sanctionModerateNotChilling := .unknown }
    | .publicInterestAccessToInformation c =>
      .publicInterestAccessToInformation
        { c with
          purposeOfRequestContributesToPublicDebate := .unknown
          natureOfInfoMeetsPublicInterestTest := .unknown }
    | other => other
  let cleanedArt17 :=
    match inp.art17DestructionOfRightsAimed with
    | .yes => .unknown
    | other => other
  { inp with
    art17DestructionOfRightsAimed := cleanedArt17
    speechCategory := cleanedCat
    pressingSocialNeed := .unknown
    proportionateMeasure := .unknown
    publicWatchdogCompellingReasonsShown := .unknown }

/-- Strip all evaluative judicial-balancing fields from `Art11Input`. -/
def stripEvaluativeArt11 (inp : Art11Input) : Art11Input :=
  { inp with
    pressingSocialNeed := .unknown
    proportionateMeasure := .unknown }

/-- Non-circular objective-only Art. 8 evaluator: evaluates legality, closed-aim list,
    surveillance safeguards, and Art. 18 guards while locking necessity and fair balance
    to `.unknown`. -/
def evalArt8ObjectiveOnly (r : Articles8to11Reading) (inp : Art8Input) : Verdict :=
  evalArt8 r (stripEvaluativeArt8 inp)

/-- Non-circular objective-only Art. 9 evaluator: evaluates *forum internum* absoluteness,
    legality, and the Art. 9 § 2 closed-aim list (excluding national security per
    *Nolan and K.*) while locking evaluative balancing to `.unknown`. -/
def evalArt9ObjectiveOnly (r : Articles8to11Reading) (inp : Art9Input) : Verdict :=
  evalArt9 r (stripEvaluativeArt9 inp)

/-- Non-circular objective-only Art. 10 evaluator: evaluates Art. 17 bar, legality, and
    closed-aim list while locking necessity, proportionality, and compelling-reasons
    balancing to `.unknown`. -/
def evalArt10ObjectiveOnly (r : Articles8to11Reading) (inp : Art10Input) : Verdict :=
  evalArt10 r (stripEvaluativeArt10 inp)

/-- Non-circular objective-only Art. 11 evaluator: evaluates assembly/union legality,
    closed-aim list, and essence-destruction bars while locking necessity and
    proportionality to `.unknown`. -/
def evalArt11ObjectiveOnly (r : Articles8to11Reading) (inp : Art11Input) : Verdict :=
  evalArt11 r (stripEvaluativeArt11 inp)

/-- **Universal Non-Circularity Theorem (Art. 8)**: `evalArt8ObjectiveOnly` is
    mathematically invariant to any caller-supplied `pressingSocialNeed` or
    `proportionateOrFairBalance` value. -/
theorem evalArt8ObjectiveOnly_ignores_supplied_balancing
    (r : Articles8to11Reading) (inp : Art8Input) (n1 n2 p1 p2 : TriBool) :
    evalArt8ObjectiveOnly r { inp with pressingSocialNeed := n1, proportionateOrFairBalance := p1 } =
    evalArt8ObjectiveOnly r { inp with pressingSocialNeed := n2, proportionateOrFairBalance := p2 } := by
  rfl

/-- **Universal Non-Circularity Theorem (Art. 10)**: `evalArt10ObjectiveOnly` is
    mathematically invariant to any caller-supplied `pressingSocialNeed`,
    `proportionateMeasure`, or `publicWatchdogCompellingReasonsShown` value. -/
theorem evalArt10ObjectiveOnly_ignores_supplied_balancing
    (r : Articles8to11Reading) (inp : Art10Input) (n1 n2 p1 p2 c1 c2 : TriBool) :
    evalArt10ObjectiveOnly r
      { inp with pressingSocialNeed := n1, proportionateMeasure := p1,
                 publicWatchdogCompellingReasonsShown := c1 } =
    evalArt10ObjectiveOnly r
      { inp with pressingSocialNeed := n2, proportionateMeasure := p2,
                 publicWatchdogCompellingReasonsShown := c2 } := by
  rfl

/-- **Objective Hard-Boundary Proof (Art. 9 § 2 — *Nolan and K.*)**: Even when ALL
    evaluative prongs are locked to `.unknown`, invoking `.nationalSecurity` under
    Art. 9 § 2 STILL yields `.viol` across all 16 readings. -/
theorem evalArt9ObjectiveOnly_nationalSecurity_still_violates_all_readings
    (r : Articles8to11Reading) :
    (evalArt9ObjectiveOnly r {
      dimension := .forumExternum .practice
      cogencySeriousnessCohesion := .yes
      interferenceOrCoercion := .yes
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .nationalSecurity
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateMeasure := .yes
      concreteThirdPartyHarmShown := .yes
      concreteSafetyOrHealthRisk := .yes
    }).status = .viol := by
  cases r with
  | mk a8 a9 a10 a11 =>
    cases a8 <;> cases a9 <;> cases a10 <;> cases a11 <;> decide

/-- **Objective Hard-Boundary Proof (Art. 10)**: When lawfulness and a closed Art. 10 § 2
    aim hold without Art. 17 destruction or broadcasting-licensing exemption,
    `evalArt10ObjectiveOnly` refuses `.sat` (returns `.undet`) across all 16 readings even
    if a caller passes `pressingSocialNeed := .yes` and `proportionateMeasure := .yes`. -/
theorem evalArt10ObjectiveOnly_refuses_sat_when_only_law_and_aim_hold
    (r : Articles8to11Reading) :
    (evalArt10ObjectiveOnly r {
      speechCategory := .artisticOrAcademic
      art17DestructionOfRightsAimed := .no
      broadcastingLicensingMeasure := false
      interference := .yes
      priorRestraintOrChillingCriminalSanction := false
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .protectionOfHealthOrMorals
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateMeasure := .yes
      ulteriorPurposeArt18 := .no
    }).status = .undet := by
  cases r with
  | mk a8 a9 a10 a11 =>
    cases a8 <;> cases a9 <;> cases a10 <;> cases a11 <;> decide

/-- **Universal Non-Circularity Theorem (Art. 10 *Delfi* Intermediary Lock)**:
    `evalArt10ObjectiveOnly` is invariant to caller-supplied *Delfi* sanction-proportionality
    and preventive-measures sufficiency flags. -/
theorem evalArt10ObjectiveOnly_ignores_delfi_sanction_and_measures
    (r : Articles8to11Reading) (inp : Art10Input) (c : DelfiIntermediaryCriteria)
    (m1 m2 s1 s2 : TriBool) :
    let c1 : DelfiIntermediaryCriteria :=
      { c with intermediaryPreventiveMeasuresInsufficient := m1, sanctionModerateNotChilling := s1 }
    let c2 : DelfiIntermediaryCriteria :=
      { c with intermediaryPreventiveMeasuresInsufficient := m2, sanctionModerateNotChilling := s2 }
    evalArt10ObjectiveOnly r { inp with speechCategory := .intermediaryPlatformLiability c1 } =
    evalArt10ObjectiveOnly r { inp with speechCategory := .intermediaryPlatformLiability c2 } := by
  rfl

/-- **Universal Anti-Smuggling Theorem (Art. 17 Guillotine Lock)**:
    Even when a caller asserts `art17DestructionOfRightsAimed = .yes` on an Art. 10
    interference, `evalArt10ObjectiveOnly` refuses to bypass Art. 10 § 2 into `.sat`
    and instead returns `.undet` (`Art.17:perincek_abuse_threshold`) across all 16 readings. -/
theorem evalArt10ObjectiveOnly_blocks_art17_smuggling
    (r : Articles8to11Reading) (inp : Art10Input)
    (hInt : inp.interference = .yes) :
    (evalArt10ObjectiveOnly r { inp with art17DestructionOfRightsAimed := .yes }).status = .undet := by
  simp [evalArt10ObjectiveOnly, stripEvaluativeArt10, evalArt10, hInt,
        Verdict.mkOpenTexture, Verdict.mkUndet]

/-- **Universal *Magyar Helsinki* Evaluative Scope Lock**: `evalArt10ObjectiveOnly` is
    mathematically invariant to caller-supplied `purposeOfRequestContributesToPublicDebate`
    and `natureOfInfoMeetsPublicInterestTest` values, preventing callers from forcing
    out-of-scope `.sat` to bypass Art. 10 § 2 legality/aim gates. -/
theorem evalArt10ObjectiveOnly_ignores_magyar_helsinki_evaluative
    (r : Articles8to11Reading) (inp : Art10Input) (c : MagyarHelsinkiCriteria)
    (p1 p2 n1 n2 : TriBool) :
    let c1 : MagyarHelsinkiCriteria :=
      { c with purposeOfRequestContributesToPublicDebate := p1, natureOfInfoMeetsPublicInterestTest := n1 }
    let c2 : MagyarHelsinkiCriteria :=
      { c with purposeOfRequestContributesToPublicDebate := p2, natureOfInfoMeetsPublicInterestTest := n2 }
    evalArt10ObjectiveOnly r { inp with speechCategory := .publicInterestAccessToInformation c1 } =
    evalArt10ObjectiveOnly r { inp with speechCategory := .publicInterestAccessToInformation c2 } := by
  rfl

end Echr.Reasoning.Articles8to11Defeasible

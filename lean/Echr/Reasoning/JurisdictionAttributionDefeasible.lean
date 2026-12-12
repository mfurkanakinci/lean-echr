/-
  Echr/Reasoning/JurisdictionAttributionDefeasible.lean
  Module M1 (Rev 3) of `lean-echr`: Article 1 Jurisdiction, State Attribution,
  the Four Competence Dimensions (`rationePersonae`, `rationeLoci`,
  `rationeTemporis`, `rationeMateriae`), Article 32 Referral Gates &
  *Kompetenz-Kompetenz*, Article 56 Overseas Territories (with instrument-specific
  Protocol effective-date rules), Article 57 Reservation Validity, Article 58
  Denunciation & CoE Cessation, and a 16-Reading Parametric Interpretive Space
  (Lean 4).

  Treaty grounding (verified against `echr/data/corpus/convention_eng.txt`):
    - Art. 1: "The High Contracting Parties shall secure to everyone within their
      jurisdiction the rights and freedoms defined in Section I of this Convention."
    - Art. 32 §§ 1–2: Jurisdiction of the Court over interpretation/application
      referred under Arts. 33, 34, 46, 47; *Kompetenz-Kompetenz* (§ 2).
    - Art. 34 & Section I substantive rights: Ancillary Art. 14 and Art. 18 require
      an underlying ratified standalone substantive right; Arts. 15–17 are never
      standalone Art. 34 rights.
    - Art. 47 §§ 1–3 & Art. 48: Committee of Ministers advisory opinions exclude
      Section I / Protocol rights and contentious questions (§ 2); majority vote (§ 3).
    - Protocol No. 16 Arts. 1, 8, 9, 10: Highest-court advisory opinions require
      Protocol 16 in force, designated highest court, a pending domestic case,
      a question of principle relating to rights/freedoms defined in the Convention
      or Protocols thereto (Art. 1 § 1), and have no territorial-extension clause (Art. 8).
    - Art. 56 §§ 1–4 & Protocol territorial clauses:
        * Convention Art. 56 § 2, P1 Art. 4, P4 Art. 5 §§ 1–3: 30th day after receipt.
        * P6 Art. 5 § 2: first day of the month following receipt.
        * P7 Art. 6 § 2: first day of the month following expiration of 2 months.
        * P12 Art. 2 § 2 & P13 Art. 4 § 2: first day of the month following
          expiration of 3 months.
        * P16: no territorial-extension clause (applies to State Party as a whole).
        * Distinct Art. 56 § 4 individual-petition declaration.
    - Art. 57 §§ 1–2 + P6 Art. 4 + P13 Art. 3 + P16 Art. 9: Cumulative reservation
      validity conditions, protocol prohibitions, and *Belilos*/*Loizidou* severability.
    - Art. 58 §§ 1–4: Voluntary denunciation (5-year waiting period + 6 months' notice),
      pre-denunciation survival (§ 2), CoE membership cessation (§ 3, ECtHR Resolution
      of 22 March 2022), and Art. 56 territories (§ 4).

  Design principles:
    - Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
      axioms, zero `unsafe`, zero compiler warnings.
    - Single source of truth for `eventDate`, `referral`, and `invokedArticleCode`
      in `CompetenceInput` (contradictory Art. 33/34 or duplicate event dates are
      impossible by construction).
    - Explicit separation of factual gaps (`missingFact`) from normative/evaluative
      open texture (`openTexture`) with deduplicated uncertainty/violation lists.
    - Auditable `satisfiedJurisdictionHeads : List JurisdictionHead` in
      `JurisdictionReport` distinguishing all Art. 1 jurisdictional bases.
    - 16-reading (`2^4`) orthogonal doctrinal coordinate space with proven
      monotonicity, universal structural theorems, Dung argumentation bridge, and
      landmark Grand Chamber verifications (`Assanidze`, `Ilascu`, `Loizidou`,
      `Cyprus v. Turkey`, `Al-Skeini`, `Jaloud`, `M.N. v. Belgium`, `Guzelyurtlu`,
      `Hanan`, `Georgia v. Russia (II)`, `Ukraine and the Netherlands v. Russia`,
      `Behrami`, `Al-Jedda`, `Bosphorus`, `Michaud`/`Avotins`, `Belilos`, `Blecic`,
      `Silih`, `Janowiec`, `Quark Fishing` / Art. 56, Art. 58).
-/

import Echr.Core.Date
import Echr.Core.Verdict
import Echr.Core.Defeasible
import Echr.Core.Corpus

namespace Echr.Reasoning.JurisdictionAttributionDefeasible

open Echr.Core.Date
open Echr.Core.Verdict
open Echr.Core.Defeasible
open Echr.Core.Corpus

/-! ### 0. Internal List & Verdict Deduplication (Preserving `WellFormedFields`) -/

private def dedupListAux [BEq α] (seen : List α) : List α → List α
  | [] => []
  | x :: xs =>
    if seen.contains x then dedupListAux seen xs
    else x :: dedupListAux (x :: seen) xs

private def dedupList [BEq α] (l : List α) : List α :=
  dedupListAux [] l

private theorem dedupList_ne_nil [BEq α] {l : List α} (h : l ≠ []) :
    dedupList l ≠ [] := by
  cases l with
  | nil => exact absurd rfl h
  | cons x xs => simp [dedupList, dedupListAux]

/-- Deduplicate all three reason lists of a `Verdict` while preserving its
    `status` and proof-carrying `WellFormedFields` invariant. -/
def dedupVerdict (v : Verdict) : Verdict :=
  let vs := dedupList v.violations
  let us := dedupList v.uncertain
  let cs := dedupList v.collisions
  have hwf : WellFormedFields v.status vs us cs := by
    rcases v with ⟨s, vs0, us0, cs0, hw⟩
    cases s <;> simp only [WellFormedFields, vs, us, cs] at hw ⊢
    · rcases hw with ⟨hv, hu, hc⟩
      exact ⟨by simp [hv, dedupList, dedupListAux],
             by simp [hu, dedupList, dedupListAux],
             by simp [hc, dedupList, dedupListAux]⟩
    · rcases hw with ⟨hv, hc⟩
      exact ⟨dedupList_ne_nil hv, by simp [hc, dedupList, dedupListAux]⟩
    · rcases hw with ⟨hv, hu, hc⟩
      exact ⟨by simp [hv, dedupList, dedupListAux],
             dedupList_ne_nil hu,
             by simp [hc, dedupList, dedupListAux]⟩
    · exact dedupList_ne_nil hw
  ⟨v.status, vs, us, cs, hwf⟩

theorem dedupVerdict_status (v : Verdict) : (dedupVerdict v).status = v.status := rfl

/-! ### 1. 16-Reading Interpretive Coordinate Space (`2^4 = 16`) -/

/-- Axis 1: Extraterritorial Art. 1 jurisdiction model
    (narrow hypothetical *Bankovic*-inspired benchmark pole vs canonical *Al-Skeini* [GC]). -/
inductive ExtraterritorialModel where
  /-- Narrow hypothetical benchmark reading inspired by strict *espace juridique*
      arguments (*Bankovic* [GC] benchmark pole — narrower than historical *Bankovic*
      case-by-case dicta): recognizes only diplomatic/consular authority and control
      and effective area control inside the Council of Europe *espace juridique*. -/
  | bankovicStrict
  /-- Canonical functional/personal-and-spatial reading (*Al-Skeini* [GC], *Jaloud* [GC],
      *Guzelyurtlu* [GC], *Hanan* [GC]): State Agent Authority & Control, Effective
      Control over an Area regardless of *espace juridique*, and Art. 2/3 procedural link. -/
  | alSkeiniFunctional
  deriving DecidableEq, Repr

/-- Axis 2: Active phase of international armed conflict hostilities
    (*Georgia v. Russia (II)* [GC] 2021 & *Ukraine and the Netherlands v. Russia* [GC] 2025
    vs non-categorical control evaluation). -/
inductive ActiveHostilitiesAxis where
  /-- Canonical *Georgia v. Russia (II)* [GC] / *Ukraine and the Netherlands v. Russia* [GC]
      holding: non-custodial kinetic combat operations during the active phase of
      hostilities in a context of chaos without pre-existing/continuing effective control
      fall outside Art. 1 jurisdiction (custody, pre-existing control, and post-conflict
      investigative duties survive). -/
  | activeHostilitiesExcluded
  /-- Non-categorical reading: active hostilities do not automatically bar Art. 1
      jurisdiction; control/authority thresholds are evaluated normally. -/
  | activeHostilitiesControlled
  deriving DecidableEq, Repr

/-- Axis 3: *Bosphorus* [GC] equivalent-protection presumption for strict EU/IO
    obligations without state discretion. -/
inductive BosphorusAxis where
  /-- Strict presumption shielding state execution of mandatory equivalent-protection
      IO obligations (with full supervisory deployment) without case-by-case rebuttal. -/
  | bosphorusStrictPresumption
  /-- Canonical *Bosphorus* [GC] § 156 / *Michaud* / *Avotins* [GC] reading: presumption
      is rebutted where protection of Convention rights in the case was manifestly deficient. -/
  | bosphorusRebuttedOnManifestDeficiency
  deriving DecidableEq, Repr

/-- Axis 4: *Silih* / *Janowiec* [GC] detachable procedural obligation for
    pre-ratification deaths/ill-treatment. -/
inductive SilihTemporalAxis where
  /-- Strict reading: requires genuine connection within the 10-year window;
      no Convention-values exception. -/
  | silihStrictTenYearGenuineConnection
  /-- Canonical *Silih* [GC] § 163 / *Janowiec* [GC] §§ 149–151 reading: adds
      the extraordinary "Convention values" clause for post-4.XI.1950 events
      negating the very foundations of the Convention (still requiring a
      reviewable post-critical procedural act/omission). -/
  | silihConventionValuesClause
  deriving DecidableEq, Repr

/-- 4-axis interpretive coordinate tuple (`2^4 = 16` distinct doctrinal readings). -/
structure JurisdictionReading where
  extraterritorial  : ExtraterritorialModel
  activeHostilities : ActiveHostilitiesAxis
  bosphorus         : BosphorusAxis
  silih             : SilihTemporalAxis
  deriving DecidableEq, Repr

/-- Canonical Strasbourg Grand Chamber reading
    (*Al-Skeini* + *Georgia v. Russia (II)*/*Ukraine & Netherlands v. Russia* +
    *Bosphorus*/*Avotins* + *Silih*/*Janowiec*). -/
def r_strasbourg : JurisdictionReading :=
  ⟨.alSkeiniFunctional, .activeHostilitiesExcluded,
   .bosphorusRebuttedOnManifestDeficiency, .silihConventionValuesClause⟩

/-- Narrowest/most restrictive benchmark reading across all four doctrinal axes. -/
def r_strictest : JurisdictionReading :=
  ⟨.bankovicStrict, .activeHostilitiesExcluded,
   .bosphorusStrictPresumption, .silihStrictTenYearGenuineConnection⟩

/-- Broadest/most permissive reading across all four doctrinal axes. -/
def r_broadest : JurisdictionReading :=
  ⟨.alSkeiniFunctional, .activeHostilitiesControlled,
   .bosphorusRebuttedOnManifestDeficiency, .silihConventionValuesClause⟩

/-- Deterministic enumeration of all 16 readings in the coordinate space. -/
def allJurisdictionReadings : List JurisdictionReading :=
  [ExtraterritorialModel.bankovicStrict, .alSkeiniFunctional].flatMap fun e =>
    [ActiveHostilitiesAxis.activeHostilitiesExcluded, .activeHostilitiesControlled].flatMap fun a =>
      [BosphorusAxis.bosphorusStrictPresumption, .bosphorusRebuttedOnManifestDeficiency].flatMap fun b =>
        [SilihTemporalAxis.silihStrictTenYearGenuineConnection, .silihConventionValuesClause].map fun s =>
          ⟨e, a, b, s⟩

/-- Coordinatewise restrictiveness order (`r1.le r2 = true` means `r2` is at least
    as permissive of jurisdiction/scrutiny as `r1` on every doctrinal axis). -/
def ExtraterritorialModel.le : ExtraterritorialModel → ExtraterritorialModel → Bool
  | .bankovicStrict, _ => true
  | .alSkeiniFunctional, .alSkeiniFunctional => true
  | .alSkeiniFunctional, .bankovicStrict => false

def ActiveHostilitiesAxis.le : ActiveHostilitiesAxis → ActiveHostilitiesAxis → Bool
  | .activeHostilitiesExcluded, _ => true
  | .activeHostilitiesControlled, .activeHostilitiesControlled => true
  | .activeHostilitiesControlled, .activeHostilitiesExcluded => false

def BosphorusAxis.le : BosphorusAxis → BosphorusAxis → Bool
  | .bosphorusStrictPresumption, _ => true
  | .bosphorusRebuttedOnManifestDeficiency, .bosphorusRebuttedOnManifestDeficiency => true
  | .bosphorusRebuttedOnManifestDeficiency, .bosphorusStrictPresumption => false

def SilihTemporalAxis.le : SilihTemporalAxis → SilihTemporalAxis → Bool
  | .silihStrictTenYearGenuineConnection, _ => true
  | .silihConventionValuesClause, .silihConventionValuesClause => true
  | .silihConventionValuesClause, .silihStrictTenYearGenuineConnection => false

def JurisdictionReading.le (r1 r2 : JurisdictionReading) : Bool :=
  r1.extraterritorial.le r2.extraterritorial &&
  r1.activeHostilities.le r2.activeHostilities &&
  r1.bosphorus.le r2.bosphorus &&
  r1.silih.le r2.silih

/-- Ordinal rank on `StatusTag` values (`viol < undet < sat < conf`). -/
def statusRank : StatusTag → Nat
  | .viol  => 0
  | .undet => 1
  | .sat   => 2
  | .conf  => 3

/-! ### 2. Treaty Date Helpers (Art. 56 § 2, Art. 58 § 1 & § 3, Convention Adoption) -/

/-- Adoption date of the ECHR in Rome (4 November 1950) — chronological floor
    for the *Janowiec* [GC] § 151 Convention-values clause. -/
def conventionAdoptionDate : SimpleDate := ⟨1950, 11, 4⟩

/-- Art. 56 § 2: effective date of an overseas-territory extension declaration
    for the Convention (and Protocols Nos. 1 & 4) — 30th day after receipt by
    the Secretary General of the Council of Europe. -/
def art56EffectiveDate (receiptDate : SimpleDate) : SimpleDate :=
  receiptDate.addDays 30

/-- First day of the calendar month immediately following `d`
    (e.g., `2020-01-20` -> `2020-02-01`, `2020-12-31` -> `2021-01-01`). -/
def firstDayNextMonth (d : SimpleDate) : SimpleDate :=
  if d.month < 12 then ⟨d.year, d.month + 1, 1⟩
  else ⟨d.year + 1, 1, 1⟩

/-- First day of the calendar month following the expiration of `months` months
    after `d` (e.g., `firstDayAfterMonths ⟨2020, 1, 20⟩ 3 = ⟨2020, 5, 1⟩`). -/
def firstDayAfterMonths (d : SimpleDate) (months : Nat) : SimpleDate :=
  firstDayNextMonth (d.addMonths months)

/-- Whether `inst` contains a territorial-extension clause for overseas territories.
    Protocol No. 16 has no territorial-extension clause (applies to the High
    Contracting Party as a whole under Protocol No. 16 Art. 8). -/
def instrumentHasTerritorialExtensionClause : Instrument → Bool
  | .protocol16 => false
  | _ => true

/-- Instrument-specific effective date for an overseas territorial-extension
    declaration received by the Secretary General of the Council of Europe on
    `receiptDate` (R2-1, verified verbatim against `convention_eng.txt`):
      - Convention Art. 56 § 2, Protocol No. 1 Art. 4, Protocol No. 4 Art. 5 §§ 1–3:
        30 days after receipt (`receiptDate.addDays 30`).
      - Protocol No. 6 Art. 5 § 2: first day of the month following receipt
        (`firstDayNextMonth receiptDate`).
      - Protocol No. 7 Art. 6 § 2: first day of the month following expiration
        of two months after receipt (`firstDayAfterMonths receiptDate 2`).
      - Protocol No. 12 Art. 2 § 2 & Protocol No. 13 Art. 4 § 2: first day of
        the month following expiration of three months after receipt
        (`firstDayAfterMonths receiptDate 3`).
      - Protocol No. 16: no territorial-extension clause (Art. 8 § 2 State-wide
        entry into force is first day of the month following three months). -/
def territorialExtensionEffectiveDate (inst : Instrument) (receiptDate : SimpleDate) : SimpleDate :=
  match inst with
  | .convention | .protocol1 | .protocol4 => receiptDate.addDays 30
  | .protocol6  => firstDayNextMonth receiptDate
  | .protocol7  => firstDayAfterMonths receiptDate 2
  | .protocol12 | .protocol13 => firstDayAfterMonths receiptDate 3
  | .protocol16 => firstDayAfterMonths receiptDate 3

/-- Art. 58 § 1: minimum waiting period of 5 years (60 months) from becoming a
    party before a High Contracting Party may validly notify voluntary denunciation.
    Also enforces Gregorian date validity on both dates. -/
def art58WaitingPeriodMet (ratificationDate noticeDate : SimpleDate) : Bool :=
  ratificationDate.isValid && noticeDate.isValid &&
  (ratificationDate.addMonths 60).le noticeDate

/-- Backward-compatible alias for `art58WaitingPeriodMet`. -/
def art58DenunciationEligible (ratificationDate noticeDate : SimpleDate) : Bool :=
  art58WaitingPeriodMet ratificationDate noticeDate

/-- Art. 58 § 1 & § 3: effective date of denunciation or cessation of Contracting
    Party status after 6 months' notice / 6 months from cessation of CoE membership
    (ECtHR Resolution of 22 March 2022). -/
def art58EffectiveDate (noticeOrCessationDate : SimpleDate) : SimpleDate :=
  noticeOrCessationDate.addMonths 6

/-- *Janowiec* [GC] § 146 ten-year ceiling for the *Silih* genuine connection
    between a pre-ratification triggering event and the critical date. -/
def withinSilihTenYearWindow (eventDate criticalDate : SimpleDate) : Bool :=
  eventDate.le criticalDate && criticalDate.le (eventDate.addMonths 120)

/-! ### 3. Article 32 Referral Channels & *Kompetenz-Kompetenz* (B3) -/

/-- Referral channel under Art. 32 § 1 (and Protocol No. 16). -/
inductive ReferralChannel where
  | interStateArt33
  | individualArt34
  | executionInterpretationArt46
  | advisoryOpinionArt47
  | advisoryOpinionProtocol16
  | unrecognizedChannel
  deriving DecidableEq, Repr

/-- Authority deciding a dispute as to the Court's jurisdiction
    (Art. 32 § 2 *Kompetenz-Kompetenz*; Art. 48 for Art. 47 advisory opinions). -/
inductive JurisdictionDecider where
  | courtUnderArt32_2
  | courtUnderArt48Advisory
  deriving DecidableEq, Repr

/-- Input for Art. 32 § 1 referral-channel competence, Art. 32 § 2 *Kompetenz-Kompetenz*,
    Art. 47 §§ 2–3 advisory-opinion gates, and Protocol No. 16 Art. 1 & Art. 10 gates. -/
structure Art32ReferralInput where
  channel                       : ReferralChannel := .individualArt34
  /-- Art. 32 § 2: respondent or party disputes jurisdiction; the Court itself decides
      and a unilateral objection never divests the Court of competence to decide. -/
  jurisdictionDisputedByParty   : Bool := false
  /-- Art. 34 last sentence: complaint concerns State hindrance of the effective
      exercise of the right of individual application. -/
  isArt34HindranceComplaint     : Bool := false
  /-- Art. 47 § 3: Committee of Ministers request adopted by majority vote. -/
  art47CommitteeMajorityVote    : TriBool := .yes
  /-- Art. 47 § 2 second limb: question the Court or Committee of Ministers might
      have to consider in contentious Convention proceedings. -/
  art47CouldAriseInContentious  : TriBool := .no
  /-- Protocol No. 16 Art. 1 § 1 & Art. 10: requesting body is a designated
      highest court or tribunal. -/
  p16DesignatedHighestCourt             : TriBool := .yes
  /-- Protocol No. 16 Art. 1 § 2: request arises in the context of a pending
      domestic case. -/
  p16PendingDomesticCase                : TriBool := .yes
  /-- Protocol No. 16 Art. 1 § 1: request raises a question of principle relating
      to the interpretation or application of Convention/Protocol rights and freedoms
      (evaluative threshold, R2-2). -/
  isQuestionOfPrincipleRelatingToRights : TriBool := .yes
  deriving DecidableEq, Repr

/-- Art. 32 § 2 / Art. 48 *Kompetenz-Kompetenz*: in any dispute as to jurisdiction,
    the Court decides. -/
def decidingAuthorityArt32_2 (ref : Art32ReferralInput) : JurisdictionDecider :=
  match ref.channel with
  | .advisoryOpinionArt47 => .courtUnderArt48Advisory
  | _ => .courtUnderArt32_2

/-- True for Section I rights/freedoms and substantive Protocol provisions
    (excluded from Art. 47 advisory opinions under Art. 47 § 2). -/
def isSectionIOrProtocolSubstantiveRight (art : TreatyArticle) : Bool :=
  match art.category with
  | .courtInstitution | .finalAndTerritorial => false
  | _ => true

/-- True for standalone substantive rights and freedoms in Section I (Arts. 2–13)
    and substantive Protocols (including general non-discrimination P12-Art.1).
    Excludes ancillary Art. 14 and Art. 18, non-standalone guards Arts. 15–17
    (and P6-Art.3 / P13-Art.2), foundational Art. 1, institutional clauses
    (Arts. 19–51, P16-Art.1), and final/territorial clauses (Arts. 52–59) (R2-2). -/
def isStandaloneSubstantiveRight (art : TreatyArticle) : Bool :=
  match art.category with
  | .absoluteRight
  | .limitedClosedExceptions
  | .proceduralFairness
  | .qualifiedRight
  | .familyEquality => true
  | .antiDiscrimination => art.code != "Art.14"
  | .foundationalObligation
  | .derogationOrAbuseGuard
  | .courtInstitution
  | .finalAndTerritorial => false

/-- True for rights and freedoms defined in the Convention or the Protocols thereto
    for Protocol No. 16 Art. 1 § 1 advisory opinions (includes standalone substantive
    rights as well as ancillary Section I rights Art. 14 and Art. 18; excludes
    final/territorial clauses such as Art. 57, institutional clauses such as
    Art. 32 / P16-Art.1, foundational Art. 1, and non-right guards Arts. 15–17) (R2-2). -/
def isSubstantiveConventionOrProtocolRightForP16 (art : TreatyArticle) : Bool :=
  isStandaloneSubstantiveRight art || art.code == "Art.14" || art.code == "Art.18"

/-- True if `art` may be invoked as a standalone substantive right in an Art. 34
    individual application (excludes final/territorial clauses like Art. 57,
    foundational Art. 1 alone, ancillary Art. 14 / Art. 18 without an underlying
    right, non-standalone Arts. 15–17 / P6-Art.3 / P13-Art.2, and institutional
    clauses except Art. 34 hindrance) (R2-2). -/
def canBeInvokedAsStandaloneArt34Right (art : TreatyArticle) (isArt34Hindrance : Bool) : Bool :=
  isStandaloneSubstantiveRight art || (art.code == "Art.34" && isArt34Hindrance)

/-- True if `art` is a Convention or Protocol substantive right subject to
    express or implied permitted restrictions, and therefore capable of being
    invoked in conjunction with Art. 18 (*Guide on Article 18*, §§ 15–20).
    Absolute/non-restrictable rights (Art. 3, Art. 4 § 1, Art. 7, P4-Art. 1,
    P4-Art. 3, P4-Art. 4, P6-Art. 1, P7-Art. 4, P13-Art. 1), Art. 2, Art. 13,
    and P12-Art. 1 cannot serve as the underlying right for Art. 18 (R3-1). -/
def isRestrictableRightForArt18 (art : TreatyArticle) : Bool :=
  match art.category with
  | .qualifiedRight => true
  | .absoluteRight => false
  | _ =>
    art.code == "Art.5" || art.code == "Art.6" || art.code == "Art.12" ||
    art.code == "P7-Art.1" || art.code == "P7-Art.2"

/-- True if `art` may be invoked in an Art. 34 individual application, either as
    a standalone substantive right (or Art. 34 hindrance) OR:
    - for ancillary `"Art.14"`, in conjunction with a valid ratified standalone
      substantive right in `ancillaryUnderlying`;
    - for ancillary `"Art.18"`, in conjunction with a valid ratified
      *restrictable* substantive right (`isRestrictableRightForArt18`) in
      `ancillaryUnderlying` (*Guide on Article 18*, §§ 16–17) (R3-1).
    `"Art.15"`, `"Art.16"`, and `"Art.17"` are NEVER standalone Art. 34 rights (R2-2). -/
def canBeInvokedAsArt34Right (art : TreatyArticle) (isArt34Hindrance : Bool)
    (ratifiedInstruments : List Instrument)
    (ancillaryUnderlying : Option String) : Bool :=
  if canBeInvokedAsStandaloneArt34Right art isArt34Hindrance then
    true
  else if art.code == "Art.14" then
    match ancillaryUnderlying with
    | none => false
    | some uCode =>
      match lookupArticle uCode with
      | none => false
      | some uArt =>
        isStandaloneSubstantiveRight uArt && ratifiedInstruments.contains uArt.instrument
  else if art.code == "Art.18" then
    match ancillaryUnderlying with
    | none => false
    | some uCode =>
      match lookupArticle uCode with
      | none => false
      | some uArt =>
        isRestrictableRightForArt18 uArt && ratifiedInstruments.contains uArt.instrument
  else
    false

/-! ### 4. Article 56 Overseas Territories & Article 1 Jurisdiction (`rationeLoci`) -/

/-- Input for Art. 56 territorial application to overseas/dependent territories.
    Single source of truth (B1): carries NEITHER `eventDate` NOR
    `isIndividualApplicationArt34`; both are derived from top-level `CompetenceInput`.
    Extension is tied strictly to `extendedInstruments` (*Quark Fishing*). -/
structure Art56Input where
  /-- Art. 56 § 1: has the State notified extension of the Convention/Protocol(s)
      to this overseas/dependent territory? -/
  declarationMade               : TriBool := .no
  /-- Specific treaty instruments extended to this territory under Art. 56 § 1
      and Protocol territorial clauses (e.g., `[.convention]` without `.protocol1`
      in *Quark Fishing Ltd v. UK*). -/
  extendedInstruments           : List Instrument := []
  /-- Date the Secretary General received the Art. 56 § 1 notification. -/
  declarationReceiptDate        : Option SimpleDate := none
  /-- Art. 56 § 4: separate declaration accepting Art. 34 individual applications
      for this territory (reported distinctly from Art. 56 § 1 territorial extension). -/
  art34CompetenceDeclared       : TriBool := .no
  /-- Art. 58 § 4: has the Art. 56 extension been denounced prior to the event? -/
  denouncedEffectiveBeforeEvent : TriBool := .no
  deriving DecidableEq, Repr

/-- Art. 56 §§ 1–2, Protocol territorial-extension effective dates (R2-1), and
    Art. 58 § 4 territorial extension check for a specific `invokedInstrument`
    on `eventDate` (distinct from Art. 56 § 4 individual petition). -/
def evalArt56TerritorialExtension (inp : Art56Input) (eventDate : SimpleDate)
    (invokedInstrument : Instrument) : Verdict :=
  if !eventDate.isValid then
    Verdict.mkViol "art56:invalid_event_date"
  else if !instrumentHasTerritorialExtensionClause invokedInstrument then
    Verdict.mkViol "art56:protocol16_has_no_territorial_extension_clause"
  else
    match inp.declarationMade with
    | .no => Verdict.mkViol "art56_1:no_territorial_extension_declaration"
    | .unknown => Verdict.mkMissing "art56_1:declaration_fact"
    | .yes =>
      let vInstrument :=
        if inp.extendedInstruments.contains invokedInstrument then Verdict.mkSat
        else Verdict.mkViol "art56_1:invoked_instrument_not_extended_to_territory"
      let vEffective :=
        match inp.declarationReceiptDate with
        | none => Verdict.mkMissing "art56_2:declaration_receipt_date"
        | some recDate =>
          if !recDate.isValid then
            Verdict.mkViol "art56_2:invalid_receipt_date"
          else if (territorialExtensionEffectiveDate invokedInstrument recDate).le eventDate then
            Verdict.mkSat
          else
            Verdict.mkViol "art56_2:before_instrument_territorial_effective_date"
      let vNotDenounced :=
        match inp.denouncedEffectiveBeforeEvent with
        | .no => Verdict.mkSat
        | .yes => Verdict.mkViol "art58_4:art56_territory_denounced"
        | .unknown => Verdict.mkMissing "art58_4:art56_denunciation_fact"
      dedupVerdict (Verdict.allOf [vInstrument, vEffective, vNotDenounced])

/-- Art. 56 § 4 individual-petition competence declaration check, derived directly
    from the top-level `ReferralChannel` (distinct from Art. 56 § 1 territorial extension). -/
def evalArt56IndividualPetitionDeclaration (inp : Art56Input)
    (referral : ReferralChannel) : Verdict :=
  match referral with
  | .individualArt34 =>
    Verdict.requireFact inp.art34CompetenceDeclared
      "art56_4:no_individual_petition_declaration"
      "art56_4:individual_petition_declaration_fact"
  | _ => Verdict.mkSat

/-- Combined Art. 56 evaluation (Art. 56 §§ 1–2 instrument-specific territorial
    extension + Art. 58 § 4 + Art. 56 § 4 individual-petition declaration). -/
def evalArt56Extension (inp : Art56Input) (eventDate : SimpleDate)
    (referral : ReferralChannel) (invokedInstrument : Instrument) : Verdict :=
  dedupVerdict ((evalArt56TerritorialExtension inp eventDate invokedInstrument).and
    (evalArt56IndividualPetitionDeclaration inp referral))

/-- Art. 56 territorial-extension check for `invokedArticleCode` AND, when
    ancillary `"Art.14"` or `"Art.18"` is paired with an underlying right
    (`ancillaryUnderlying`), also checks territorial extension for the underlying
    right's treaty instrument (*Quark Fishing* + *Guide Art. 14*, §§ 10–13) (R3-2). -/
def evalArt56TerritorialForArticles (inp : Art56Input) (eventDate : SimpleDate)
    (invokedArticleCode : String)
    (ancillaryUnderlying : Option String := none) : Verdict :=
  match lookupArticle invokedArticleCode with
  | none => Verdict.mkViol "art56_1:unrecognized_invoked_article"
  | some art =>
    let vPrimary := evalArt56TerritorialExtension inp eventDate art.instrument
    if art.code == "Art.14" || art.code == "Art.18" then
      match ancillaryUnderlying with
      | none => vPrimary
      | some uCode =>
        match lookupArticle uCode with
        | none =>
          dedupVerdict (vPrimary.and (Verdict.mkViol "art56_1:unrecognized_ancillary_underlying_article"))
        | some uArt =>
          dedupVerdict (vPrimary.and (evalArt56TerritorialExtension inp eventDate uArt.instrument))
    else
      vPrimary

/-- Combined Art. 56 evaluation (territorial extension for both invoked article
    and any ancillary underlying Protocol/Convention article + Art. 56 § 4) (R3-2). -/
def evalArt56ExtensionForArticles (inp : Art56Input) (eventDate : SimpleDate)
    (referral : ReferralChannel)
    (invokedArticleCode : String)
    (ancillaryUnderlying : Option String := none) : Verdict :=
  dedupVerdict ((evalArt56TerritorialForArticles inp eventDate invokedArticleCode ancillaryUnderlying).and
    (evalArt56IndividualPetitionDeclaration inp referral))

/-- Territorial classification of the locus of the impugned act under Art. 1 & Art. 56. -/
inductive LocusKind where
  /-- Recognized metropolitan territory under normal State authority (*Assanidze* [GC]). -/
  | withinMetropolitanTerritory
  /-- Part of metropolitan territory where the State has lost effective control
      to separatist/foreign forces: Art. 1 jurisdiction STILL holds, with a
      reduced scope of positive obligations (*Ilascu* [GC] §§ 312–335). -/
  | metropolitanTerritoryRestrictedControl
  /-- Overseas/dependent territory for whose international relations the State
      is responsible (governed by Art. 56 lex specialis). -/
  | overseasArt56Territory
  /-- Territory outside the State's metropolitan and Art. 56 territories. -/
  | extraterritorial
  deriving DecidableEq, Repr

/-- Separate reporting of *Ilascu* [GC] reduced positive-obligation scope without
    negating Art. 1 jurisdiction (B7). -/
inductive PositiveObligationScope where
  | fullTerritorialObligations
  | restrictedPositiveObligationScope (engagementVerdict : Verdict)
  | extraterritorialOrArt56Tailored
  deriving Repr

/-- Input structure for ECHR Art. 1 jurisdiction ("within their jurisdiction"). -/
structure Art1Input where
  location                                 : LocusKind
  /-- For `metropolitanTerritoryRestrictedControl` (*Ilascu* [GC]): evaluative
      assessment of whether the claim falls within the territorial State's reduced
      positive obligations (reported separately; does NOT negate Art. 1 jurisdiction). -/
  ilascuPositiveObligationScope            : TriBool := .no
  /-- For `overseasArt56Territory`: Art. 56 declaration parameters (no duplicate
      date or application-type fields). -/
  art56                                    : Art56Input := {}
  /-- Is the extraterritorial locus within the Council of Europe *espace juridique*? -/
  withinEspaceJuridique                    : Bool := false
  /-- Did the event occur during the active phase of hostilities in a context of
      chaos (*Georgia v. Russia (II)* [GC])? -/
  activeHostilitiesContextOfChaos          : Bool := false
  /-- Is the impugned act itself a kinetic combat operation in active hostilities
      (distinguished from non-combat administration/detention per
      *Ukraine and the Netherlands v. Russia* [GC], 9 July 2025)? -/
  actIsCombatHostilities                   : Bool := false
  /-- Did the respondent State exercise pre-existing or continuing effective
      control over the area (*Ukraine and the Netherlands v. Russia* [GC], 9 July 2025)? -/
  preExistingOrContinuingEffectiveControl  : TriBool := .no
  /-- SAA (i-a): presence of diplomatic or consular agents abroad. -/
  diplomaticOrConsularPresence             : TriBool := .no
  /-- SAA (i-b): actual exercise of authority and control by diplomatic/consular
      agents over the person or property (*Guide Art. 1* §§ 85–90,
      *M.N. and Others v. Belgium* [GC] §§ 118–126) — mere presence is insufficient. -/
  diplomaticOrConsularAuthorityAndControl  : TriBool := .no
  /-- SAA (ii): exercise of public powers abroad with consent/invitation/acquiescence
      of the territorial government (*Al-Skeini* [GC] §§ 135, 149). -/
  exerciseOfPublicPowers                   : TriBool := .no
  /-- SAA (iii-a): physical detention / custody over the individual (*Ocalan*,
      *Al-Saadoon*, *Hassan*, *Georgia v. Russia (II)* §§ 238–239). -/
  physicalCustodyDetention                 : TriBool := .no
  /-- SAA (iii-b): other physical power and control by State agents abroad
      (e.g., checkpoint authority in *Jaloud* [GC] or targeted use of force). -/
  otherPhysicalPowerAndControl             : TriBool := .no
  /-- ECA: effective control over an area abroad directly or through a subordinate
      local administration (*Loizidou*, *Cyprus v. Turkey*, *Ilascu*).
      Evaluative threshold: `.unknown` yields `openTexture .effectiveControlFactualThreshold`. -/
  effectiveControlOverArea                 : TriBool := .no
  /-- *Guzelyurtlu* [GC] / *Hanan* [GC]: is this an Art. 2/3 procedural investigation claim? -/
  art2Or3ProceduralClaim                   : Bool := false
  /-- *Hanan v. Germany* [GC] §§ 135–142: did the death arise in an extraterritorial
      UN-mandated armed-conflict operation outside the Council of Europe *espace juridique*?
      If `true`, opening a domestic investigation ALONE is NOT sufficient; special features
      must also be established. -/
  isHananUnMandatedArmedConflictOutsideEspace : Bool := false
  /-- *Guzelyurtlu* [GC] § 188: did the respondent State institute a domestic
      criminal investigation or proceedings? -/
  domesticInvestigationOpened              : TriBool := .no
  /-- *Guzelyurtlu* [GC] § 190 / *Hanan* [GC] §§ 137–142: are "special features"
      establishing a procedural jurisdictional link present? -/
  guzelyurtluSpecialFeatures               : TriBool := .no
  deriving DecidableEq, Repr

/-- Predicate: is the invoked article code Art. 2 or Art. 3 (B4 scoping)? -/
def isArt2Or3ArticleCode (articleCode : String) : Bool :=
  articleCode == "Art.2" || articleCode == "Art.3"

/-- Predicate: contradictory input claiming confirmed effective area control
    (`effectiveControlOverArea = .yes`) during combat hostilities in a context of
    chaos (`activeHostilitiesContextOfChaos = true ∧ actIsCombatHostilities = true`)
    while explicitly denying pre-existing/continuing control (B8). -/
def isContradictoryChaosAndControl (inp : Art1Input) : Bool :=
  inp.location == .extraterritorial &&
  inp.activeHostilitiesContextOfChaos &&
  inp.actIsCombatHostilities &&
  inp.effectiveControlOverArea == .yes &&
  inp.preExistingOrContinuingEffectiveControl == .no

/-- Normative/factual collision record for contradictory chaos + effective control input. -/
def contradictoryChaosControlCollision : NormativeCollision :=
  ⟨"art1:effective_control_over_area",
   "art1:active_hostilities_context_of_chaos",
   .obligatory,
   .prohibited,
   ⟨"respondent_state", "extraterritorial_combat_operation", "art1_jurisdiction"⟩,
   "Confirmed effectiveControlOverArea=.yes contradicts activeHostilitiesContextOfChaos=true " ++
   "during combat without preExistingOrContinuingEffectiveControl (Ukraine & Netherlands v. Russia [GC] 2025)"⟩

/-- Separate evaluation of *Ilascu* [GC] reduced positive-obligation scope (B7). -/
def evalPositiveObligationScope (inp : Art1Input) : PositiveObligationScope :=
  match inp.location with
  | .withinMetropolitanTerritory => .fullTerritorialObligations
  | .metropolitanTerritoryRestrictedControl =>
    .restrictedPositiveObligationScope
      (Verdict.requireEvaluative inp.ilascuPositiveObligationScope
        "art1:outside_ilascu_positive_obligation_scope"
        (.custom "ilascu_positive_obligation_scope"))
  | .overseasArt56Territory | .extraterritorial => .extraterritorialOrArt56Tailored

/-- Predicate: does `inp` trigger *Ilascu* [GC] reduced positive-obligation scope? -/
def isRestrictedPositiveObligationScope (inp : Art1Input) : Bool :=
  inp.location == .metropolitanTerritoryRestrictedControl

/-- Evaluate the *Guzelyurtlu* [GC] / *Hanan* [GC] procedural jurisdictional link,
    strictly scoped to Art. 2 or Art. 3 procedural complaints (B4). -/
def evalGuzelyurtluProceduralLink (inp : Art1Input)
    (invokedArticleCode : String := "Art.2") : Verdict :=
  if !inp.art2Or3ProceduralClaim then
    Verdict.mkViol "art1:no_art2_or_3_procedural_claim"
  else if !isArt2Or3ArticleCode invokedArticleCode then
    Verdict.mkViol "art1:procedural_link_restricted_to_art2_or_art3"
  else
    let vDom := Verdict.requireFact inp.domesticInvestigationOpened
      "art1:no_domestic_investigation_opened"
      "art1:domestic_investigation_fact"
    let vSpecial := Verdict.requireEvaluative inp.guzelyurtluSpecialFeatures
      (if inp.isHananUnMandatedArmedConflictOutsideEspace then
        "art1:hanan_domestic_investigation_alone_insufficient_without_special_features"
      else
        "art1:no_guzelyurtlu_special_features")
      (.custom "guzelyurtlu_hanan_special_features")
    if inp.isHananUnMandatedArmedConflictOutsideEspace then
      -- *Hanan v. Germany* [GC] §§ 135–142: opening a domestic investigation ALONE
      -- is NOT enough in extraterritorial UN-mandated armed-conflict operations
      -- outside *espace juridique*; special features MUST be established.
      vSpecial
    else
      -- Ordinary *Guzelyurtlu* [GC] §§ 188–190: either a domestic investigation
      -- (§ 188) OR special features (§ 190) suffices.
      dedupVerdict (vDom.or vSpecial)

/-- Evaluate diplomatic/consular authority and control (*Guide Art. 1* §§ 85–90,
    *M.N. and Others v. Belgium* [GC]): mere diplomatic presence is NOT enough (B7). -/
def evalDiplomaticAuthorityAndControl (inp : Art1Input) : Verdict :=
  match inp.diplomaticOrConsularPresence, inp.diplomaticOrConsularAuthorityAndControl with
  | .yes, .yes => Verdict.mkSat
  | .no, _ => Verdict.mkViol "art1:no_diplomatic_or_consular_presence"
  | _, .no => Verdict.mkViol "art1:diplomatic_presence_without_authority_and_control"
  | .unknown, .yes => Verdict.mkMissing "art1:diplomatic_presence_fact"
  | .yes, .unknown => Verdict.mkOpenTexture (.custom "diplomatic_authority_and_control")
  | .unknown, .unknown => Verdict.mkMissing "art1:diplomatic_authority_and_control_fact"

/-- Evaluate ECHR Art. 1 jurisdiction ("within their jurisdiction") under a
    chosen reading `r : JurisdictionReading`, deriving `eventDate`, `referral`,
    and `invokedArticleCode` from the single source of truth when invoked via
    `evalFullCompetence` (with sensible defaults for standalone Art. 1 calls). -/
def evalArt1Jurisdiction (r : JurisdictionReading) (inp : Art1Input)
    (eventDate : SimpleDate := ⟨2020, 1, 1⟩)
    (referral : ReferralChannel := .individualArt34)
    (invokedArticleCode : String := "Art.2")
    (ancillaryUnderlying : Option String := none) : Verdict :=
  match inp.location with
  | .withinMetropolitanTerritory => Verdict.mkSat
  | .metropolitanTerritoryRestrictedControl =>
    -- *Ilascu* [GC] §§ 312–333: Art. 1 jurisdiction STILL holds; reduced
    -- positive-obligation scope is reported separately by `evalPositiveObligationScope`.
    Verdict.mkSat
  | .overseasArt56Territory =>
    evalArt56ExtensionForArticles inp.art56 eventDate referral invokedArticleCode ancillaryUnderlying
  | .extraterritorial =>
    if isContradictoryChaosAndControl inp then
      Verdict.mkConf contradictoryChaosControlCollision
    else
      -- Diplomatic / consular authority & control is recognized even under the
      -- narrow `bankovicStrict` benchmark pole and survives active hostilities.
      let vDiplomatic := evalDiplomaticAuthorityAndControl inp
      -- Physical custody / detention survives active hostilities (Georgia v. Russia (II)
      -- §§ 238–239) under `alSkeiniFunctional`; excluded under `bankovicStrict`.
      let vCustody :=
        match r.extraterritorial with
        | .bankovicStrict => Verdict.mkViol "art1:bankovic_rejects_extraterritorial_custody"
        | .alSkeiniFunctional =>
          Verdict.requireFact inp.physicalCustodyDetention
            "art1:no_physical_custody_detention"
            "art1:physical_custody_fact"
      -- Procedural link (*Guzelyurtlu* / *Hanan* [GC]): scoped to Art. 2/3,
      -- recognized under `alSkeiniFunctional`, survives active hostilities (§ 331).
      let vProcedural :=
        match r.extraterritorial with
        | .bankovicStrict => Verdict.mkViol "art1:bankovic_rejects_procedural_link"
        | .alSkeiniFunctional => evalGuzelyurtluProceduralLink inp invokedArticleCode
      -- Kinetic combat during active-hostilities chaos (*Georgia v. Russia (II)* [GC]
      -- vs *Ukraine and the Netherlands v. Russia* [GC], 9 July 2025).
      let hostilitiesCombatActive : Bool :=
        inp.activeHostilitiesContextOfChaos && inp.actIsCombatHostilities
      let hostilitiesBarred : Bool :=
        hostilitiesCombatActive && (r.activeHostilities == .activeHostilitiesExcluded)
      let vEcaRaw :=
        match r.extraterritorial with
        | .bankovicStrict =>
          if inp.withinEspaceJuridique then
            Verdict.requireEvaluative inp.effectiveControlOverArea
              "art1:no_effective_control_over_area"
              .effectiveControlFactualThreshold
          else
            Verdict.mkViol "art1:outside_espace_juridique_bankovic"
        | .alSkeiniFunctional =>
          Verdict.requireEvaluative inp.effectiveControlOverArea
            "art1:no_effective_control_over_area"
            .effectiveControlFactualThreshold
      let vEca :=
        if hostilitiesBarred then
          match inp.effectiveControlOverArea, inp.preExistingOrContinuingEffectiveControl with
          | .yes, .yes =>
            -- *Ukraine and the Netherlands v. Russia* [GC] (9 July 2025):
            -- pre-existing/continuing effective control is NOT displaced by hostilities.
            vEcaRaw
          | .yes, .unknown =>
            match vEcaRaw.status with
            | .viol => vEcaRaw
            | _ => Verdict.mkOpenTexture (.custom "preexisting_or_continuing_effective_control")
          | _, _ =>
            Verdict.mkViol "art1:active_hostilities_chaos_excluded_georgia_v_russia_ii"
        else
          vEcaRaw
      let vPublicPowers :=
        if hostilitiesBarred then
          Verdict.mkViol "art1:active_hostilities_chaos_bars_public_powers"
        else
          match r.extraterritorial with
          | .bankovicStrict => Verdict.mkViol "art1:bankovic_rejects_public_powers_saa"
          | .alSkeiniFunctional =>
            Verdict.requireFact inp.exerciseOfPublicPowers
              "art1:no_exercise_of_public_powers"
              "art1:exercise_of_public_powers_fact"
      let vOtherSaa :=
        if hostilitiesBarred then
          Verdict.mkViol "art1:active_hostilities_chaos_bars_noncustodial_saa"
        else
          match r.extraterritorial with
          | .bankovicStrict => Verdict.mkViol "art1:bankovic_rejects_functional_saa"
          | .alSkeiniFunctional =>
            Verdict.requireEvaluative inp.otherPhysicalPowerAndControl
              "art1:no_state_agent_physical_control"
              (.custom "state_agent_physical_control_threshold")
      dedupVerdict (Verdict.anyOf "art1:no_extraterritorial_jurisdiction"
        [vDiplomatic, vCustody, vProcedural, vEca, vPublicPowers, vOtherSaa])

/-- Distinct Art. 1 jurisdictional heads recorded in `JurisdictionReport` so
    different bases (e.g., physical custody vs effective control over an area)
    yield distinct, auditable reports (R2-5). -/
inductive JurisdictionHead where
  /-- Primary territorial jurisdiction over metropolitan territory (*Assanidze* [GC]). -/
  | metropolitanTerritorial
  /-- Metropolitan territory with restricted effective control (*Ilascu* [GC] §§ 312–335). -/
  | metropolitanRestrictedControlIlascu
  /-- Art. 56 § 1 / Protocol territorial extension to an overseas/dependent territory. -/
  | art56OverseasExtension
  /-- Extraterritorial SAA (i): diplomatic/consular agents exercising authority and control. -/
  | stateAgentDiplomaticConsular
  /-- Extraterritorial SAA (ii): exercise of public powers abroad (*Al-Skeini* [GC]). -/
  | stateAgentPublicPowers
  /-- Extraterritorial SAA (iii-a): physical custody / detention (*Ocalan*, *Al-Saadoon*, *Hassan*). -/
  | stateAgentPhysicalCustody
  /-- Extraterritorial SAA (iii-b): checkpoint or other physical power & control (*Jaloud* [GC]). -/
  | stateAgentCheckpointPower
  /-- Extraterritorial ECA: effective control over an area (*Loizidou*, *Cyprus v. Turkey*). -/
  | effectiveControlOverArea
  /-- Extraterritorial Art. 2/3 procedural jurisdictional link (*Guzelyurtlu* / *Hanan* [GC]). -/
  | proceduralLinkGuzelyurtluHanan
  deriving DecidableEq, Repr

/-- Per-head `(JurisdictionHead, Verdict)` breakdown for Art. 1 jurisdiction
    under reading `r`, synchronized directly with `evalArt1Jurisdiction` (R2-5). -/
def evalArt1HeadVerdicts (r : JurisdictionReading) (inp : Art1Input)
    (eventDate : SimpleDate := ⟨2020, 1, 1⟩)
    (referral : ReferralChannel := .individualArt34)
    (invokedArticleCode : String := "Art.2")
    (ancillaryUnderlying : Option String := none) : List (JurisdictionHead × Verdict) :=
  match inp.location with
  | .withinMetropolitanTerritory =>
    [(.metropolitanTerritorial, Verdict.mkSat)]
  | .metropolitanTerritoryRestrictedControl =>
    [(.metropolitanRestrictedControlIlascu, Verdict.mkSat)]
  | .overseasArt56Territory =>
    let v56 :=
      evalArt56ExtensionForArticles inp.art56 eventDate referral invokedArticleCode ancillaryUnderlying
    [(.art56OverseasExtension, v56)]
  | .extraterritorial =>
    if isContradictoryChaosAndControl inp then
      []
    else
      let vDiplomatic := evalDiplomaticAuthorityAndControl inp
      let vCustody :=
        match r.extraterritorial with
        | .bankovicStrict => Verdict.mkViol "art1:bankovic_rejects_extraterritorial_custody"
        | .alSkeiniFunctional =>
          Verdict.requireFact inp.physicalCustodyDetention
            "art1:no_physical_custody_detention"
            "art1:physical_custody_fact"
      let vProcedural :=
        match r.extraterritorial with
        | .bankovicStrict => Verdict.mkViol "art1:bankovic_rejects_procedural_link"
        | .alSkeiniFunctional => evalGuzelyurtluProceduralLink inp invokedArticleCode
      let hostilitiesCombatActive : Bool :=
        inp.activeHostilitiesContextOfChaos && inp.actIsCombatHostilities
      let hostilitiesBarred : Bool :=
        hostilitiesCombatActive && (r.activeHostilities == .activeHostilitiesExcluded)
      let vEcaRaw :=
        match r.extraterritorial with
        | .bankovicStrict =>
          if inp.withinEspaceJuridique then
            Verdict.requireEvaluative inp.effectiveControlOverArea
              "art1:no_effective_control_over_area"
              .effectiveControlFactualThreshold
          else
            Verdict.mkViol "art1:outside_espace_juridique_bankovic"
        | .alSkeiniFunctional =>
          Verdict.requireEvaluative inp.effectiveControlOverArea
            "art1:no_effective_control_over_area"
            .effectiveControlFactualThreshold
      let vEca :=
        if hostilitiesBarred then
          match inp.effectiveControlOverArea, inp.preExistingOrContinuingEffectiveControl with
          | .yes, .yes => vEcaRaw
          | .yes, .unknown =>
            match vEcaRaw.status with
            | .viol => vEcaRaw
            | _ => Verdict.mkOpenTexture (.custom "preexisting_or_continuing_effective_control")
          | _, _ =>
            Verdict.mkViol "art1:active_hostilities_chaos_excluded_georgia_v_russia_ii"
        else
          vEcaRaw
      let vPublicPowers :=
        if hostilitiesBarred then
          Verdict.mkViol "art1:active_hostilities_chaos_bars_public_powers"
        else
          match r.extraterritorial with
          | .bankovicStrict => Verdict.mkViol "art1:bankovic_rejects_public_powers_saa"
          | .alSkeiniFunctional =>
            Verdict.requireFact inp.exerciseOfPublicPowers
              "art1:no_exercise_of_public_powers"
              "art1:exercise_of_public_powers_fact"
      let vOtherSaa :=
        if hostilitiesBarred then
          Verdict.mkViol "art1:active_hostilities_chaos_bars_noncustodial_saa"
        else
          match r.extraterritorial with
          | .bankovicStrict => Verdict.mkViol "art1:bankovic_rejects_functional_saa"
          | .alSkeiniFunctional =>
            Verdict.requireEvaluative inp.otherPhysicalPowerAndControl
              "art1:no_state_agent_physical_control"
              (.custom "state_agent_physical_control_threshold")
      [ (.stateAgentDiplomaticConsular, vDiplomatic),
        (.stateAgentPhysicalCustody, vCustody),
        (.proceduralLinkGuzelyurtluHanan, vProcedural),
        (.effectiveControlOverArea, vEca),
        (.stateAgentPublicPowers, vPublicPowers),
        (.stateAgentCheckpointPower, vOtherSaa) ]

/-- List of Art. 1 jurisdictional head(s) that succeeded (`.sat`) under reading `r` (R2-5). -/
def evalSatisfiedJurisdictionHeads (r : JurisdictionReading) (inp : Art1Input)
    (eventDate : SimpleDate := ⟨2020, 1, 1⟩)
    (referral : ReferralChannel := .individualArt34)
    (invokedArticleCode : String := "Art.2")
    (ancillaryUnderlying : Option String := none) : List JurisdictionHead :=
  ((evalArt1HeadVerdicts r inp eventDate referral invokedArticleCode ancillaryUnderlying).filter
    (fun p => p.2.status == .sat)).map Prod.fst

/-- Competence *ratione loci* (coextensive with Art. 1 / Art. 56 territorial and
    extraterritorial jurisdiction). -/
def evalRationeLoci (r : JurisdictionReading) (inp : Art1Input)
    (eventDate : SimpleDate := ⟨2020, 1, 1⟩)
    (referral : ReferralChannel := .individualArt34)
    (invokedArticleCode : String := "Art.2")
    (ancillaryUnderlying : Option String := none) : Verdict :=
  evalArt1Jurisdiction r inp eventDate referral invokedArticleCode ancillaryUnderlying

/-! ### 5. Competence *Ratione Personae* & *Bosphorus*/*Michaud*/*Avotins* Presumption -/

/-- Basis on which the impugned act/omission is attributed to the respondent State. -/
inductive AttributionBasis where
  /-- Direct act or omission of a domestic State organ or agent. -/
  | stateOrganOrAgent
  /-- Act of a private party; attributable only via State acquiescence or
      breach of a positive obligation. -/
  | privateActor (stateAcquiescenceOrPositiveDuty : TriBool)
  /-- Act performed in a UN / International Organisation peacekeeping or security
      mission (*Behrami and Saramati* [GC] vs *Al-Jedda* [GC]). -/
  | ioOrUnMission (ioUltimateAuthorityAndControl : TriBool) (stateEffectiveControl : TriBool)
  /-- Domestic execution by State authorities of a binding EU / IO legal obligation
      (*Bosphorus* [GC] §§ 135–138: attributable *ratione personae* to the State,
      subject to the equivalent-protection presumption on review). -/
  | stateImplementingIoObligation
  deriving DecidableEq, Repr

/-- Input structure for *ratione personae* competence and State attribution.
    Per Art. 58 § 2 (B5), Contracting Party status is determined AT THE TIME OF
    THE FACTS (`respondentWasContractingPartyAtTimeOfFacts`); subsequent exit
    from the Convention (`respondentIsStillContractingPartyToday = .no`) does
    NOT defeat *ratione personae* competence for pre-cessation events! -/
structure RationePersonaeInput where
  /-- Was the respondent a High Contracting Party at the time of the impugned facts? -/
  respondentWasContractingPartyAtTimeOfFacts : TriBool := .yes
  /-- Informational flag: is the respondent still a Contracting Party today?
      Does NOT defeat Art. 58 § 2 competence for pre-cessation events. -/
  respondentIsStillContractingPartyToday     : TriBool := .yes
  /-- Basis of attribution of the impugned act/omission to the respondent State. -/
  attribution                                : AttributionBasis := .stateOrganOrAgent
  deriving DecidableEq, Repr

/-- Evaluate competence *ratione personae* (Contracting Party status at the time
    of the facts + attribution under *Behrami*, *Al-Jedda*, and *Bosphorus* §§ 135–138). -/
def evalRationePersonae (inp : RationePersonaeInput) : Verdict :=
  let vParty := Verdict.requireFact inp.respondentWasContractingPartyAtTimeOfFacts
    "ratione_personae:respondent_not_contracting_party_at_time_of_facts"
    "ratione_personae:contracting_party_at_time_of_facts_fact"
  let vAttrib :=
    match inp.attribution with
    | .stateOrganOrAgent => Verdict.mkSat
    | .stateImplementingIoObligation => Verdict.mkSat
    | .privateActor link =>
      Verdict.requireFact link
        "ratione_personae:unattributed_private_actor"
        "ratione_personae:state_acquiescence_or_positive_duty_fact"
    | .ioOrUnMission ioUlt stateCtrl =>
      match stateCtrl with
      | .yes => Verdict.mkSat
      | .no =>
        match ioUlt with
        | .yes => Verdict.mkViol "ratione_personae:attributed_to_io_behrami"
        | .no => Verdict.mkViol "ratione_personae:no_state_effective_control"
        | .unknown => Verdict.mkViol "ratione_personae:no_state_effective_control"
      | .unknown => Verdict.mkOpenTexture .effectiveControlFactualThreshold
  dedupVerdict (vParty.and vAttrib)

/-- Input for the *Bosphorus* [GC] / *Michaud* / *Avotins* [GC] equivalent-protection
    presumption and manifest-deficiency rebuttal (B6 & B10). -/
structure BosphorusInput where
  /-- Was the measure taken to comply with a strict international-organisation
      (e.g., EU) membership obligation? -/
  strictIoMembershipObligation        : Bool := false
  /-- First prerequisite (*M.S.S.*, *Michaud*): did the State retain any margin
      of manoeuvre / discretion? -/
  stateHadDiscretion                  : TriBool := .no
  /-- Second prerequisite (*Michaud v. France*, *Avotins v. Latvia* [GC] § 105):
      was the full potential of the IO's supervisory machinery deployed (e.g.,
      preliminary reference to the CJEU)? If `.no`, presumption does NOT apply! -/
  ioSupervisoryMachineryFullyDeployed : TriBool := .yes
  /-- Does the IO provide equivalent ("comparable") fundamental-rights protection?
      Evaluative legal question (`openTexture (.custom "bosphorus_equivalent_protection")`). -/
  ioEquivalentProtection              : TriBool := .yes
  /-- Was Convention-rights protection in the particular case "manifestly deficient"
      (*Bosphorus* [GC] § 156, *Avotins* [GC] § 116)? Evaluative open texture. -/
  manifestDeficiency                  : TriBool := .no
  deriving DecidableEq, Repr

/-- Evaluate whether full Convention scrutiny applies (`.sat`) or is shielded by
    the *Bosphorus* [GC] equivalent-protection presumption (`.viol`).
    Closes B6, B10 & R2-4:
      - Short-circuits to `.sat` when `ioSupervisoryMachineryFullyDeployed = .no`
        EVEN IF `stateHadDiscretion = .unknown` (*Michaud* / *Avotins* [GC] § 105).
      - Short-circuits to `.sat` when `stateHadDiscretion = .yes`,
        `ioEquivalentProtection = .no`, or (under the canonical reading)
        `manifestDeficiency = .yes`.
      - Uses `.openTexture` for both `ioEquivalentProtection` and `manifestDeficiency`. -/
def evalBosphorusScrutiny (r : JurisdictionReading) (inp : BosphorusInput) : Verdict :=
  if !inp.strictIoMembershipObligation then
    Verdict.mkSat
  else if inp.stateHadDiscretion == .yes then
    Verdict.mkSat
  else if inp.ioSupervisoryMachineryFullyDeployed == .no then
    Verdict.mkSat
  else if inp.ioEquivalentProtection == .no then
    Verdict.mkSat
  else if r.bosphorus == .bosphorusRebuttedOnManifestDeficiency && inp.manifestDeficiency == .yes then
    Verdict.mkSat
  else
    match inp.stateHadDiscretion with
    | .yes => Verdict.mkSat
    | .unknown => Verdict.mkMissing "bosphorus:state_discretion_fact"
    | .no =>
      match inp.ioSupervisoryMachineryFullyDeployed with
      | .no => Verdict.mkSat
      | .unknown => Verdict.mkMissing "bosphorus:io_supervisory_machinery_deployment_fact"
      | .yes =>
        match r.bosphorus with
        | .bosphorusStrictPresumption =>
          match inp.ioEquivalentProtection with
          | .no => Verdict.mkSat
          | .unknown => Verdict.mkOpenTexture (.custom "bosphorus_equivalent_protection")
          | .yes => Verdict.mkViol "bosphorus:strict_presumption_shields_state"
        | .bosphorusRebuttedOnManifestDeficiency =>
          match inp.manifestDeficiency with
          | .yes => Verdict.mkSat
          | .no =>
            match inp.ioEquivalentProtection with
            | .no => Verdict.mkSat
            | .unknown => Verdict.mkOpenTexture (.custom "bosphorus_equivalent_protection")
            | .yes => Verdict.mkViol "bosphorus:equivalent_protection_presumption_unrebutted"
          | .unknown =>
            match inp.ioEquivalentProtection with
            | .no => Verdict.mkSat
            | .unknown =>
              Verdict.mkUndet (.openTexture (.custom "bosphorus_equivalent_protection"))
                [.openTexture (.custom "bosphorus_manifest_deficiency")]
            | .yes => Verdict.mkOpenTexture (.custom "bosphorus_manifest_deficiency")

/-- Build the finite Dung argumentation graph directly from `inp : BosphorusInput`
    for canonical *Bosphorus*/*Michaud*/*Avotins* defeasible reasoning (B11):
      - `"bosphorus_presumption"` attacks `"full_convention_scrutiny"` when a strict
        IO obligation with equivalent protection exists.
      - `"state_discretion"`, `"supervisory_machinery_not_deployed"`, and
        `"manifest_deficiency"` each attack `"bosphorus_presumption"`, reinstating
        `"full_convention_scrutiny"` in the Dung grounded extension! -/
def bosphorusDungNodes : List String :=
  ["state_discretion", "supervisory_machinery_not_deployed", "manifest_deficiency",
   "bosphorus_presumption", "full_convention_scrutiny"]

def bosphorusDungEdges (inp : BosphorusInput) : List AttackEdge :=
  let presumptionActive : Bool :=
    inp.strictIoMembershipObligation && (inp.ioEquivalentProtection == .yes)
  let ePresumption :=
    if presumptionActive then
      [AttackEdge.mk "bosphorus_presumption" "full_convention_scrutiny"]
    else []
  let eDisc :=
    if inp.stateHadDiscretion == .yes then
      [AttackEdge.mk "state_discretion" "bosphorus_presumption"]
    else []
  let eMach :=
    if inp.ioSupervisoryMachineryFullyDeployed == .no then
      [AttackEdge.mk "supervisory_machinery_not_deployed" "bosphorus_presumption"]
    else []
  let eMan :=
    if inp.manifestDeficiency == .yes then
      [AttackEdge.mk "manifest_deficiency" "bosphorus_presumption"]
    else []
  ePresumption ++ eDisc ++ eMach ++ eMan

def evalBosphorusDungGrounded (inp : BosphorusInput) : GroundedLabel :=
  computeGrounded bosphorusDungNodes (bosphorusDungEdges inp) "full_convention_scrutiny"

/-! ### 6. Competence *Ratione Temporis* (Art. 58, *Blecic*, *Silih*, *Janowiec*) -/

/-- Mode of termination of Convention obligations under Art. 58 (B5). -/
inductive Art58Cessation where
  /-- State remains a High Contracting Party (no denunciation or CoE cessation). -/
  | none
  /-- Art. 58 §§ 1–2 voluntary denunciation by notification to the Secretary General.
      Valid ONLY if `noticeDate` is valid and at least 5 years (`addMonths 60`)
      after `criticalDate`; takes effect 6 months after `noticeDate`.
      Premature notice (<5 years) has NO legal effect! -/
  | voluntaryDenunciation (noticeDate : SimpleDate)
  /-- Art. 58 § 3 cessation of Council of Europe membership (e.g., Russian Federation
      ceased to be a CoE member on 16 March 2022 -> ceased to be a Contracting Party
      6 months later on 16 September 2022 per ECtHR Resolution of 22 March 2022). -/
  | coeMembershipCessation (cessationDate : SimpleDate)
  deriving DecidableEq, Repr

/-- Input for competence *ratione temporis*.
    Single source of truth (B1): carries NO duplicate `eventDate`; the single
    top-level `eventDate` is passed directly into `evalRationeTemporis`. -/
structure RationeTemporisInput where
  /-- Date of entry into force of the Convention/Protocol for the respondent State. -/
  criticalDate                          : SimpleDate
  /-- Art. 58 voluntary denunciation or Art. 58 § 3 CoE membership cessation. -/
  art58Cessation                        : Art58Cessation := .none
  /-- Evaluative legal character: does the impugned situation constitute a
      continuing violation persisting after the critical date (*Loizidou* vs *Blecic*)?
      `.unknown` yields `openTexture (.custom "continuing_violation_legal_character")`. -/
  continuingViolationAfterCriticalDate  : TriBool := .no
  /-- *Blecic v. Croatia* [GC] §§ 77–86 informational flag: unsuccessful post-critical
      domestic remedies do NOT convert an instantaneous pre-ratification act into
      a continuing violation. -/
  unsuccessfulPostCriticalRemedies      : Bool := false
  /-- Does the complaint concern a detachable Art. 2/3 procedural obligation to
      investigate a pre-ratification death/ill-treatment (*Silih* [GC])? -/
  detachableProceduralClaim             : Bool := false
  /-- Optional dated post-critical procedural act or omission (used to verify
      post-critical reviewability and filter out post-denunciation procedural steps). -/
  proceduralActOrOmissionDate           : Option SimpleDate := none
  /-- Fallback factual flag (when `proceduralActOrOmissionDate = none`): was there
      at least one reviewable post-critical procedural act or omission (required
      even under the *Janowiec* Convention-values clause, B9)? -/
  reviewablePostCriticalProceduralAct   : TriBool := .no
  /-- Evaluative assessment: did a significant proportion of the procedural steps
      take place (or ought they to have taken place) after the critical date
      (*Silih* [GC] § 163, *Janowiec* [GC] § 147)?
      `.unknown` yields `openTexture (.custom "silih_significant_proportion_procedural_acts")`. -/
  significantProceduralActsPostCritical : TriBool := .no
  /-- Evaluative genuine-connection assessment (*Silih* / *Janowiec* [GC] § 147).
      `.unknown` yields `openTexture (.custom "silih_genuine_connection")`. -/
  genuineConnectionEvaluative           : TriBool := .no
  /-- Extraordinary *Janowiec* [GC] § 149 "Convention values" clause: did the
      triggering event negate the very foundations of the Convention? -/
  negatesConventionFoundations          : TriBool := .no
  deriving DecidableEq, Repr

/-- Resolved Art. 58 effective termination status (internal helper for B5). -/
inductive Art58Resolution where
  | activeParty
  | invalidDate (code : String)
  | terminatedOn (effectiveDate : SimpleDate) (postCutoffCode : String)
  deriving DecidableEq, Repr

/-- Resolve Art. 58 status directly from `criticalDate` and `art58Cessation`:
      - Voluntary denunciation wires `art58WaitingPeriodMet` (5 years) and
        `art58EffectiveDate` (+6 months); premature notice has NO legal effect!
      - CoE membership cessation applies Art. 58 § 3 (+6 months) and validates
        chronological consistency (`criticalDate <= cessationDate`). -/
def resolveArt58 (criticalDate : SimpleDate) (cess : Art58Cessation) : Art58Resolution :=
  match cess with
  | .none => .activeParty
  | .voluntaryDenunciation noticeDate =>
    if !noticeDate.isValid then
      .invalidDate "ratione_temporis:invalid_art58_notice_date"
    else if art58WaitingPeriodMet criticalDate noticeDate then
      .terminatedOn (art58EffectiveDate noticeDate)
        "ratione_temporis:post_art58_1_voluntary_denunciation"
    else
      -- Art. 58 § 1: notice given before 5 years from ratification is invalid
      -- and has NO legal effect.
      .activeParty
  | .coeMembershipCessation cessationDate =>
    if !cessationDate.isValid then
      .invalidDate "ratione_temporis:invalid_art58_cessation_date"
    else if !criticalDate.le cessationDate then
      .invalidDate "ratione_temporis:cessation_before_ratification"
    else
      .terminatedOn (art58EffectiveDate cessationDate)
        "ratione_temporis:post_art58_3_coe_cessation"

/-- Validate optional `proceduralActOrOmissionDate` for calendar validity and
    chronological consistency (`eventDate <= procDate`): a procedural step
    investigating an event CANNOT occur before the event itself (R2-3). -/
def checkProceduralActDateConsistency (eventDate : SimpleDate)
    (procDateOpt : Option SimpleDate) : Option Verdict :=
  match procDateOpt with
  | none => none
  | some pDate =>
    if !pDate.isValid then
      some (Verdict.mkViol "ratione_temporis:invalid_procedural_act_date")
    else if !eventDate.le pDate then
      some (Verdict.mkMissing "RationeTemporis:inconsistent_procedural_act_before_event")
    else
      none

/-- Check that a reviewable post-critical procedural act/omission exists, is
    chronologically consistent (`eventDate <= pDate` and `criticalDate <= pDate`),
    and is not excluded by Art. 58 termination (B5 #4, B9, R2-3). -/
def evalReviewablePostCriticalAct (eventDate : SimpleDate) (inp : RationeTemporisInput)
    (effectiveEnd : Option SimpleDate) : Verdict :=
  match inp.proceduralActOrOmissionDate with
  | some pDate =>
    if !pDate.isValid then
      Verdict.mkViol "ratione_temporis:invalid_procedural_act_date"
    else if !eventDate.le pDate then
      Verdict.mkMissing "RationeTemporis:inconsistent_procedural_act_before_event"
    else if !inp.criticalDate.le pDate then
      Verdict.mkViol "ratione_temporis:procedural_act_before_critical_date"
    else
      match effectiveEnd with
      | some effDate =>
        if effDate.le pDate then
          Verdict.mkViol "ratione_temporis:procedural_act_post_art58_cessation"
        else Verdict.mkSat
      | none => Verdict.mkSat
  | none =>
    Verdict.requireFact inp.reviewablePostCriticalProceduralAct
      "ratione_temporis:no_reviewable_post_critical_procedural_act"
      "ratione_temporis:post_critical_procedural_act_fact"

/-- Evaluate competence *ratione temporis* under reading `r : JurisdictionReading`
    for single top-level `eventDate : SimpleDate` and `invokedArticleCode`
    (B5, B9, B10, B11, R2-3):
      - *Silih*/*Janowiec* detachable procedural obligation applies ONLY to
        `"Art.2"` or `"Art.3"` complaints (never to `"Art.5"` detention).
      - Any supplied `proceduralActOrOmissionDate` is validated for calendar
        validity and `eventDate <= procDate` across ALL branches (including
        post-ratification), returning `.undet (.missingFact "RationeTemporis:inconsistent_procedural_act_before_event")`
        whenever `procDate < eventDate`. -/
def evalRationeTemporis (r : JurisdictionReading) (eventDate : SimpleDate)
    (inp : RationeTemporisInput) (invokedArticleCode : String := "Art.2") : Verdict :=
  if !inp.criticalDate.isValid || !eventDate.isValid then
    Verdict.mkViol "ratione_temporis:invalid_calendar_date"
  else
    match resolveArt58 inp.criticalDate inp.art58Cessation with
    | .invalidDate code => Verdict.mkViol code
    | res =>
      let effectiveEnd : Option SimpleDate :=
        match res with
        | .terminatedOn effDate _ => some effDate
        | _ => none
      let postDenunciationCode : Option String :=
        match res with
        | .terminatedOn effDate code =>
          if effDate.le eventDate then some code else none
        | _ => none
      match postDenunciationCode with
      | some code => Verdict.mkViol code
      | none =>
        -- Validate any supplied procedural act date up front (calendar validity
        -- & chronological consistency `eventDate <= pDate` across all branches).
        match checkProceduralActDateConsistency eventDate inp.proceduralActOrOmissionDate with
        | some vErr => vErr
        | none =>
          if inp.criticalDate.le eventDate then
            -- Event occurred on or after ratification and strictly before any
            -- effective Art. 58 termination. If a dated detachable procedural step
            -- is impugned, verify `criticalDate <= pDate` and pre-Art. 58 cessation.
            if inp.detachableProceduralClaim then
              match inp.proceduralActOrOmissionDate with
              | some pDate =>
                if !inp.criticalDate.le pDate then
                  Verdict.mkViol "ratione_temporis:procedural_act_before_critical_date"
                else
                  match effectiveEnd with
                  | some effDate =>
                    if effDate.le pDate then
                      Verdict.mkViol "ratione_temporis:procedural_act_post_art58_cessation"
                    else Verdict.mkSat
                  | none => Verdict.mkSat
              | none => Verdict.mkSat
            else Verdict.mkSat
          else
            -- Pre-ratification triggering event (`eventDate < criticalDate`).
            -- Note (*Blecic* [GC]): `unsuccessfulPostCriticalRemedies` does NOT convert
            -- an instantaneous pre-ratification act into a continuing violation.
            let vContinuing := Verdict.requireEvaluative inp.continuingViolationAfterCriticalDate
              "ratione_temporis:pre_critical_date_instantaneous_act"
              (.custom "continuing_violation_legal_character")
            let vDetachable :=
              if !inp.detachableProceduralClaim then
                Verdict.mkViol "ratione_temporis:no_detachable_procedural_obligation"
              else if !isArt2Or3ArticleCode invokedArticleCode then
                Verdict.mkViol "ratione_temporis:silih_detachable_obligation_restricted_to_art2_or_art3"
              else
                let vPostAct := evalReviewablePostCriticalAct eventDate inp effectiveEnd
                -- Route 1: Genuine connection (*Silih* [GC] § 163, *Janowiec* [GC] §§ 145–148)
                let vGenuine :=
                  if !withinSilihTenYearWindow eventDate inp.criticalDate then
                    Verdict.mkViol "ratione_temporis:exceeds_silih_ten_year_genuine_connection"
                  else
                    let vSteps := Verdict.requireEvaluative inp.significantProceduralActsPostCritical
                      "ratione_temporis:insufficient_post_critical_procedural_acts"
                      (.custom "silih_significant_proportion_procedural_acts")
                    let vEval := Verdict.requireEvaluative inp.genuineConnectionEvaluative
                      "ratione_temporis:genuine_connection_not_established"
                      (.custom "silih_genuine_connection")
                    Verdict.allOf [vPostAct, vSteps, vEval]
                -- Route 2: Convention values clause (*Janowiec* [GC] §§ 149–151):
                -- still requires a reviewable post-critical procedural act/omission (B9)!
                let vValues :=
                  match r.silih with
                  | .silihStrictTenYearGenuineConnection =>
                    Verdict.mkViol "ratione_temporis:strict_silih_no_convention_values_clause"
                  | .silihConventionValuesClause =>
                    if !conventionAdoptionDate.le eventDate then
                      Verdict.mkViol "ratione_temporis:pre_1950_convention_adoption_janowiec"
                    else
                      let vNeg := Verdict.requireEvaluative inp.negatesConventionFoundations
                        "ratione_temporis:not_convention_values_negation"
                        (.custom "silih_convention_values")
                      vPostAct.and vNeg
                vGenuine.or vValues
            dedupVerdict (vContinuing.or vDetachable)

/-! ### 7. Article 57 Reservation Validity & Competence *Ratione Materiae* (B2, B3, B10) -/

/-- Treaty reservation-prohibition check:
      - Protocol No. 6 Art. 4 prohibits reservations under Art. 57.
      - Protocol No. 13 Art. 3 prohibits reservations under Art. 57.
      - Protocol No. 16 Art. 9 prohibits reservations under Art. 57. -/
def instrumentAllowsReservations : Instrument → Bool
  | .protocol6  => false
  | .protocol13 => false
  | .protocol16 => false
  | _ => true

/-- Full Art. 57 §§ 1–2 reservation validity input (replaces raw boolean flag, B2;
    safe `.unknown` defaults prevent unpopulated data from stripping competence;
    explicitly models *Belilos* [Plenary] § 49 substantive characterisation and
    temporal force / non-withdrawal). -/
structure Art57ReservationInput where
  /-- *Belilos v. Switzerland* [Plenary] § 49: does the declaration operate as a
      reservation in substance (excluding or modifying the legal effect of a
      provision) regardless of its domestic label? -/
  qualifiesAsReservationInSubstance       : TriBool := .unknown
  /-- Temporal validity: was the reservation still in force and not withdrawn at
      the date of the impugned act/event? -/
  inForceAndNotWithdrawnAtEventDate       : TriBool := .unknown
  /-- Does the reservation cover the specific invoked provision? -/
  coversInvokedProvision                  : TriBool := .unknown
  /-- Art. 57 § 1: is the reservation of a general character (prohibited)? -/
  isOfGeneralCharacter                    : TriBool := .unknown
  /-- Art. 57 § 1: relates to a particular provision & a specific incompatible
      domestic law then in force in the State's territory? -/
  relatesToSpecificIncompatibleLawInForce : TriBool := .unknown
  /-- Art. 57 § 1: made when signing or depositing the instrument of ratification? -/
  madeAtSignatureOrRatification           : TriBool := .unknown
  /-- Art. 57 § 2: contains a brief statement of the law concerned? -/
  containsBriefStatementOfLaw             : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Evaluate whether a lodged reservation is VALID under Art. 57 §§ 1–2,
    *Belilos* § 49 substantive characterisation, temporal force / non-withdrawal,
    and protocol reservation prohibitions (P6 Art. 4, P13 Art. 3, P16 Art. 9).
    - `.sat`   = reservation is VALID and in force (therefore excludes *ratione materiae*).
    - `.viol`  = declaration is not a reservation in substance, has been withdrawn,
                 is prohibited by protocol, or is INVALID / severable (*Belilos* § 60 /
                 *Loizidou* § 93) and does NOT bar Court jurisdiction.
    - `.undet` = validity is unresolved (`.openTexture` for evaluative prongs;
                 `.missingFact` for historical timing, withdrawal, or law-in-force facts). -/
def evalArt57ReservationValidity (inst : Instrument) (res : Art57ReservationInput) : Verdict :=
  if !instrumentAllowsReservations inst then
    Verdict.mkViol "art57:reservations_prohibited_by_protocol"
  else
    let vQualifies := Verdict.requireEvaluative res.qualifiesAsReservationInSubstance
      "art57:declaration_not_reservation_in_substance"
      (.custom "art57_belilos_characterisation_assessment")
    let vInForce := Verdict.requireFact res.inForceAndNotWithdrawnAtEventDate
      "art57:reservation_withdrawn_or_not_in_force"
      "art57:reservation_in_force_at_event_date_fact"
    let vCovers := Verdict.requireEvaluative res.coversInvokedProvision
      "art57:reservation_does_not_cover_provision"
      (.custom "art57_reservation_validity_assessment")
    let vNotGeneral :=
      match res.isOfGeneralCharacter with
      | .no => Verdict.mkSat
      | .yes => Verdict.mkViol "art57_1:reservation_of_general_character"
      | .unknown => Verdict.mkOpenTexture (.custom "art57_reservation_validity_assessment")
    let vSpecificLaw := Verdict.requireFact res.relatesToSpecificIncompatibleLawInForce
      "art57_1:no_specific_incompatible_law_in_force"
      "art57_1:incompatible_law_in_force_fact"
    let vTiming := Verdict.requireFact res.madeAtSignatureOrRatification
      "art57_1:not_made_at_signature_or_ratification"
      "art57_1:signature_or_ratification_timing_fact"
    let vStatement := Verdict.requireEvaluative res.containsBriefStatementOfLaw
      "art57_2:missing_brief_statement_of_law"
      (.custom "art57_reservation_validity_assessment")
    dedupVerdict (Verdict.allOf [vQualifies, vInForce, vCovers, vNotGeneral, vSpecificLaw, vTiming, vStatement])

/-- Input for competence *ratione materiae*, grounded in `Echr.Core.Corpus`. -/
structure RationeMateriaeInput where
  /-- Invoked article code from `Echr.Core.Corpus.coreArticles` (e.g. `"Art.2"`). -/
  invokedArticleCode             : String
  /-- Underlying standalone substantive right invoked in conjunction with
      ancillary `"Art.14"` or `"Art.18"` under `individualArt34` (R2-2). -/
  ancillaryUnderlyingArticleCode : Option String := none
  /-- Treaty instruments ratified and in force for the respondent State. -/
  ratifiedInstruments            : List Instrument := [.convention]
  /-- Evaluative legal question: does the complaint fall within the protected
      scope of the invoked right (`openTexture (.custom "ratione_materiae_scope_of_right")`)? -/
  withinProtectedRightScope      : TriBool := .yes
  /-- Optional Art. 57 reservation lodged by the respondent State (B2). -/
  art57Reservation               : Option Art57ReservationInput := none
  deriving DecidableEq, Repr

/-- Evaluate Art. 32 § 1 referral-channel competence, including Art. 47 §§ 2–3
    advisory-opinion exclusions and Protocol No. 16 Art. 1 / Art. 10 gates (B3, R2-2). -/
def evalArt32Referral (ref : Art32ReferralInput) (mat : RationeMateriaeInput) : Verdict :=
  match ref.channel with
  | .unrecognizedChannel => Verdict.mkViol "art32_1:unrecognized_referral_channel"
  | .interStateArt33 => Verdict.mkSat
  | .individualArt34 => Verdict.mkSat
  | .executionInterpretationArt46 => Verdict.mkSat
  | .advisoryOpinionArt47 =>
    let vNotSecI :=
      match lookupArticle mat.invokedArticleCode with
      | some art =>
        if isSectionIOrProtocolSubstantiveRight art then
          Verdict.mkViol "art47_2:section_i_or_protocol_right_excluded_from_art47_advisory"
        else Verdict.mkSat
      | none => Verdict.mkSat
    let vMaj := Verdict.requireFact ref.art47CommitteeMajorityVote
      "art47_3:no_committee_of_ministers_majority_vote"
      "art47_3:committee_of_ministers_vote_fact"
    let vNonContentious :=
      match ref.art47CouldAriseInContentious with
      | .no => Verdict.mkSat
      | .yes => Verdict.mkViol "art47_2:question_for_contentious_proceedings_excluded"
      | .unknown => Verdict.mkOpenTexture (.custom "art47_2_advisory_scope_assessment")
    dedupVerdict (Verdict.allOf [vNotSecI, vMaj, vNonContentious])
  | .advisoryOpinionProtocol16 =>
    let vP16InForce :=
      if mat.ratifiedInstruments.contains .protocol16 then Verdict.mkSat
      else Verdict.mkViol "p16_art1:protocol16_not_in_force_for_state"
    let vHighCourt := Verdict.requireFact ref.p16DesignatedHighestCourt
      "p16_art1_10:not_designated_highest_court"
      "p16_art1_10:designated_highest_court_fact"
    let vPending := Verdict.requireFact ref.p16PendingDomesticCase
      "p16_art1_2:no_pending_domestic_case"
      "p16_art1_2:pending_domestic_case_fact"
    let vQuestion := Verdict.requireEvaluative ref.isQuestionOfPrincipleRelatingToRights
      "p16_art1_1:not_question_of_principle_relating_to_rights"
      (.custom "p16_question_of_principle_relating_to_rights")
    let vP16Rights :=
      match lookupArticle mat.invokedArticleCode with
      | none => Verdict.mkViol "p16_art1_1:unrecognized_provision"
      | some art =>
        if isSubstantiveConventionOrProtocolRightForP16 art then Verdict.mkSat
        else Verdict.mkViol "p16_art1_1:provision_not_convention_or_protocol_right_or_freedom"
    dedupVerdict (Verdict.allOf [vP16InForce, vHighCourt, vPending, vQuestion, vP16Rights])

/-- Evaluate competence *ratione materiae* against `Echr.Core.Corpus`,
    channel-specific substantive-right rules (B3, R2-2), evaluative right-scope (B10),
    and full Art. 57 §§ 1–2 reservation validity with *Belilos*/*Loizidou*
    severability (B2). -/
def evalRationeMateriae (ref : Art32ReferralInput) (inp : RationeMateriaeInput) : Verdict :=
  match lookupArticle inp.invokedArticleCode with
  | none => Verdict.mkViol "ratione_materiae:right_not_in_convention_or_protocols"
  | some art =>
    if !inp.ratifiedInstruments.contains art.instrument then
      Verdict.mkViol "ratione_materiae:instrument_not_ratified_by_respondent"
    else
      let vChannelRight :=
        match ref.channel with
        | .individualArt34 =>
          if canBeInvokedAsArt34Right art ref.isArt34HindranceComplaint
               inp.ratifiedInstruments inp.ancillaryUnderlyingArticleCode then
            Verdict.mkSat
          else if art.code == "Art.14" then
            Verdict.mkViol "ratione_materiae:ancillary_art14_requires_valid_underlying_right"
          else if art.code == "Art.18" then
            Verdict.mkViol "ratione_materiae:art18_requires_restrictable_ratified_underlying_right"
          else if art.code == "Art.17" then
            Verdict.mkViol "ratione_materiae:art17_never_standalone_art34_right"
          else
            match art.category with
            | .finalAndTerritorial =>
              Verdict.mkViol "ratione_materiae:final_or_territorial_clause_not_standalone_art34_right"
            | .foundationalObligation =>
              Verdict.mkViol "ratione_materiae:art1_not_standalone_substantive_right"
            | .derogationOrAbuseGuard =>
              Verdict.mkViol "ratione_materiae:derogation_or_abuse_guard_not_standalone_art34_right"
            | _ =>
              Verdict.mkViol "ratione_materiae:institutional_clause_not_standalone_art34_right"
        | .interStateArt33 =>
          if art.code == "Art.18" then
            if canBeInvokedAsArt34Right art false inp.ratifiedInstruments inp.ancillaryUnderlyingArticleCode then
              Verdict.mkSat
            else
              Verdict.mkViol "ratione_materiae:art18_requires_restrictable_ratified_underlying_right"
          else if art.code == "Art.14" then
            if canBeInvokedAsArt34Right art false inp.ratifiedInstruments inp.ancillaryUnderlyingArticleCode then
              Verdict.mkSat
            else
              Verdict.mkViol "ratione_materiae:ancillary_art14_requires_valid_underlying_right"
          else
            Verdict.mkSat
        | .advisoryOpinionArt47 =>
          if isSectionIOrProtocolSubstantiveRight art then
            Verdict.mkViol "art47_2:section_i_or_protocol_right_excluded_from_art47_advisory"
          else Verdict.mkSat
        | .advisoryOpinionProtocol16 =>
          if isSubstantiveConventionOrProtocolRightForP16 art then Verdict.mkSat
          else Verdict.mkViol "p16_art1_1:provision_not_convention_or_protocol_right_or_freedom"
        | _ => Verdict.mkSat
      let vScope := Verdict.requireEvaluative inp.withinProtectedRightScope
        "ratione_materiae:outside_protected_right_scope"
        (.custom "ratione_materiae_scope_of_right")
      let vRes :=
        match inp.art57Reservation with
        | none => Verdict.mkSat
        | some res =>
          let vValid := evalArt57ReservationValidity art.instrument res
          match vValid.status with
          | .sat => Verdict.mkViol "ratione_materiae:excluded_by_valid_art57_reservation"
          | .viol => Verdict.mkSat -- Invalid reservation is severable (*Belilos* / *Loizidou*)
          | .undet => vValid
          | .conf => vValid
      dedupVerdict (Verdict.allOf [vChannelRight, vScope, vRes])

/-! ### 8. Unified Competence Assessment & Structured Report -/

/-- Complete input bundle with single source of truth for `referral`, `eventDate`,
    and `rationeMateriae.invokedArticleCode`. -/
structure CompetenceInput where
  referral        : Art32ReferralInput := {}
  /-- Single authoritative date of the principal impugned act/event. -/
  eventDate       : SimpleDate
  art1            : Art1Input
  rationePersonae : RationePersonaeInput := {}
  bosphorus       : BosphorusInput := {}
  rationeTemporis : RationeTemporisInput
  rationeMateriae : RationeMateriaeInput
  deriving DecidableEq, Repr

/-- Full structured competence report separating Art. 32 *Kompetenz-Kompetenz*,
    Art. 1 satisfied jurisdictional heads (R2-5), Art. 56 § 1 vs § 4, *Ilascu*
    reduced positive-obligation scope, Art. 57 reservation validity, pure Art. 32
    competence, and the *Bosphorus* gate. -/
structure JurisdictionReport where
  kompetenzKompetenzDecider  : JurisdictionDecider
  art32Referral              : Verdict
  art1RationeLoci            : Verdict
  satisfiedJurisdictionHeads : List JurisdictionHead
  art56TerritorialExtension  : Option Verdict
  art56IndividualPetition    : Option Verdict
  positiveObligationScope    : PositiveObligationScope
  rationePersonae            : Verdict
  rationeTemporis            : Verdict
  rationeMateriae            : Verdict
  art57ReservationValidity   : Option Verdict
  bosphorusScrutiny          : Verdict
  fullCompetence             : Verdict
  fullReviewGate             : Verdict

/-- Pure Art. 32 competence across referral channel and all four dimensions
    (`rationeLoci` / Art. 1, `rationePersonae`, `rationeTemporis`, `rationeMateriae`). -/
def evalFullCompetence (r : JurisdictionReading) (inp : CompetenceInput) : Verdict :=
  dedupVerdict (Verdict.allOf [
    evalArt32Referral inp.referral inp.rationeMateriae,
    evalRationeLoci r inp.art1 inp.eventDate inp.referral.channel
      inp.rationeMateriae.invokedArticleCode inp.rationeMateriae.ancillaryUnderlyingArticleCode,
    evalRationePersonae inp.rationePersonae,
    evalRationeTemporis r inp.eventDate inp.rationeTemporis inp.rationeMateriae.invokedArticleCode,
    evalRationeMateriae inp.referral inp.rationeMateriae
  ])

/-- Combined competence + *Bosphorus* full-scrutiny gate (depends on all 4 axes
    of `JurisdictionReading`). -/
def evalCompetenceWithBosphorusGate (r : JurisdictionReading) (inp : CompetenceInput) : Verdict :=
  dedupVerdict ((evalFullCompetence r inp).and (evalBosphorusScrutiny r inp.bosphorus))

/-- Build the full diagnostic `JurisdictionReport` for reading `r`. -/
def evalJurisdictionReport (r : JurisdictionReading) (inp : CompetenceInput) : JurisdictionReport :=
  let decider := decidingAuthorityArt32_2 inp.referral
  let v32 := evalArt32Referral inp.referral inp.rationeMateriae
  let vLoci := evalRationeLoci r inp.art1 inp.eventDate inp.referral.channel
    inp.rationeMateriae.invokedArticleCode inp.rationeMateriae.ancillaryUnderlyingArticleCode
  let heads := evalSatisfiedJurisdictionHeads r inp.art1 inp.eventDate inp.referral.channel
    inp.rationeMateriae.invokedArticleCode inp.rationeMateriae.ancillaryUnderlyingArticleCode
  let art56Terr : Option Verdict :=
    match inp.art1.location with
    | .overseasArt56Territory =>
      some (evalArt56TerritorialForArticles inp.art1.art56 inp.eventDate
        inp.rationeMateriae.invokedArticleCode inp.rationeMateriae.ancillaryUnderlyingArticleCode)
    | _ => none
  let art56Ind : Option Verdict :=
    match inp.art1.location with
    | .overseasArt56Territory =>
      some (evalArt56IndividualPetitionDeclaration inp.art1.art56 inp.referral.channel)
    | _ => none
  let posScope := evalPositiveObligationScope inp.art1
  let vPers := evalRationePersonae inp.rationePersonae
  let vTemp := evalRationeTemporis r inp.eventDate inp.rationeTemporis inp.rationeMateriae.invokedArticleCode
  let vMat := evalRationeMateriae inp.referral inp.rationeMateriae
  let art57Val : Option Verdict :=
    match lookupArticle inp.rationeMateriae.invokedArticleCode, inp.rationeMateriae.art57Reservation with
    | some art, some res => some (evalArt57ReservationValidity art.instrument res)
    | _, _ => none
  let vBosp := evalBosphorusScrutiny r inp.bosphorus
  let vComp := dedupVerdict (Verdict.allOf [v32, vLoci, vPers, vTemp, vMat])
  ⟨decider, v32, vLoci, heads, art56Terr, art56Ind, posScope, vPers, vTemp, vMat, art57Val,
   vBosp, vComp, dedupVerdict (vComp.and vBosp)⟩

/-! ### 9. Helper Lemmas for Status Rank, Non-Conflict & Monotonicity -/

private theorem statusTag_and_ne_conf {a b : StatusTag} (ha : a ≠ .conf) (hb : b ≠ .conf) :
    StatusTag.and a b ≠ .conf := by
  cases a <;> cases b <;> simp [StatusTag.and] at ha hb ⊢

private theorem statusTag_or_ne_conf {a b : StatusTag} (ha : a ≠ .conf) (hb : b ≠ .conf) :
    StatusTag.or a b ≠ .conf := by
  cases a <;> cases b <;> simp [StatusTag.or] at ha hb ⊢

private theorem statusTag_and_mono_all {a1 a2 b1 b2 : StatusTag}
    (ha : statusRank a1 ≤ statusRank a2) (hb : statusRank b1 ≤ statusRank b2) :
    statusRank (StatusTag.and a1 b1) ≤ statusRank (StatusTag.and a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    simp [statusRank, StatusTag.and] at ha hb ⊢

private theorem statusTag_or_mono_all {a1 a2 b1 b2 : StatusTag}
    (ha : statusRank a1 ≤ statusRank a2) (hb : statusRank b1 ≤ statusRank b2) :
    statusRank (StatusTag.or a1 b1) ≤ statusRank (StatusTag.or a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    simp [statusRank, StatusTag.or] at ha hb ⊢

private theorem verdict_and_ne_conf {v1 v2 : Verdict}
    (h1 : v1.status ≠ .conf) (h2 : v2.status ≠ .conf) :
    (v1.and v2).status ≠ .conf := by
  rw [verdict_and_status]
  exact statusTag_and_ne_conf h1 h2

private theorem verdict_or_ne_conf {v1 v2 : Verdict}
    (h1 : v1.status ≠ .conf) (h2 : v2.status ≠ .conf) :
    (v1.or v2).status ≠ .conf := by
  rw [verdict_or_status]
  exact statusTag_or_ne_conf h1 h2

private theorem verdict_and_mono {v1 v2 w1 w2 : Verdict}
    (hv : statusRank v1.status ≤ statusRank v2.status)
    (hw : statusRank w1.status ≤ statusRank w2.status) :
    statusRank (v1.and w1).status ≤ statusRank (v2.and w2).status := by
  rw [verdict_and_status, verdict_and_status]
  exact statusTag_and_mono_all hv hw

private theorem verdict_or_mono {v1 v2 w1 w2 : Verdict}
    (hv : statusRank v1.status ≤ statusRank v2.status)
    (hw : statusRank w1.status ≤ statusRank w2.status) :
    statusRank (v1.or w1).status ≤ statusRank (v2.or w2).status := by
  rw [verdict_or_status, verdict_or_status]
  exact statusTag_or_mono_all hv hw

private theorem requireFact_ne_conf (tb : TriBool) (vc ml : String) :
    (Verdict.requireFact tb vc ml).status ≠ .conf := by
  cases tb <;> simp [Verdict.requireFact, Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]

private theorem requireEvaluative_ne_conf (tb : TriBool) (vc : String) (ot : OpenTextureReason) :
    (Verdict.requireEvaluative tb vc ot).status ≠ .conf := by
  cases tb <;> simp [Verdict.requireEvaluative, Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]

private theorem evalArt56TerritorialExtension_ne_conf (inp : Art56Input) (eventDate : SimpleDate)
    (inst : Instrument) :
    (evalArt56TerritorialExtension inp eventDate inst).status ≠ .conf := by
  unfold evalArt56TerritorialExtension
  by_cases hdv : eventDate.isValid = true
  · simp only [hdv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases instrumentHasTerritorialExtensionClause inst with
    | false => simp [Verdict.mkViol]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases inp.declarationMade with
      | no => simp [Verdict.mkViol]
      | unknown => simp [Verdict.mkMissing, Verdict.mkUndet]
      | yes =>
        rw [dedupVerdict_status]
        simp only [Verdict.allOf]
        apply verdict_and_ne_conf
        · split <;> simp [Verdict.mkSat, Verdict.mkViol]
        · apply verdict_and_ne_conf
          · cases inp.declarationReceiptDate with
            | none => simp [Verdict.mkMissing, Verdict.mkUndet]
            | some d =>
              by_cases hrv : d.isValid = true
              · by_cases he : (territorialExtensionEffectiveDate inst d).le eventDate = true <;>
                  simp [hrv, he, Verdict.mkSat, Verdict.mkViol]
              · simp [hrv, Verdict.mkViol]
          · cases inp.denouncedEffectiveBeforeEvent <;>
              simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]
  · simp [hdv, Verdict.mkViol]

private theorem evalArt56IndividualPetitionDeclaration_ne_conf (inp : Art56Input)
    (ch : ReferralChannel) :
    (evalArt56IndividualPetitionDeclaration inp ch).status ≠ .conf := by
  cases ch <;> simp [evalArt56IndividualPetitionDeclaration, Verdict.mkSat]
  exact requireFact_ne_conf _ _ _

private theorem evalArt56Extension_ne_conf (inp : Art56Input) (eventDate : SimpleDate)
    (ch : ReferralChannel) (inst : Instrument) :
    (evalArt56Extension inp eventDate ch inst).status ≠ .conf := by
  rw [evalArt56Extension, dedupVerdict_status]
  exact verdict_and_ne_conf
    (evalArt56TerritorialExtension_ne_conf inp eventDate inst)
    (evalArt56IndividualPetitionDeclaration_ne_conf inp ch)

private theorem evalArt56TerritorialForArticles_ne_conf (inp : Art56Input) (eventDate : SimpleDate)
    (code : String) (anc : Option String) :
    (evalArt56TerritorialForArticles inp eventDate code anc).status ≠ .conf := by
  unfold evalArt56TerritorialForArticles
  cases lookupArticle code with
  | none => simp [Verdict.mkViol]
  | some art =>
    dsimp only
    split
    · cases anc with
      | none => exact evalArt56TerritorialExtension_ne_conf inp eventDate art.instrument
      | some uCode =>
        dsimp only
        cases lookupArticle uCode with
        | none =>
          dsimp only
          rw [dedupVerdict_status]
          exact verdict_and_ne_conf (evalArt56TerritorialExtension_ne_conf _ _ _) (by simp [Verdict.mkViol])
        | some uArt =>
          dsimp only
          rw [dedupVerdict_status]
          exact verdict_and_ne_conf (evalArt56TerritorialExtension_ne_conf _ _ _)
            (evalArt56TerritorialExtension_ne_conf _ _ _)
    · exact evalArt56TerritorialExtension_ne_conf inp eventDate art.instrument

private theorem evalArt56ExtensionForArticles_ne_conf (inp : Art56Input) (eventDate : SimpleDate)
    (ch : ReferralChannel) (code : String) (anc : Option String) :
    (evalArt56ExtensionForArticles inp eventDate ch code anc).status ≠ .conf := by
  rw [evalArt56ExtensionForArticles, dedupVerdict_status]
  exact verdict_and_ne_conf
    (evalArt56TerritorialForArticles_ne_conf inp eventDate code anc)
    (evalArt56IndividualPetitionDeclaration_ne_conf inp ch)

private theorem evalDiplomaticAuthorityAndControl_ne_conf (inp : Art1Input) :
    (evalDiplomaticAuthorityAndControl inp).status ≠ .conf := by
  unfold evalDiplomaticAuthorityAndControl
  cases inp.diplomaticOrConsularPresence <;>
  cases inp.diplomaticOrConsularAuthorityAndControl <;>
  simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkOpenTexture, Verdict.mkUndet]

private theorem evalGuzelyurtluProceduralLink_ne_conf (inp : Art1Input) (code : String) :
    (evalGuzelyurtluProceduralLink inp code).status ≠ .conf := by
  unfold evalGuzelyurtluProceduralLink
  cases inp.art2Or3ProceduralClaim with
  | false => simp [Verdict.mkViol]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : isArt2Or3ArticleCode code = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases inp.isHananUnMandatedArmedConflictOutsideEspace with
      | true => exact requireEvaluative_ne_conf _ _ _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [dedupVerdict_status]
        exact verdict_or_ne_conf (requireFact_ne_conf _ _ _) (requireEvaluative_ne_conf _ _ _)
    · simp [hc, Verdict.mkViol]

private theorem evalArt32Referral_ne_conf (ref : Art32ReferralInput) (mat : RationeMateriaeInput) :
    (evalArt32Referral ref mat).status ≠ .conf := by
  unfold evalArt32Referral
  cases ref.channel with
  | unrecognizedChannel => simp [Verdict.mkViol]
  | interStateArt33 => simp [Verdict.mkSat]
  | individualArt34 => simp [Verdict.mkSat]
  | executionInterpretationArt46 => simp [Verdict.mkSat]
  | advisoryOpinionArt47 =>
    rw [dedupVerdict_status]
    simp only [Verdict.allOf]
    apply verdict_and_ne_conf
    · split
      · split <;> simp [Verdict.mkSat, Verdict.mkViol]
      · simp [Verdict.mkSat]
    · apply verdict_and_ne_conf (requireFact_ne_conf _ _ _)
      cases ref.art47CouldAriseInContentious <;>
        simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]
  | advisoryOpinionProtocol16 =>
    rw [dedupVerdict_status]
    simp only [Verdict.allOf]
    apply verdict_and_ne_conf
    · cases mat.ratifiedInstruments.contains .protocol16 <;> simp [Verdict.mkSat, Verdict.mkViol]
    · apply verdict_and_ne_conf (requireFact_ne_conf _ _ _)
      apply verdict_and_ne_conf (requireFact_ne_conf _ _ _)
      apply verdict_and_ne_conf (requireEvaluative_ne_conf _ _ _)
      cases lookupArticle mat.invokedArticleCode with
      | none => simp [Verdict.mkViol]
      | some art =>
        dsimp only
        split <;> simp [Verdict.mkSat, Verdict.mkViol]

private theorem evalRationePersonae_ne_conf (inp : RationePersonaeInput) :
    (evalRationePersonae inp).status ≠ .conf := by
  unfold evalRationePersonae
  rw [dedupVerdict_status]
  apply verdict_and_ne_conf (requireFact_ne_conf _ _ _)
  cases inp.attribution with
  | stateOrganOrAgent => simp [Verdict.mkSat]
  | stateImplementingIoObligation => simp [Verdict.mkSat]
  | privateActor link => exact requireFact_ne_conf _ _ _
  | ioOrUnMission ioUlt stateCtrl =>
    cases stateCtrl with
    | yes => simp [Verdict.mkSat]
    | unknown => simp [Verdict.mkOpenTexture, Verdict.mkUndet]
    | no => cases ioUlt <;> simp [Verdict.mkViol]

private theorem evalArt57ReservationValidity_ne_conf (inst : Instrument)
    (res : Art57ReservationInput) :
    (evalArt57ReservationValidity inst res).status ≠ .conf := by
  unfold evalArt57ReservationValidity
  cases instrumentAllowsReservations inst with
  | false => simp [Verdict.mkViol]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [dedupVerdict_status]
    simp only [Verdict.allOf]
    apply verdict_and_ne_conf (requireEvaluative_ne_conf _ _ _)
    apply verdict_and_ne_conf (requireFact_ne_conf _ _ _)
    apply verdict_and_ne_conf (requireEvaluative_ne_conf _ _ _)
    apply verdict_and_ne_conf
    · cases res.isOfGeneralCharacter <;>
        simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]
    apply verdict_and_ne_conf (requireFact_ne_conf _ _ _)
    exact verdict_and_ne_conf (requireFact_ne_conf _ _ _) (requireEvaluative_ne_conf _ _ _)

private theorem evalRationeMateriae_ne_conf (ref : Art32ReferralInput)
    (inp : RationeMateriaeInput) :
    (evalRationeMateriae ref inp).status ≠ .conf := by
  unfold evalRationeMateriae
  split
  · simp [Verdict.mkViol]
  · rename_i art _
    split
    · simp [Verdict.mkViol]
    · rw [dedupVerdict_status]
      simp only [Verdict.allOf]
      apply verdict_and_ne_conf
      · split
        · split
          · simp [Verdict.mkSat]
          · split
            · simp [Verdict.mkViol]
            · split
              · simp [Verdict.mkViol]
              · split
                · simp [Verdict.mkViol]
                · cases art.category <;> simp [Verdict.mkViol]
        · split
          · split <;> simp [Verdict.mkSat, Verdict.mkViol]
          · split
            · split <;> simp [Verdict.mkSat, Verdict.mkViol]
            · simp [Verdict.mkSat]
        · split <;> simp [Verdict.mkSat, Verdict.mkViol]
        · split <;> simp [Verdict.mkSat, Verdict.mkViol]
        · simp [Verdict.mkSat]
      · apply verdict_and_ne_conf (requireEvaluative_ne_conf _ _ _)
        cases inp.art57Reservation with
        | none => simp [Verdict.mkSat]
        | some res =>
          have hnc := evalArt57ReservationValidity_ne_conf art.instrument res
          cases hv : (evalArt57ReservationValidity art.instrument res).status with
          | sat => simp [hv, Verdict.mkViol]
          | viol => simp [hv, Verdict.mkSat]
          | undet => simp [hv]
          | conf => exact absurd hv hnc

private theorem checkProceduralActDateConsistency_ne_conf (eventDate : SimpleDate)
    (procDateOpt : Option SimpleDate) (v : Verdict)
    (h : checkProceduralActDateConsistency eventDate procDateOpt = some v) :
    v.status ≠ .conf := by
  unfold checkProceduralActDateConsistency at h
  cases procDateOpt with
  | none => simp at h
  | some pDate =>
    by_cases hv : pDate.isValid = true
    · by_cases hle : eventDate.le pDate = true
      · simp [hv, hle] at h
      · simp only [hv, hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                   Option.some.injEq] at h
        subst h
        simp [Verdict.mkMissing, Verdict.mkUndet]
    · simp only [hv, Bool.not_false, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [Verdict.mkViol]

private theorem evalReviewablePostCriticalAct_ne_conf (eventDate : SimpleDate)
    (inp : RationeTemporisInput) (effectiveEnd : Option SimpleDate) :
    (evalReviewablePostCriticalAct eventDate inp effectiveEnd).status ≠ .conf := by
  unfold evalReviewablePostCriticalAct
  split
  · split
    · simp [Verdict.mkViol]
    · split
      · simp [Verdict.mkMissing, Verdict.mkUndet]
      · split
        · simp [Verdict.mkViol]
        · split
          · split <;> simp [Verdict.mkSat, Verdict.mkViol]
          · simp [Verdict.mkSat]
  · exact requireFact_ne_conf _ _ _

private theorem statusTag_and_viol_left {b : StatusTag} (hb : b ≠ .conf) :
    StatusTag.and .viol b = .viol := by
  cases b <;> simp [StatusTag.and] at hb ⊢

private theorem statusTag_and_viol_right {a : StatusTag} (ha : a ≠ .conf) :
    StatusTag.and a .viol = .viol := by
  cases a <;> simp [StatusTag.and] at ha ⊢

private theorem statusTag_or_sat_of_ne_conf {b : StatusTag} (h : StatusTag.or .sat b ≠ .conf) :
    StatusTag.or .sat b = .sat := by
  cases b <;> simp [StatusTag.or] at h ⊢

private theorem statusTag_or_sat_mid_of_ne_conf {a b : StatusTag}
    (h : StatusTag.or a (StatusTag.or .sat b) ≠ .conf) :
    StatusTag.or a (StatusTag.or .sat b) = .sat := by
  cases a <;> cases b <;> simp [StatusTag.or] at h ⊢

private theorem statusTag_or_sat_third_of_ne_conf {a b c : StatusTag}
    (h : StatusTag.or a (StatusTag.or b (StatusTag.or .sat c)) ≠ .conf) :
    StatusTag.or a (StatusTag.or b (StatusTag.or .sat c)) = .sat := by
  cases a <;> cases b <;> cases c <;> simp [StatusTag.or] at h ⊢

private theorem statusTag_or_sat_fourth_of_ne_conf {a b c d : StatusTag}
    (h : StatusTag.or a (StatusTag.or b (StatusTag.or c (StatusTag.or .sat d))) ≠ .conf) :
    StatusTag.or a (StatusTag.or b (StatusTag.or c (StatusTag.or .sat d))) = .sat := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [StatusTag.or] at h ⊢

/-! ### 10. Interpretive Coordinate Space & Order Theorems -/

theorem allJurisdictionReadings_length :
    allJurisdictionReadings.length = 16 := by
  decide

theorem allJurisdictionReadings_nodup :
    allJurisdictionReadings.eraseDups.length = 16 := by
  decide

theorem allJurisdictionReadings_complete (r : JurisdictionReading) :
    r ∈ allJurisdictionReadings := by
  rcases r with ⟨e, a, b, s⟩
  cases e <;> cases a <;> cases b <;> cases s <;> decide

theorem reading_le_refl (r : JurisdictionReading) : r.le r = true := by
  rcases r with ⟨e, a, b, s⟩
  cases e <;> cases a <;> cases b <;> cases s <;> rfl

theorem reading_le_trans (r1 r2 r3 : JurisdictionReading)
    (h12 : r1.le r2 = true) (h23 : r2.le r3 = true) : r1.le r3 = true := by
  rcases r1 with ⟨e1, a1, b1, s1⟩
  rcases r2 with ⟨e2, a2, b2, s2⟩
  rcases r3 with ⟨e3, a3, b3, s3⟩
  cases e1 <;> cases e2 <;> cases e3 <;>
  cases a1 <;> cases a2 <;> cases a3 <;>
  cases b1 <;> cases b2 <;> cases b3 <;>
  cases s1 <;> cases s2 <;> cases s3 <;>
  simp [JurisdictionReading.le, ExtraterritorialModel.le, ActiveHostilitiesAxis.le,
        BosphorusAxis.le, SilihTemporalAxis.le] at h12 h23 ⊢

theorem reading_bounds (r : JurisdictionReading) :
    r_strictest.le r = true ∧ r.le r_broadest = true := by
  rcases r with ⟨e, a, b, s⟩
  cases e <;> cases a <;> cases b <;> cases s <;> decide

/-! ### 11. Non-Conflict, Monotonicity & Invariance Theorems -/

theorem evalArt1Jurisdiction_no_conf (r : JurisdictionReading) (inp : Art1Input)
    (eventDate : SimpleDate) (referral : ReferralChannel) (code : String)
    (hcons : isContradictoryChaosAndControl inp = false)
    (anc : Option String := none) :
    (evalArt1Jurisdiction r inp eventDate referral code anc).status ≠ .conf := by
  unfold evalArt1Jurisdiction
  cases inp.location with
  | withinMetropolitanTerritory => simp [Verdict.mkSat]
  | metropolitanTerritoryRestrictedControl => simp [Verdict.mkSat]
  | overseasArt56Territory =>
    exact evalArt56ExtensionForArticles_ne_conf _ _ _ _ _
  | extraterritorial =>
    simp only [hcons, Bool.false_eq_true, ↓reduceIte]
    rw [dedupVerdict_status]
    simp only [Verdict.anyOf]
    apply verdict_or_ne_conf (evalDiplomaticAuthorityAndControl_ne_conf _)
    apply verdict_or_ne_conf
    · cases r.extraterritorial with
      | bankovicStrict => simp [Verdict.mkViol]
      | alSkeiniFunctional => exact requireFact_ne_conf _ _ _
    apply verdict_or_ne_conf
    · cases r.extraterritorial with
      | bankovicStrict => simp [Verdict.mkViol]
      | alSkeiniFunctional => exact evalGuzelyurtluProceduralLink_ne_conf _ _
    apply verdict_or_ne_conf
    · cases inp.activeHostilitiesContextOfChaos <;> cases inp.actIsCombatHostilities <;>
      cases r.activeHostilities <;> cases r.extraterritorial <;>
      cases inp.withinEspaceJuridique <;> cases inp.effectiveControlOverArea <;>
      cases inp.preExistingOrContinuingEffectiveControl <;>
      simp [Verdict.mkViol, Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet,
            Verdict.requireEvaluative]
    apply verdict_or_ne_conf
    · cases inp.activeHostilitiesContextOfChaos <;> cases inp.actIsCombatHostilities <;>
      cases r.activeHostilities <;> cases r.extraterritorial <;>
      simp [Verdict.mkViol] <;> exact requireFact_ne_conf _ _ _
    · cases inp.activeHostilitiesContextOfChaos <;> cases inp.actIsCombatHostilities <;>
      cases r.activeHostilities <;> cases r.extraterritorial <;>
      simp [Verdict.mkViol] <;> exact requireEvaluative_ne_conf _ _ _

theorem evalArt1Jurisdiction_monotone (r1 r2 : JurisdictionReading) (inp : Art1Input)
    (eventDate : SimpleDate) (referral : ReferralChannel) (code : String)
    (hle : r1.le r2 = true)
    (anc : Option String := none) :
    statusRank (evalArt1Jurisdiction r1 inp eventDate referral code anc).status ≤
    statusRank (evalArt1Jurisdiction r2 inp eventDate referral code anc).status := by
  rcases r1 with ⟨e1, a1, b1, s1⟩
  rcases r2 with ⟨e2, a2, b2, s2⟩
  simp only [JurisdictionReading.le, Bool.and_eq_true] at hle
  obtain ⟨⟨⟨he, ha⟩, _⟩, _⟩ := hle
  unfold evalArt1Jurisdiction
  cases inp.location with
  | withinMetropolitanTerritory => exact Nat.le_refl _
  | metropolitanTerritoryRestrictedControl => exact Nat.le_refl _
  | overseasArt56Territory => exact Nat.le_refl _
  | extraterritorial =>
    cases hcon : isContradictoryChaosAndControl inp with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [dedupVerdict_status, dedupVerdict_status]
      simp only [Verdict.anyOf]
      apply verdict_or_mono (Nat.le_refl _)
      apply verdict_or_mono
      · cases e1 <;> cases e2 <;> simp [ExtraterritorialModel.le, Verdict.mkViol, statusRank] at he ⊢
      apply verdict_or_mono
      · cases e1 <;> cases e2 <;> simp [ExtraterritorialModel.le, Verdict.mkViol, statusRank] at he ⊢
      apply verdict_or_mono
      · cases inp.activeHostilitiesContextOfChaos <;> cases inp.actIsCombatHostilities <;>
        cases a1 <;> cases a2 <;> cases e1 <;> cases e2 <;>
        cases inp.withinEspaceJuridique <;> cases inp.effectiveControlOverArea <;>
        cases inp.preExistingOrContinuingEffectiveControl <;>
        simp [ExtraterritorialModel.le, ActiveHostilitiesAxis.le, Verdict.mkViol,
              Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet,
              Verdict.requireEvaluative, statusRank] at he ha ⊢
      apply verdict_or_mono
      · cases inp.activeHostilitiesContextOfChaos <;> cases inp.actIsCombatHostilities <;>
        cases a1 <;> cases a2 <;> cases e1 <;> cases e2 <;>
        simp [ExtraterritorialModel.le, ActiveHostilitiesAxis.le, Verdict.mkViol, statusRank] at he ha ⊢
      · cases inp.activeHostilitiesContextOfChaos <;> cases inp.actIsCombatHostilities <;>
        cases a1 <;> cases a2 <;> cases e1 <;> cases e2 <;>
        simp [ExtraterritorialModel.le, ActiveHostilitiesAxis.le, Verdict.mkViol, statusRank] at he ha ⊢

theorem evalBosphorusScrutiny_no_conf (r : JurisdictionReading) (inp : BosphorusInput) :
    (evalBosphorusScrutiny r inp).status ≠ .conf := by
  unfold evalBosphorusScrutiny
  cases inp.strictIoMembershipObligation <;>
  cases inp.stateHadDiscretion <;>
  cases inp.ioSupervisoryMachineryFullyDeployed <;>
  cases r.bosphorus <;>
  cases inp.ioEquivalentProtection <;>
  cases inp.manifestDeficiency <;>
  simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkOpenTexture, Verdict.mkUndet]

theorem evalBosphorusScrutiny_monotone (r1 r2 : JurisdictionReading) (inp : BosphorusInput)
    (hle : r1.le r2 = true) :
    statusRank (evalBosphorusScrutiny r1 inp).status ≤
    statusRank (evalBosphorusScrutiny r2 inp).status := by
  rcases r1 with ⟨e1, a1, b1, s1⟩
  rcases r2 with ⟨e2, a2, b2, s2⟩
  simp only [JurisdictionReading.le, Bool.and_eq_true] at hle
  obtain ⟨⟨_, hb⟩, _⟩ := hle
  unfold evalBosphorusScrutiny
  cases inp.strictIoMembershipObligation <;>
  cases inp.stateHadDiscretion <;>
  cases inp.ioSupervisoryMachineryFullyDeployed <;>
  cases b1 <;> cases b2 <;>
  cases inp.ioEquivalentProtection <;>
  cases inp.manifestDeficiency <;>
  simp [BosphorusAxis.le, Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing,
        Verdict.mkOpenTexture, Verdict.mkUndet, statusRank] at hb ⊢

theorem evalRationeTemporis_no_conf (r : JurisdictionReading) (eventDate : SimpleDate)
    (inp : RationeTemporisInput) (code : String := "Art.2") :
    (evalRationeTemporis r eventDate inp code).status ≠ .conf := by
  unfold evalRationeTemporis
  cases hdv : (!inp.criticalDate.isValid || !eventDate.isValid) with
  | true => simp [Verdict.mkViol]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hres : resolveArt58 inp.criticalDate inp.art58Cessation with
    | invalidDate errCode => simp [Verdict.mkViol]
    | activeParty =>
      simp only []
      cases hpc : checkProceduralActDateConsistency eventDate inp.proceduralActOrOmissionDate with
      | some vErr => exact checkProceduralActDateConsistency_ne_conf _ _ _ hpc
      | none =>
        cases inp.criticalDate.le eventDate with
        | true =>
          simp only [↓reduceIte]
          cases inp.detachableProceduralClaim with
          | false => simp [Verdict.mkSat]
          | true =>
            simp only [↓reduceIte]
            cases inp.proceduralActOrOmissionDate with
            | none => simp [Verdict.mkSat]
            | some pDate =>
              dsimp only
              split <;> simp [Verdict.mkSat, Verdict.mkViol]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [dedupVerdict_status]
          apply verdict_or_ne_conf (requireEvaluative_ne_conf _ _ _)
          cases inp.detachableProceduralClaim with
          | false => simp [Verdict.mkViol]
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases isArt2Or3ArticleCode code with
            | false => simp [Verdict.mkViol]
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              apply verdict_or_ne_conf
              · cases withinSilihTenYearWindow eventDate inp.criticalDate with
                | false => simp [Verdict.mkViol]
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Verdict.allOf]
                  exact verdict_and_ne_conf (evalReviewablePostCriticalAct_ne_conf _ _ _)
                    (verdict_and_ne_conf (requireEvaluative_ne_conf _ _ _) (requireEvaluative_ne_conf _ _ _))
              · cases r.silih with
                | silihStrictTenYearGenuineConnection => simp [Verdict.mkViol]
                | silihConventionValuesClause =>
                  cases conventionAdoptionDate.le eventDate with
                  | false => simp [Verdict.mkViol]
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    exact verdict_and_ne_conf (evalReviewablePostCriticalAct_ne_conf _ _ _)
                      (requireEvaluative_ne_conf _ _ _)
    | terminatedOn effDate errCode =>
      simp only []
      cases effDate.le eventDate with
      | true => simp [Verdict.mkViol]
      | false =>
        cases hpc : checkProceduralActDateConsistency eventDate inp.proceduralActOrOmissionDate with
        | some vErr => exact checkProceduralActDateConsistency_ne_conf _ _ _ hpc
        | none =>
          cases inp.criticalDate.le eventDate with
          | true =>
            simp only [↓reduceIte]
            cases inp.detachableProceduralClaim with
            | false => simp [Verdict.mkSat]
            | true =>
              simp only [↓reduceIte]
              cases inp.proceduralActOrOmissionDate with
              | none => simp [Verdict.mkSat]
              | some pDate =>
                by_cases hcr : inp.criticalDate.le pDate = true <;>
                by_cases heff : effDate.le pDate = true <;>
                simp [hcr, heff, Verdict.mkSat, Verdict.mkViol]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [dedupVerdict_status]
            apply verdict_or_ne_conf (requireEvaluative_ne_conf _ _ _)
            cases inp.detachableProceduralClaim with
            | false => simp [Verdict.mkViol]
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases isArt2Or3ArticleCode code with
              | false => simp [Verdict.mkViol]
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                apply verdict_or_ne_conf
                · cases withinSilihTenYearWindow eventDate inp.criticalDate with
                  | false => simp [Verdict.mkViol]
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Verdict.allOf]
                    exact verdict_and_ne_conf (evalReviewablePostCriticalAct_ne_conf _ _ _)
                      (verdict_and_ne_conf (requireEvaluative_ne_conf _ _ _) (requireEvaluative_ne_conf _ _ _))
                · cases r.silih with
                  | silihStrictTenYearGenuineConnection => simp [Verdict.mkViol]
                  | silihConventionValuesClause =>
                    cases conventionAdoptionDate.le eventDate with
                    | false => simp [Verdict.mkViol]
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      exact verdict_and_ne_conf (evalReviewablePostCriticalAct_ne_conf _ _ _)
                        (requireEvaluative_ne_conf _ _ _)

theorem evalRationeTemporis_monotone (r1 r2 : JurisdictionReading) (eventDate : SimpleDate)
    (inp : RationeTemporisInput) (code : String := "Art.2") (hle : r1.le r2 = true) :
    statusRank (evalRationeTemporis r1 eventDate inp code).status ≤
    statusRank (evalRationeTemporis r2 eventDate inp code).status := by
  rcases r1 with ⟨e1, a1, b1, s1⟩
  rcases r2 with ⟨e2, a2, b2, s2⟩
  simp only [JurisdictionReading.le, Bool.and_eq_true] at hle
  obtain ⟨_, hs⟩ := hle
  unfold evalRationeTemporis
  cases hdv : (!inp.criticalDate.isValid || !eventDate.isValid) with
  | true => exact Nat.le_refl _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hres : resolveArt58 inp.criticalDate inp.art58Cessation with
    | invalidDate errCode => exact Nat.le_refl _
    | activeParty =>
      simp only []
      cases hpc : checkProceduralActDateConsistency eventDate inp.proceduralActOrOmissionDate with
      | some vErr => exact Nat.le_refl _
      | none =>
        cases inp.criticalDate.le eventDate with
        | true => exact Nat.le_refl _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [dedupVerdict_status, dedupVerdict_status]
          cases inp.detachableProceduralClaim with
          | false => exact Nat.le_refl _
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases isArt2Or3ArticleCode code with
            | false => exact Nat.le_refl _
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              apply verdict_or_mono (Nat.le_refl _)
              apply verdict_or_mono (Nat.le_refl _)
              cases s1 <;> cases s2 <;>
                simp [SilihTemporalAxis.le, Verdict.mkViol, statusRank] at hs ⊢
    | terminatedOn effDate errCode =>
      simp only []
      cases effDate.le eventDate with
      | true => exact Nat.le_refl _
      | false =>
        cases hpc : checkProceduralActDateConsistency eventDate inp.proceduralActOrOmissionDate with
        | some vErr => exact Nat.le_refl _
        | none =>
          cases inp.criticalDate.le eventDate with
          | true => exact Nat.le_refl _
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [dedupVerdict_status, dedupVerdict_status]
            cases inp.detachableProceduralClaim with
            | false => exact Nat.le_refl _
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases isArt2Or3ArticleCode code with
              | false => exact Nat.le_refl _
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                apply verdict_or_mono (Nat.le_refl _)
                apply verdict_or_mono (Nat.le_refl _)
                cases s1 <;> cases s2 <;>
                  simp [SilihTemporalAxis.le, Verdict.mkViol, statusRank] at hs ⊢

theorem evalFullCompetence_no_conf (r : JurisdictionReading) (inp : CompetenceInput)
    (hcons : isContradictoryChaosAndControl inp.art1 = false) :
    (evalFullCompetence r inp).status ≠ .conf := by
  unfold evalFullCompetence
  rw [dedupVerdict_status]
  simp only [Verdict.allOf]
  exact verdict_and_ne_conf (evalArt32Referral_ne_conf _ _)
    (verdict_and_ne_conf (evalArt1Jurisdiction_no_conf _ _ _ _ _ hcons _)
      (verdict_and_ne_conf (evalRationePersonae_ne_conf _)
        (verdict_and_ne_conf (evalRationeTemporis_no_conf _ _ _ _)
          (evalRationeMateriae_ne_conf _ _))))

theorem evalFullCompetence_monotone (r1 r2 : JurisdictionReading) (inp : CompetenceInput)
    (hle : r1.le r2 = true) :
    statusRank (evalFullCompetence r1 inp).status ≤
    statusRank (evalFullCompetence r2 inp).status := by
  unfold evalFullCompetence
  rw [dedupVerdict_status, dedupVerdict_status]
  simp only [Verdict.allOf]
  apply verdict_and_mono (Nat.le_refl _)
  apply verdict_and_mono (evalArt1Jurisdiction_monotone r1 r2 inp.art1 inp.eventDate inp.referral.channel inp.rationeMateriae.invokedArticleCode hle inp.rationeMateriae.ancillaryUnderlyingArticleCode)
  apply verdict_and_mono (Nat.le_refl _)
  exact verdict_and_mono (evalRationeTemporis_monotone r1 r2 inp.eventDate inp.rationeTemporis inp.rationeMateriae.invokedArticleCode hle) (Nat.le_refl _)

theorem evalCompetenceWithBosphorusGate_no_conf (r : JurisdictionReading) (inp : CompetenceInput)
    (hcons : isContradictoryChaosAndControl inp.art1 = false) :
    (evalCompetenceWithBosphorusGate r inp).status ≠ .conf := by
  rw [evalCompetenceWithBosphorusGate, dedupVerdict_status]
  exact verdict_and_ne_conf (evalFullCompetence_no_conf r inp hcons)
    (evalBosphorusScrutiny_no_conf r inp.bosphorus)

theorem evalCompetenceWithBosphorusGate_monotone (r1 r2 : JurisdictionReading)
    (inp : CompetenceInput) (hle : r1.le r2 = true) :
    statusRank (evalCompetenceWithBosphorusGate r1 inp).status ≤
    statusRank (evalCompetenceWithBosphorusGate r2 inp).status := by
  rw [evalCompetenceWithBosphorusGate, evalCompetenceWithBosphorusGate,
      dedupVerdict_status, dedupVerdict_status]
  exact verdict_and_mono
    (evalFullCompetence_monotone r1 r2 inp hle)
    (evalBosphorusScrutiny_monotone r1 r2 inp.bosphorus hle)

theorem strictest_sat_implies_all_readings_sat (inp : CompetenceInput)
    (h : (evalCompetenceWithBosphorusGate r_strictest inp).status = .sat)
    (r : JurisdictionReading) :
    (evalCompetenceWithBosphorusGate r inp).status = .sat := by
  have hcons : isContradictoryChaosAndControl inp.art1 = false := by
    by_cases hc : isContradictoryChaosAndControl inp.art1 = true
    · exfalso
      have hloc : inp.art1.location = .extraterritorial := by
        simp only [isContradictoryChaosAndControl, Bool.and_eq_true, beq_iff_eq] at hc
        exact hc.1.1.1.1
      have hconf : (evalArt1Jurisdiction r_strictest inp.art1 inp.eventDate inp.referral.channel inp.rationeMateriae.invokedArticleCode inp.rationeMateriae.ancillaryUnderlyingArticleCode).status = .conf := by
        simp [evalArt1Jurisdiction, hloc, hc, Verdict.mkConf]
      have hfull : (evalFullCompetence r_strictest inp).status = .conf := by
        unfold evalFullCompetence evalRationeLoci
        rw [dedupVerdict_status]
        simp only [Verdict.allOf, verdict_and_status, hconf]
        cases (evalArt32Referral inp.referral inp.rationeMateriae).status <;>
        cases (evalRationePersonae inp.rationePersonae).status <;>
        cases (evalRationeTemporis r_strictest inp.eventDate inp.rationeTemporis inp.rationeMateriae.invokedArticleCode).status <;>
        cases (evalRationeMateriae inp.referral inp.rationeMateriae).status <;>
        rfl
      rw [evalCompetenceWithBosphorusGate, dedupVerdict_status, verdict_and_status, hfull] at h
      simp [StatusTag.and] at h
    · cases hb : isContradictoryChaosAndControl inp.art1 with
      | false => rfl
      | true => exact absurd hb hc
  have hmono := evalCompetenceWithBosphorusGate_monotone r_strictest r inp (reading_bounds r).1
  have hnc := evalCompetenceWithBosphorusGate_no_conf r inp hcons
  rw [h] at hmono
  cases hs : (evalCompetenceWithBosphorusGate r inp).status with
  | sat => rfl
  | viol => simp [hs, statusRank] at hmono
  | undet => simp [hs, statusRank] at hmono
  | conf => exact absurd hs hnc

theorem broadest_viol_implies_all_readings_viol (inp : CompetenceInput)
    (h : (evalCompetenceWithBosphorusGate r_broadest inp).status = .viol)
    (r : JurisdictionReading) :
    (evalCompetenceWithBosphorusGate r inp).status = .viol := by
  have hmono := evalCompetenceWithBosphorusGate_monotone r r_broadest inp (reading_bounds r).2
  rw [h] at hmono
  cases hs : (evalCompetenceWithBosphorusGate r inp).status with
  | viol => rfl
  | undet => simp [hs, statusRank] at hmono
  | sat => simp [hs, statusRank] at hmono
  | conf => simp [hs, statusRank] at hmono

/-! ### 12. Universal Doctrinal & Structural Theorems (Closing B1–B11) -/

/-- *Assanidze v. Georgia* [GC] territorial presumption: an act within recognized
    metropolitan territory satisfies Art. 1 jurisdiction across ALL 16 readings. -/
theorem territorial_presumption_always_sat (r : JurisdictionReading) (inp : Art1Input)
    (eventDate : SimpleDate) (ch : ReferralChannel) (code : String)
    (h : inp.location = .withinMetropolitanTerritory) :
    (evalArt1Jurisdiction r inp eventDate ch code).status = .sat := by
  simp [evalArt1Jurisdiction, h, Verdict.mkSat]

/-- *Ilascu and Others v. Moldova and Russia* [GC] §§ 312–335 (B7): loss of
    effective control over part of metropolitan territory does NOT negate Art. 1
    jurisdiction (`.sat` across ALL 16 readings); instead, reduced positive-obligation
    scope is flagged separately by `isRestrictedPositiveObligationScope` and
    `evalPositiveObligationScope`. -/
theorem ilascu_restricted_control_preserves_jurisdiction_with_reduced_scope
    (r : JurisdictionReading) (inp : Art1Input)
    (eventDate : SimpleDate) (ch : ReferralChannel) (code : String)
    (h : inp.location = .metropolitanTerritoryRestrictedControl) :
    (evalArt1Jurisdiction r inp eventDate ch code).status = .sat ∧
    isRestrictedPositiveObligationScope inp = true := by
  simp [evalArt1Jurisdiction, isRestrictedPositiveObligationScope, h, Verdict.mkSat]

/-- Art. 56 § 1 lex specialis (*Quark Fishing* / *Chagos Islanders*, B1): an overseas
    territory without an Art. 56 declaration is outside Art. 1 jurisdiction across
    ALL 16 readings regardless of factual control flags. -/
theorem art56_without_declaration_always_viol (r : JurisdictionReading) (inp : Art1Input)
    (eventDate : SimpleDate) (ch : ReferralChannel) (code : String)
    (hloc : inp.location = .overseasArt56Territory)
    (hdecl : inp.art56.declarationMade = .no)
    (anc : Option String := none) :
    (evalArt1Jurisdiction r inp eventDate ch code anc).status = .viol := by
  have hterr : ∀ inst, (evalArt56TerritorialExtension inp.art56 eventDate inst).status = .viol := by
    intro inst
    unfold evalArt56TerritorialExtension
    cases eventDate.isValid with
    | false => simp [Verdict.mkViol]
    | true =>
      cases instrumentHasTerritorialExtensionClause inst with
      | false => simp [Verdict.mkViol]
      | true => simp [hdecl, Verdict.mkViol]
  have hforArt : (evalArt56TerritorialForArticles inp.art56 eventDate code anc).status = .viol := by
    unfold evalArt56TerritorialForArticles
    cases lookupArticle code with
    | none => simp [Verdict.mkViol]
    | some art =>
      dsimp only
      split
      · cases anc with
        | none => exact hterr art.instrument
        | some uCode =>
          dsimp only
          cases lookupArticle uCode with
          | none =>
            dsimp only
            rw [dedupVerdict_status, verdict_and_status, hterr art.instrument]
            exact statusTag_and_viol_left (by simp [Verdict.mkViol])
          | some uArt =>
            dsimp only
            rw [dedupVerdict_status, verdict_and_status, hterr art.instrument]
            exact statusTag_and_viol_left (evalArt56TerritorialExtension_ne_conf _ _ _)
      · exact hterr art.instrument
  unfold evalArt1Jurisdiction evalArt56ExtensionForArticles
  simp only [hloc]
  rw [dedupVerdict_status, verdict_and_status, hforArt]
  exact statusTag_and_viol_left (evalArt56IndividualPetitionDeclaration_ne_conf inp.art56 ch)

/-- Art. 56 § 1 instrument-specific extension (*Quark Fishing*, B1): even when
    the Convention IS extended to an overseas territory, invoking a Protocol NOT in
    `extendedInstruments` fails Art. 56 § 1 territorial extension! -/
theorem art56_unextended_instrument_viol (inp : Art56Input) (eventDate : SimpleDate)
    (inst : Instrument)
    (hvalid : eventDate.isValid = true)
    (hdecl : inp.declarationMade = .yes)
    (hnotExt : inp.extendedInstruments.contains inst = false) :
    (evalArt56TerritorialExtension inp eventDate inst).status = .viol := by
  unfold evalArt56TerritorialExtension
  cases instrumentHasTerritorialExtensionClause inst with
  | false => simp [hvalid, Verdict.mkViol]
  | true =>
    simp only [hvalid, hdecl, hnotExt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [dedupVerdict_status]
    simp only [Verdict.allOf, verdict_and_status, Verdict.mkViol]
    have hnc : (Verdict.and
        (match inp.declarationReceiptDate with
         | none => Verdict.mkMissing "art56_2:declaration_receipt_date"
         | some recDate =>
           if (!recDate.isValid) = true then Verdict.mkViol "art56_2:invalid_receipt_date"
           else if (territorialExtensionEffectiveDate inst recDate).le eventDate = true then Verdict.mkSat
           else Verdict.mkViol "art56_2:before_instrument_territorial_effective_date")
        (match inp.denouncedEffectiveBeforeEvent with
         | .no => Verdict.mkSat
         | .yes => Verdict.mkViol "art58_4:art56_territory_denounced"
         | .unknown => Verdict.mkMissing "art58_4:art56_denunciation_fact")).status ≠ .conf := by
      apply verdict_and_ne_conf
      · split
        · simp [Verdict.mkMissing, Verdict.mkUndet]
        · split
          · simp [Verdict.mkViol]
          · split <;> simp [Verdict.mkSat, Verdict.mkViol]
      · cases inp.denouncedEffectiveBeforeEvent <;>
          simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]
    exact statusTag_and_viol_left hnc

/-- Art. 56 § 4 distinct from Art. 56 § 1 (B1): an Art. 34 individual application
    requires a separate Art. 56 § 4 declaration, whereas an Art. 33 inter-State
    application does not. -/
theorem art56_para4_required_for_art34_not_art33 (inp : Art56Input)
    (hp4 : inp.art34CompetenceDeclared = .no) :
    (evalArt56IndividualPetitionDeclaration inp .individualArt34).status = .viol ∧
    (evalArt56IndividualPetitionDeclaration inp .interStateArt33).status = .sat := by
  simp [evalArt56IndividualPetitionDeclaration, hp4, Verdict.requireFact, Verdict.mkViol, Verdict.mkSat]

/-- Diplomatic/consular agents (*Guide Art. 1* §§ 85–90, *M.N. v. Belgium* [GC], B7):
    mere diplomatic presence without authority and control is `.viol`; actual
    authority and control satisfies Art. 1 across ALL 16 readings. -/
theorem diplomatic_presence_alone_insufficient_viol (inp : Art1Input)
    (hpres : inp.diplomaticOrConsularPresence = .yes)
    (hnoCtrl : inp.diplomaticOrConsularAuthorityAndControl = .no) :
    (evalDiplomaticAuthorityAndControl inp).status = .viol := by
  simp [evalDiplomaticAuthorityAndControl, hpres, hnoCtrl, Verdict.mkViol]

theorem diplomatic_authority_and_control_always_sat (r : JurisdictionReading) (inp : Art1Input)
    (eventDate : SimpleDate) (ch : ReferralChannel) (code : String)
    (hloc : inp.location = .extraterritorial)
    (hcons : isContradictoryChaosAndControl inp = false)
    (hpres : inp.diplomaticOrConsularPresence = .yes)
    (hctrl : inp.diplomaticOrConsularAuthorityAndControl = .yes) :
    (evalArt1Jurisdiction r inp eventDate ch code).status = .sat := by
  have hnc := evalArt1Jurisdiction_no_conf r inp eventDate ch code hcons
  unfold evalArt1Jurisdiction at hnc ⊢
  simp only [hloc, hcons, Bool.false_eq_true, ↓reduceIte] at hnc ⊢
  rw [dedupVerdict_status] at hnc ⊢
  simp only [Verdict.anyOf, evalDiplomaticAuthorityAndControl, hpres, hctrl, Verdict.mkSat] at hnc ⊢
  rw [verdict_or_status] at hnc ⊢
  exact statusTag_or_sat_of_ne_conf hnc

/-- Single-prong *Guzelyurtlu* [GC] § 188 theorem (B4 & B11): in an ordinary
    Art. 2/3 procedural complaint, opening a domestic criminal investigation ALONE
    (even with `guzelyurtluSpecialFeatures = .no`) establishes Art. 1 jurisdiction
    under `alSkeiniFunctional`. -/
theorem guzelyurtlu_domestic_investigation_alone_sat (r : JurisdictionReading) (inp : Art1Input)
    (eventDate : SimpleDate) (ch : ReferralChannel)
    (hext : r.extraterritorial = .alSkeiniFunctional)
    (hloc : inp.location = .extraterritorial)
    (hcons : isContradictoryChaosAndControl inp = false)
    (hclaim : inp.art2Or3ProceduralClaim = true)
    (hnotHanan : inp.isHananUnMandatedArmedConflictOutsideEspace = false)
    (hdom : inp.domesticInvestigationOpened = .yes)
    (hnoSpec : inp.guzelyurtluSpecialFeatures = .no) :
    (evalArt1Jurisdiction r inp eventDate ch "Art.2").status = .sat := by
  have hnc := evalArt1Jurisdiction_no_conf r inp eventDate ch "Art.2" hcons
  unfold evalArt1Jurisdiction at hnc ⊢
  simp only [hloc, hcons, hext, Bool.false_eq_true, ↓reduceIte] at hnc ⊢
  rw [dedupVerdict_status] at hnc ⊢
  simp only [Verdict.anyOf] at hnc ⊢
  have hproc : (evalGuzelyurtluProceduralLink inp "Art.2").status = .sat := by
    simp [evalGuzelyurtluProceduralLink, isArt2Or3ArticleCode, hclaim, hnotHanan, hdom, hnoSpec,
          Verdict.requireFact, Verdict.requireEvaluative, Verdict.mkSat, Verdict.mkViol,
          Verdict.or, dedupVerdict_status]
  rw [verdict_or_status, verdict_or_status, verdict_or_status, hproc] at hnc ⊢
  exact statusTag_or_sat_third_of_ne_conf hnc

/-- Single-prong *Guzelyurtlu* [GC] § 190 theorem (B4 & B11): in an ordinary
    Art. 2/3 procedural complaint, special features ALONE (even without an opened
    domestic investigation) establish Art. 1 jurisdiction under `alSkeiniFunctional`. -/
theorem guzelyurtlu_special_features_alone_sat (r : JurisdictionReading) (inp : Art1Input)
    (eventDate : SimpleDate) (ch : ReferralChannel)
    (hext : r.extraterritorial = .alSkeiniFunctional)
    (hloc : inp.location = .extraterritorial)
    (hcons : isContradictoryChaosAndControl inp = false)
    (hclaim : inp.art2Or3ProceduralClaim = true)
    (hnotHanan : inp.isHananUnMandatedArmedConflictOutsideEspace = false)
    (hnoDom : inp.domesticInvestigationOpened = .no)
    (hspec : inp.guzelyurtluSpecialFeatures = .yes) :
    (evalArt1Jurisdiction r inp eventDate ch "Art.2").status = .sat := by
  have hnc := evalArt1Jurisdiction_no_conf r inp eventDate ch "Art.2" hcons
  unfold evalArt1Jurisdiction at hnc ⊢
  simp only [hloc, hcons, hext, Bool.false_eq_true, ↓reduceIte] at hnc ⊢
  rw [dedupVerdict_status] at hnc ⊢
  simp only [Verdict.anyOf] at hnc ⊢
  have hproc : (evalGuzelyurtluProceduralLink inp "Art.2").status = .sat := by
    simp [evalGuzelyurtluProceduralLink, isArt2Or3ArticleCode, hclaim, hnotHanan, hnoDom, hspec,
          Verdict.requireFact, Verdict.requireEvaluative, Verdict.mkSat, Verdict.mkViol,
          Verdict.or, dedupVerdict_status]
  rw [verdict_or_status, verdict_or_status, verdict_or_status, hproc] at hnc ⊢
  exact statusTag_or_sat_third_of_ne_conf hnc

/-- *Hanan v. Germany* [GC] §§ 135–142 (B4 & B11): in extraterritorial UN-mandated
    armed-conflict operations outside *espace juridique*, opening a domestic
    investigation ALONE is NOT sufficient — special features MUST be established! -/
theorem hanan_domestic_investigation_alone_insufficient_viol (inp : Art1Input)
    (hclaim : inp.art2Or3ProceduralClaim = true)
    (hhanan : inp.isHananUnMandatedArmedConflictOutsideEspace = true)
    (_hdom : inp.domesticInvestigationOpened = .yes)
    (hnoSpec : inp.guzelyurtluSpecialFeatures = .no) :
    (evalGuzelyurtluProceduralLink inp "Art.2").status = .viol := by
  simp [evalGuzelyurtluProceduralLink, isArt2Or3ArticleCode, hclaim, hhanan, hnoSpec,
        Verdict.requireEvaluative, Verdict.mkViol]

/-- *Guzelyurtlu*/*Hanan* scoping (B4): a procedural investigative link can NEVER
    establish jurisdiction for an unrelated Art. 5 detention claim! -/
theorem guzelyurtlu_procedural_link_never_establishes_art5_jurisdiction (inp : Art1Input) :
    (evalGuzelyurtluProceduralLink inp "Art.5").status = .viol := by
  unfold evalGuzelyurtluProceduralLink
  cases inp.art2Or3ProceduralClaim <;> simp [isArt2Or3ArticleCode, Verdict.mkViol]

/-- *Georgia v. Russia (II)* [GC] exclusion (B8): under `activeHostilitiesExcluded`,
    non-custodial combat operations during active hostilities chaos without
    confirmed effective control (and without diplomatic or procedural link) yield
    `.viol` and NEVER `.sat`. -/
theorem active_hostilities_excluded_noncustodial_viol (r : JurisdictionReading) (inp : Art1Input)
    (eventDate : SimpleDate) (ch : ReferralChannel) (code : String)
    (hax : r.activeHostilities = .activeHostilitiesExcluded)
    (hloc : inp.location = .extraterritorial)
    (hchaos : inp.activeHostilitiesContextOfChaos = true)
    (hcombat : inp.actIsCombatHostilities = true)
    (hnoEca : inp.effectiveControlOverArea ≠ .yes)
    (hdip : inp.diplomaticOrConsularPresence = .no)
    (hcust : inp.physicalCustodyDetention = .no)
    (hproc : inp.art2Or3ProceduralClaim = false) :
    (evalArt1Jurisdiction r inp eventDate ch code).status = .viol := by
  have hcons : isContradictoryChaosAndControl inp = false := by
    cases heca : inp.effectiveControlOverArea with
    | yes => exact absurd heca hnoEca
    | no => simp [isContradictoryChaosAndControl, heca]
    | unknown => simp [isContradictoryChaosAndControl, heca]
  unfold evalArt1Jurisdiction evalDiplomaticAuthorityAndControl evalGuzelyurtluProceduralLink
  cases heca : inp.effectiveControlOverArea with
  | yes => exact absurd heca hnoEca
  | no =>
    cases r.extraterritorial <;>
      simp [hax, hloc, hcons, hchaos, hcombat, hdip, hcust, hproc,
            Verdict.anyOf, Verdict.requireFact, Verdict.mkViol, Verdict.or, dedupVerdict_status]
  | unknown =>
    cases r.extraterritorial <;>
      simp [hax, hloc, hcons, hchaos, hcombat, hdip, hcust, hproc,
            Verdict.anyOf, Verdict.requireFact, Verdict.mkViol, Verdict.or, dedupVerdict_status]

/-- *Ukraine and the Netherlands v. Russia* [GC] (9 July 2025, B8): pre-existing or
    continuing effective control over an area is NOT displaced by active combat
    hostilities, AND contradictory chaos + confirmed ECA without pre-existing control
    is flagged as `.conf` rather than silently overridden! -/
theorem ukraine_preexisting_control_survives_hostilities_and_contradiction_is_conf
    (r : JurisdictionReading) (inp : Art1Input)
    (eventDate : SimpleDate) (ch : ReferralChannel) (code : String)
    (hloc : inp.location = .extraterritorial)
    (hext : r.extraterritorial = .alSkeiniFunctional)
    (hchaos : inp.activeHostilitiesContextOfChaos = true)
    (hcombat : inp.actIsCombatHostilities = true)
    (heca : inp.effectiveControlOverArea = .yes) :
    (inp.preExistingOrContinuingEffectiveControl = .yes →
      (evalArt1Jurisdiction r inp eventDate ch code).status = .sat) ∧
    (inp.preExistingOrContinuingEffectiveControl = .no →
      (evalArt1Jurisdiction r inp eventDate ch code).status = .conf) := by
  constructor
  · intro hpre
    have hcons : isContradictoryChaosAndControl inp = false := by
      simp [isContradictoryChaosAndControl, hpre]
    have hnc := evalArt1Jurisdiction_no_conf r inp eventDate ch code hcons
    unfold evalArt1Jurisdiction at hnc ⊢
    simp only [hloc, hcons, hext, hchaos, hcombat, heca, hpre, Bool.false_eq_true, ↓reduceIte] at hnc ⊢
    rw [dedupVerdict_status] at hnc ⊢
    simp only [Verdict.anyOf] at hnc ⊢
    have hEcaSat : (if (true && true && (r.activeHostilities == ActiveHostilitiesAxis.activeHostilitiesExcluded)) = true then
        Verdict.requireEvaluative TriBool.yes "art1:no_effective_control_over_area" .effectiveControlFactualThreshold
      else
        Verdict.requireEvaluative TriBool.yes "art1:no_effective_control_over_area" .effectiveControlFactualThreshold).status = .sat := by
      cases r.activeHostilities <;> simp [Verdict.requireEvaluative, Verdict.mkSat]
    rw [verdict_or_status, verdict_or_status, verdict_or_status, verdict_or_status, hEcaSat] at hnc ⊢
    exact statusTag_or_sat_fourth_of_ne_conf hnc
  · intro hnoPre
    have hcon : isContradictoryChaosAndControl inp = true := by
      simp [isContradictoryChaosAndControl, hloc, hchaos, hcombat, heca, hnoPre]
    simp [evalArt1Jurisdiction, hloc, hcon, Verdict.mkConf]

/-- *Georgia v. Russia (II)* [GC] §§ 238–239 / *Hassan* [GC]: physical detention
    and custody abroad STILL establish Art. 1 jurisdiction even during active
    hostilities under `alSkeiniFunctional`. -/
theorem active_hostilities_physical_custody_still_sat (r : JurisdictionReading) (inp : Art1Input)
    (eventDate : SimpleDate) (ch : ReferralChannel) (code : String)
    (hext : r.extraterritorial = .alSkeiniFunctional)
    (hloc : inp.location = .extraterritorial)
    (hcons : isContradictoryChaosAndControl inp = false)
    (hcust : inp.physicalCustodyDetention = .yes) :
    (evalArt1Jurisdiction r inp eventDate ch code).status = .sat := by
  have hnc := evalArt1Jurisdiction_no_conf r inp eventDate ch code hcons
  unfold evalArt1Jurisdiction at hnc ⊢
  simp only [hloc, hcons, hext, hcust, Bool.false_eq_true, ↓reduceIte] at hnc ⊢
  rw [dedupVerdict_status] at hnc ⊢
  simp only [Verdict.anyOf, Verdict.requireFact, Verdict.mkSat] at hnc ⊢
  rw [verdict_or_status, verdict_or_status] at hnc ⊢
  exact statusTag_or_sat_mid_of_ne_conf hnc

/-- Open-texture non-coercion for `effectiveControlFactualThreshold`. -/
theorem eca_unknown_yields_openTexture_never_coerced (r : JurisdictionReading) (inp : Art1Input)
    (eventDate : SimpleDate) (ch : ReferralChannel) (code : String)
    (hext : r.extraterritorial = .alSkeiniFunctional)
    (hloc : inp.location = .extraterritorial)
    (hnoBar : (inp.activeHostilitiesContextOfChaos && inp.actIsCombatHostilities &&
               (r.activeHostilities == .activeHostilitiesExcluded)) = false)
    (hdip : inp.diplomaticOrConsularPresence = .no)
    (hcust : inp.physicalCustodyDetention = .no)
    (hproc : inp.art2Or3ProceduralClaim = false)
    (hpub : inp.exerciseOfPublicPowers = .no)
    (hother : inp.otherPhysicalPowerAndControl = .no)
    (heca : inp.effectiveControlOverArea = .unknown) :
    (evalArt1Jurisdiction r inp eventDate ch code).status = .undet ∧
    (evalArt1Jurisdiction r inp eventDate ch code).hasOpenTexture = true ∧
    (evalArt1Jurisdiction r inp eventDate ch code).hasMissingFact = false := by
  have hcons : isContradictoryChaosAndControl inp = false := by
    simp [isContradictoryChaosAndControl, heca]
  unfold evalArt1Jurisdiction evalDiplomaticAuthorityAndControl evalGuzelyurtluProceduralLink
  simp [hext, hloc, hcons, hnoBar, hdip, hcust, hproc, hpub, hother, heca,
        Verdict.anyOf, Verdict.requireFact, Verdict.requireEvaluative,
        Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.or,
        dedupVerdict, dedupList, dedupListAux, Verdict.hasOpenTexture, Verdict.hasMissingFact]

/-- Non-Contracting Party at the time of the facts is always inadmissible *ratione personae*. -/
theorem non_contracting_party_always_viol_ratione_personae (inp : RationePersonaeInput)
    (h : inp.respondentWasContractingPartyAtTimeOfFacts = .no) :
    (evalRationePersonae inp).status = .viol := by
  unfold evalRationePersonae
  rw [dedupVerdict_status]
  simp only [h, Verdict.requireFact, Verdict.mkViol]
  rw [verdict_and_status]
  apply statusTag_and_viol_left
  cases inp.attribution with
  | stateOrganOrAgent => simp [Verdict.mkSat]
  | stateImplementingIoObligation => simp [Verdict.mkSat]
  | privateActor link => exact requireFact_ne_conf _ _ _
  | ioOrUnMission ioUlt stateCtrl =>
    cases stateCtrl with
    | yes => simp [Verdict.mkSat]
    | unknown => simp [Verdict.mkOpenTexture, Verdict.mkUndet]
    | no => cases ioUlt <;> simp

/-- *Behrami and Saramati* [GC] vs *Al-Jedda* [GC] attribution theorems. -/
theorem behrami_io_ultimate_authority_no_state_control_viol (inp : RationePersonaeInput)
    (hparty : inp.respondentWasContractingPartyAtTimeOfFacts = .yes)
    (hattrib : inp.attribution = .ioOrUnMission .yes .no) :
    (evalRationePersonae inp).status = .viol := by
  simp [evalRationePersonae, hparty, hattrib, Verdict.requireFact,
        Verdict.mkSat, Verdict.mkViol, Verdict.and, StatusTag.and, dedupVerdict_status]

theorem al_jedda_state_effective_control_sat (inp : RationePersonaeInput) (ioUlt : TriBool)
    (hparty : inp.respondentWasContractingPartyAtTimeOfFacts = .yes)
    (hattrib : inp.attribution = .ioOrUnMission ioUlt .yes) :
    (evalRationePersonae inp).status = .sat := by
  simp [evalRationePersonae, hparty, hattrib, Verdict.requireFact,
        Verdict.mkSat, Verdict.and, StatusTag.and, dedupVerdict_status]

/-- *M.S.S.* / *Michaud*: State discretion removes *Bosphorus* presumption under ALL 16 readings. -/
theorem bosphorus_state_discretion_removes_presumption (r : JurisdictionReading)
    (inp : BosphorusInput) (hdisc : inp.stateHadDiscretion = .yes) :
    (evalBosphorusScrutiny r inp).status = .sat := by
  unfold evalBosphorusScrutiny
  cases inp.strictIoMembershipObligation <;> simp [hdisc, Verdict.mkSat]

/-- *Michaud v. France* / *Avotins v. Latvia* [GC] (B6 & R2-4): if the IO's
    supervisory machinery was NOT fully deployed, the *Bosphorus* presumption
    does NOT apply under ANY of the 16 readings (full scrutiny `.sat`),
    universally for ALL `stateHadDiscretion` values including `.unknown`! -/
theorem michaud_undeployed_supervisory_machinery_removes_presumption
    (r : JurisdictionReading) (inp : BosphorusInput)
    (hnoDep : inp.ioSupervisoryMachineryFullyDeployed = .no) :
    (evalBosphorusScrutiny r inp).status = .sat := by
  unfold evalBosphorusScrutiny
  cases inp.strictIoMembershipObligation <;>
  cases inp.stateHadDiscretion <;>
  simp [hnoDep, Verdict.mkSat]

/-- *Bosphorus* manifest-deficiency short-circuit (B6 & R2-4): under the canonical
    reading, `manifestDeficiency = .yes` yields `.sat` (full scrutiny) EVEN WHEN
    `stateHadDiscretion`, `ioSupervisoryMachineryFullyDeployed`, or
    `ioEquivalentProtection` is `.unknown`! -/
theorem bosphorus_manifest_deficiency_short_circuits_unknown_equivalence
    (r : JurisdictionReading) (inp : BosphorusInput)
    (hax : r.bosphorus = .bosphorusRebuttedOnManifestDeficiency)
    (hman : inp.manifestDeficiency = .yes) :
    (evalBosphorusScrutiny r inp).status = .sat := by
  unfold evalBosphorusScrutiny
  cases inp.strictIoMembershipObligation <;>
  cases inp.stateHadDiscretion <;>
  cases inp.ioSupervisoryMachineryFullyDeployed <;>
  cases inp.ioEquivalentProtection <;>
  simp [hax, hman, Verdict.mkSat]

/-- Open-texture non-coercion for both `bosphorus_manifest_deficiency` and
    `bosphorus_equivalent_protection` (B10). -/
theorem bosphorus_unknown_manifest_deficiency_yields_openTexture
    (r : JurisdictionReading) (inp : BosphorusInput)
    (hax : r.bosphorus = .bosphorusRebuttedOnManifestDeficiency)
    (hio : inp.strictIoMembershipObligation = true)
    (hdisc : inp.stateHadDiscretion = .no)
    (hdep : inp.ioSupervisoryMachineryFullyDeployed = .yes)
    (heq : inp.ioEquivalentProtection = .yes)
    (hman : inp.manifestDeficiency = .unknown) :
    (evalBosphorusScrutiny r inp).status = .undet ∧
    (evalBosphorusScrutiny r inp).hasOpenTexture = true ∧
    (evalBosphorusScrutiny r inp).hasMissingFact = false := by
  simp [evalBosphorusScrutiny, hax, hio, hdisc, hdep, heq, hman,
        Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.hasOpenTexture, Verdict.hasMissingFact]

theorem bosphorus_unknown_equivalent_protection_yields_openTexture
    (r : JurisdictionReading) (inp : BosphorusInput)
    (hio : inp.strictIoMembershipObligation = true)
    (hdisc : inp.stateHadDiscretion = .no)
    (hdep : inp.ioSupervisoryMachineryFullyDeployed = .yes)
    (heq : inp.ioEquivalentProtection = .unknown)
    (hman : inp.manifestDeficiency = .no) :
    (evalBosphorusScrutiny r inp).status = .undet ∧
    (evalBosphorusScrutiny r inp).hasOpenTexture = true ∧
    (evalBosphorusScrutiny r inp).hasMissingFact = false := by
  cases hax : r.bosphorus <;>
    simp [evalBosphorusScrutiny, hax, hio, hdisc, hdep, heq, hman,
          Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.hasOpenTexture, Verdict.hasMissingFact]

/-- Direct bridge between Dung grounded argumentation semantics and
    `evalBosphorusScrutiny r_strasbourg` (B11): whenever all factual/evaluative
    inputs are determinate (`.yes`/`.no`), `"full_convention_scrutiny"` is
    `.accepted` in the Dung grounded extension IF AND ONLY IF
    `(evalBosphorusScrutiny r_strasbourg inp).status = .sat`! -/
theorem bosphorus_dung_grounded_matches_evalBosphorusScrutiny (inp : BosphorusInput)
    (hd : inp.stateHadDiscretion ≠ .unknown)
    (hdep : inp.ioSupervisoryMachineryFullyDeployed ≠ .unknown)
    (heq : inp.ioEquivalentProtection ≠ .unknown)
    (hman : inp.manifestDeficiency ≠ .unknown) :
    (evalBosphorusDungGrounded inp = .accepted ↔
      (evalBosphorusScrutiny r_strasbourg inp).status = .sat) ∧
    (evalBosphorusDungGrounded inp = .defeated ↔
      (evalBosphorusScrutiny r_strasbourg inp).status = .viol) := by
  cases hs : inp.strictIoMembershipObligation <;>
  cases h1 : inp.stateHadDiscretion <;>
  cases h2 : inp.ioSupervisoryMachineryFullyDeployed <;>
  cases h3 : inp.ioEquivalentProtection <;>
  cases h4 : inp.manifestDeficiency <;>
  first
  | exact absurd h1 hd
  | exact absurd h2 hdep
  | exact absurd h3 heq
  | exact absurd h4 hman
  | (simp only [evalBosphorusDungGrounded, bosphorusDungEdges, evalBosphorusScrutiny,
                r_strasbourg, hs, h1, h2, h3, h4]; decide)

/-- Art. 58 § 1 premature denunciation notice (<5 years from ratification) has NO
    legal effect inside `evalRationeTemporis` (B5 & B11)! -/
theorem art58_premature_notice_has_no_legal_effect (r : JurisdictionReading)
    (eventDate noticeDate : SimpleDate) (inp : RationeTemporisInput)
    (hcv : inp.criticalDate.isValid = true)
    (hev : eventDate.isValid = true)
    (hnv : noticeDate.isValid = true)
    (hcess : inp.art58Cessation = .voluntaryDenunciation noticeDate)
    (hpremature : art58WaitingPeriodMet inp.criticalDate noticeDate = false)
    (hpostCrit : inp.criticalDate.le eventDate = true)
    (hnoProcDate : inp.proceduralActOrOmissionDate = none) :
    (evalRationeTemporis r eventDate inp).status = .sat := by
  unfold evalRationeTemporis resolveArt58 checkProceduralActDateConsistency
  cases inp.detachableProceduralClaim <;>
    simp [hcv, hev, hnv, hcess, hpremature, hpostCrit, hnoProcDate, Verdict.mkSat]

/-- Calendar validation inside `evalRationeTemporis` (B5): invalid dates such as
    `2022-02-31` are rejected across ALL 16 readings. -/
theorem ratione_temporis_rejects_invalid_calendar_date (r : JurisdictionReading)
    (eventDate : SimpleDate) (inp : RationeTemporisInput)
    (hinv : eventDate.isValid = false) :
    (evalRationeTemporis r eventDate inp).status = .viol := by
  simp [evalRationeTemporis, hinv, Verdict.mkViol]

/-- Art. 58 § 3 cessation of Council of Europe membership cutoff (B5): events on
    or after `cessationDate.addMonths 6` are outside *ratione temporis* across ALL
    16 readings. -/
theorem art58_3_post_coe_cessation_always_viol (r : JurisdictionReading)
    (eventDate cessationDate : SimpleDate) (inp : RationeTemporisInput)
    (hcv : inp.criticalDate.isValid = true)
    (hev : eventDate.isValid = true)
    (hcsv : cessationDate.isValid = true)
    (horder : inp.criticalDate.le cessationDate = true)
    (hcess : inp.art58Cessation = .coeMembershipCessation cessationDate)
    (hpost : (art58EffectiveDate cessationDate).le eventDate = true) :
    (evalRationeTemporis r eventDate inp).status = .viol := by
  simp [evalRationeTemporis, resolveArt58, hcv, hev, hcsv, horder, hcess, hpost, Verdict.mkViol]

/-- *Blecic v. Croatia* [GC] §§ 77–86 (B11): an instantaneous pre-ratification act
    does NOT become a continuing violation via unsuccessful post-critical domestic
    remedies; `evalRationeTemporis` returns `.viol` across ALL 16 readings regardless
    of `unsuccessfulPostCriticalRemedies` (provided no inconsistent procedural act
    date preceding `eventDate` was supplied). -/
theorem blecic_instantaneous_pre_ratification_act_not_continuing_viol
    (r : JurisdictionReading) (eventDate : SimpleDate) (inp : RationeTemporisInput)
    (hpreCrit : inp.criticalDate.le eventDate = false)
    (hnoCont : inp.continuingViolationAfterCriticalDate = .no)
    (hnoDet : inp.detachableProceduralClaim = false)
    (hnoDate : inp.proceduralActOrOmissionDate = none) :
    (evalRationeTemporis r eventDate inp).status = .viol := by
  unfold evalRationeTemporis checkProceduralActDateConsistency
  cases hdv : (!inp.criticalDate.isValid || !eventDate.isValid) with
  | true => simp [Verdict.mkViol]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases resolveArt58 inp.criticalDate inp.art58Cessation with
    | invalidDate _ => simp [Verdict.mkViol]
    | activeParty =>
      simp [hnoDate, hpreCrit, hnoCont, hnoDet, Verdict.requireEvaluative, Verdict.mkViol,
            Verdict.or, dedupVerdict_status]
    | terminatedOn effDate _ =>
      simp only []
      cases effDate.le eventDate with
      | true => simp [Verdict.mkViol]
      | false =>
        simp [hnoDate, hpreCrit, hnoCont, hnoDet, Verdict.requireEvaluative, Verdict.mkViol,
              Verdict.or, dedupVerdict_status]

/-- *Janowiec* [GC] § 151 floor + B9 post-critical act requirement: even for a
    post-1950 atrocity negating Convention foundations, without a reviewable
    post-critical procedural act/omission the Convention-values clause CANNOT
    establish *ratione temporis* competence! -/
theorem convention_values_without_post_critical_act_always_viol
    (r : JurisdictionReading) (eventDate : SimpleDate) (inp : RationeTemporisInput)
    (code : String := "Art.2")
    (hpreCrit : inp.criticalDate.le eventDate = false)
    (hnoCont : inp.continuingViolationAfterCriticalDate = .no)
    (hnoDate : inp.proceduralActOrOmissionDate = none)
    (hnoAct : inp.reviewablePostCriticalProceduralAct = .no) :
    (evalRationeTemporis r eventDate inp code).status = .viol := by
  unfold evalRationeTemporis checkProceduralActDateConsistency
  cases hdv : (!inp.criticalDate.isValid || !eventDate.isValid) with
  | true => simp [Verdict.mkViol]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases resolveArt58 inp.criticalDate inp.art58Cessation with
    | invalidDate _ => simp [Verdict.mkViol]
    | activeParty =>
      simp only [hnoDate, Bool.false_eq_true, ↓reduceIte, hpreCrit]
      rw [dedupVerdict_status]
      cases inp.detachableProceduralClaim with
      | false =>
        simp [hnoCont, Verdict.requireEvaluative, Verdict.mkViol, Verdict.or]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases isArt2Or3ArticleCode code with
        | false =>
          simp [hnoCont, Verdict.requireEvaluative, Verdict.mkViol, Verdict.or]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hpa : evalReviewablePostCriticalAct eventDate inp none =
              Verdict.mkViol "ratione_temporis:no_reviewable_post_critical_procedural_act" := by
            simp [evalReviewablePostCriticalAct, hnoDate, hnoAct, Verdict.requireFact]
          rw [hpa]
          cases withinSilihTenYearWindow eventDate inp.criticalDate <;>
          cases inp.significantProceduralActsPostCritical <;>
          cases inp.genuineConnectionEvaluative <;>
          cases r.silih <;>
          cases conventionAdoptionDate.le eventDate <;>
          cases inp.negatesConventionFoundations <;>
          simp [hnoCont, Verdict.allOf, Verdict.requireEvaluative, Verdict.mkSat, Verdict.mkViol,
                Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.and, Verdict.or, StatusTag.and]
    | terminatedOn effDate _ =>
      simp only []
      cases effDate.le eventDate with
      | true => simp [Verdict.mkViol]
      | false =>
        simp only [hnoDate, Bool.false_eq_true, ↓reduceIte, hpreCrit]
        rw [dedupVerdict_status]
        cases inp.detachableProceduralClaim with
        | false =>
          simp [hnoCont, Verdict.requireEvaluative, Verdict.mkViol, Verdict.or]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases isArt2Or3ArticleCode code with
          | false =>
            simp [hnoCont, Verdict.requireEvaluative, Verdict.mkViol, Verdict.or]
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hpa : evalReviewablePostCriticalAct eventDate inp (some effDate) =
                Verdict.mkViol "ratione_temporis:no_reviewable_post_critical_procedural_act" := by
              simp [evalReviewablePostCriticalAct, hnoDate, hnoAct, Verdict.requireFact]
            rw [hpa]
            cases withinSilihTenYearWindow eventDate inp.criticalDate <;>
            cases inp.significantProceduralActsPostCritical <;>
            cases inp.genuineConnectionEvaluative <;>
            cases r.silih <;>
            cases conventionAdoptionDate.le eventDate <;>
            cases inp.negatesConventionFoundations <;>
            simp [hnoCont, Verdict.allOf, Verdict.requireEvaluative, Verdict.mkSat, Verdict.mkViol,
                  Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.and, Verdict.or, StatusTag.and]

/-- Open-texture non-coercion for `silih_genuine_connection` (B10). -/
theorem silih_unknown_genuine_connection_yields_openTexture (r : JurisdictionReading)
    (eventDate : SimpleDate) (inp : RationeTemporisInput)
    (hcv : inp.criticalDate.isValid = true)
    (hev : eventDate.isValid = true)
    (hnoDen : inp.art58Cessation = .none)
    (hpreCrit : inp.criticalDate.le eventDate = false)
    (hnoCont : inp.continuingViolationAfterCriticalDate = .no)
    (hdet : inp.detachableProceduralClaim = true)
    (hnoDate : inp.proceduralActOrOmissionDate = none)
    (hact : inp.reviewablePostCriticalProceduralAct = .yes)
    (hinWin : withinSilihTenYearWindow eventDate inp.criticalDate = true)
    (hsteps : inp.significantProceduralActsPostCritical = .yes)
    (hgen : inp.genuineConnectionEvaluative = .unknown)
    (hval : inp.negatesConventionFoundations = .no) :
    (evalRationeTemporis r eventDate inp).status = .undet ∧
    (evalRationeTemporis r eventDate inp).hasOpenTexture = true ∧
    (evalRationeTemporis r eventDate inp).hasMissingFact = false := by
  unfold evalRationeTemporis resolveArt58 checkProceduralActDateConsistency
    evalReviewablePostCriticalAct isArt2Or3ArticleCode
  cases r.silih with
  | silihStrictTenYearGenuineConnection =>
    simp [hcv, hev, hnoDen, hpreCrit, hnoCont, hdet, hnoDate, hact, hinWin, hsteps, hgen,
          Verdict.allOf, Verdict.requireFact, Verdict.requireEvaluative, Verdict.mkSat,
          Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.and, Verdict.or,
          StatusTag.and, dedupVerdict, dedupList, dedupListAux,
          Verdict.hasOpenTexture, Verdict.hasMissingFact]
  | silihConventionValuesClause =>
    by_cases ha : conventionAdoptionDate.le eventDate = true
    · simp [hcv, hev, hnoDen, hpreCrit, hnoCont, hdet, hnoDate, hact, hinWin, hsteps, hgen, hval, ha,
            Verdict.allOf, Verdict.requireFact, Verdict.requireEvaluative, Verdict.mkSat,
            Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.and, Verdict.or,
            StatusTag.and, dedupVerdict, dedupList, dedupListAux,
            Verdict.hasOpenTexture, Verdict.hasMissingFact]
    · simp [hcv, hev, hnoDen, hpreCrit, hnoCont, hdet, hnoDate, hact, hinWin, hsteps, hgen, ha,
            Verdict.allOf, Verdict.requireFact, Verdict.requireEvaluative, Verdict.mkSat,
            Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.and, Verdict.or,
            StatusTag.and, dedupVerdict, dedupList, dedupListAux,
            Verdict.hasOpenTexture, Verdict.hasMissingFact]

/-- Protocol No. 6 Art. 4 & Protocol No. 13 Art. 3 reservation prohibitions (B2):
    an attempted reservation to Protocol 6 or Protocol 13 is ALWAYS invalid
    (severable) and NEVER excludes *ratione materiae* competence! -/
theorem protocol6_and_protocol13_reservations_always_invalid_and_never_bar_jurisdiction
    (res : Art57ReservationInput) :
    (evalArt57ReservationValidity .protocol6 res).status = .viol ∧
    (evalArt57ReservationValidity .protocol13 res).status = .viol ∧
    (evalRationeMateriae {} {
      invokedArticleCode := "P6-Art.1"
      ratifiedInstruments := [.convention, .protocol6]
      withinProtectedRightScope := .yes
      art57Reservation := some res
    }).status = .sat ∧
    (evalRationeMateriae {} {
      invokedArticleCode := "P13-Art.1"
      ratifiedInstruments := [.convention, .protocol13]
      withinProtectedRightScope := .yes
      art57Reservation := some res
    }).status = .sat := by
  simp [evalArt57ReservationValidity, instrumentAllowsReservations, evalRationeMateriae,
        lookupArticle, coreArticles, canBeInvokedAsArt34Right, canBeInvokedAsStandaloneArt34Right,
        isStandaloneSubstantiveRight,
        Verdict.allOf, Verdict.requireEvaluative, Verdict.mkSat, Verdict.mkViol,
        Verdict.and, StatusTag.and, dedupVerdict_status]

/-- *Belilos v. Switzerland* / *Loizidou* severability (B2): a reservation of a
    general character (Art. 57 § 1) or lacking a brief statement of the law
    (Art. 57 § 2) is invalid and does NOT bar Court competence! -/
theorem belilos_invalid_general_reservation_is_severable_and_preserves_jurisdiction
    (res : Art57ReservationInput)
    (hgen : res.isOfGeneralCharacter = .yes) :
    (evalArt57ReservationValidity .convention res).status = .viol ∧
    (evalRationeMateriae {} {
      invokedArticleCode := "Art.6"
      ratifiedInstruments := [.convention]
      withinProtectedRightScope := .yes
      art57Reservation := some res
    }).status = .sat := by
  have hval : (evalArt57ReservationValidity .convention res).status = .viol := by
    unfold evalArt57ReservationValidity
    simp only [instrumentAllowsReservations, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgen]
    rw [dedupVerdict_status]
    simp only [Verdict.allOf, verdict_and_status]
    cases res.qualifiesAsReservationInSubstance <;>
    cases res.inForceAndNotWithdrawnAtEventDate <;>
    cases res.coversInvokedProvision <;>
    cases res.relatesToSpecificIncompatibleLawInForce <;>
    cases res.madeAtSignatureOrRatification <;>
    cases res.containsBriefStatementOfLaw <;>
    rfl
  refine ⟨hval, ?_⟩
  have hlook : lookupArticle "Art.6" =
      some ⟨.convention, 6, "Art.6", "Right to a fair trial", "Adil yargilanma hakki",
            .proceduralFairness, .derogableUnderArt15⟩ := by
    decide
  unfold evalRationeMateriae
  simp only [hlook, canBeInvokedAsArt34Right, canBeInvokedAsStandaloneArt34Right,
             isStandaloneSubstantiveRight, Verdict.requireEvaluative, hval]
  simp [Verdict.allOf, Verdict.mkSat, Verdict.and, StatusTag.and, dedupVerdict_status]

/-- Valid Art. 57 §§ 1–2 reservation on an instrument permitting reservations bars
    *ratione materiae* competence (B2). -/
theorem valid_art57_reservation_bars_ratione_materiae (ref : Art32ReferralInput)
    (inp : RationeMateriaeInput) (art : TreatyArticle) (res : Art57ReservationInput)
    (hlook : lookupArticle inp.invokedArticleCode = some art)
    (hrat : inp.ratifiedInstruments.contains art.instrument = true)
    (hres : inp.art57Reservation = some res)
    (hvalid : (evalArt57ReservationValidity art.instrument res).status = .sat) :
    (evalRationeMateriae ref inp).status = .viol := by
  unfold evalRationeMateriae
  simp only [hlook, hrat, hres, hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [dedupVerdict_status]
  simp only [Verdict.allOf, verdict_and_status, Verdict.mkViol]
  have hnc1 : (match ref.channel with
      | .individualArt34 =>
        if canBeInvokedAsArt34Right art ref.isArt34HindranceComplaint
             inp.ratifiedInstruments inp.ancillaryUnderlyingArticleCode then
          Verdict.mkSat
        else if art.code == "Art.14" then
          Verdict.mkViol "ratione_materiae:ancillary_art14_requires_valid_underlying_right"
        else if art.code == "Art.18" then
          Verdict.mkViol "ratione_materiae:art18_requires_restrictable_ratified_underlying_right"
        else if art.code == "Art.17" then
          Verdict.mkViol "ratione_materiae:art17_never_standalone_art34_right"
        else
          match art.category with
          | .finalAndTerritorial =>
            Verdict.mkViol "ratione_materiae:final_or_territorial_clause_not_standalone_art34_right"
          | .foundationalObligation =>
            Verdict.mkViol "ratione_materiae:art1_not_standalone_substantive_right"
          | .derogationOrAbuseGuard =>
            Verdict.mkViol "ratione_materiae:derogation_or_abuse_guard_not_standalone_art34_right"
          | _ =>
            Verdict.mkViol "ratione_materiae:institutional_clause_not_standalone_art34_right"
      | .interStateArt33 =>
        if art.code == "Art.18" then
          if canBeInvokedAsArt34Right art false inp.ratifiedInstruments inp.ancillaryUnderlyingArticleCode then
            Verdict.mkSat
          else
            Verdict.mkViol "ratione_materiae:art18_requires_restrictable_ratified_underlying_right"
        else if art.code == "Art.14" then
          if canBeInvokedAsArt34Right art false inp.ratifiedInstruments inp.ancillaryUnderlyingArticleCode then
            Verdict.mkSat
          else
            Verdict.mkViol "ratione_materiae:ancillary_art14_requires_valid_underlying_right"
        else
          Verdict.mkSat
      | .advisoryOpinionArt47 =>
        if isSectionIOrProtocolSubstantiveRight art then
          Verdict.mkViol "art47_2:section_i_or_protocol_right_excluded_from_art47_advisory"
        else Verdict.mkSat
      | .advisoryOpinionProtocol16 =>
        if isSubstantiveConventionOrProtocolRightForP16 art then Verdict.mkSat
        else Verdict.mkViol "p16_art1_1:provision_not_convention_or_protocol_right_or_freedom"
      | _ => Verdict.mkSat).status ≠ .conf := by
    cases ref.channel with
    | individualArt34 =>
      dsimp only
      split
      · simp [Verdict.mkSat]
      · split
        · simp [Verdict.mkViol]
        · split
          · simp [Verdict.mkViol]
          · split
            · simp [Verdict.mkViol]
            · cases art.category <;> simp [Verdict.mkViol]
    | interStateArt33 =>
      dsimp only
      split
      · split <;> simp [Verdict.mkSat, Verdict.mkViol]
      · split
        · split <;> simp [Verdict.mkSat, Verdict.mkViol]
        · simp [Verdict.mkSat]
    | advisoryOpinionArt47 =>
      dsimp only
      split <;> simp [Verdict.mkSat, Verdict.mkViol]
    | advisoryOpinionProtocol16 =>
      dsimp only
      split <;> simp [Verdict.mkSat, Verdict.mkViol]
    | _ => simp [Verdict.mkSat]
  have hnc2 := requireEvaluative_ne_conf inp.withinProtectedRightScope
    "ratione_materiae:outside_protected_right_scope" (.custom "ratione_materiae_scope_of_right")
  rw [statusTag_and_viol_right hnc2]
  exact statusTag_and_viol_right hnc1

/-- Art. 47 § 2 strict exclusion (B3): Section I rights (e.g., Art. 5 detention)
    CANNOT be referred through `advisoryOpinionArt47`! -/
theorem art47_2_strictly_excludes_section_i_rights (ref : Art32ReferralInput)
    (mat : RationeMateriaeInput)
    (hch : ref.channel = .advisoryOpinionArt47)
    (hart : mat.invokedArticleCode = "Art.5") :
    (evalArt32Referral ref mat).status = .viol := by
  unfold evalArt32Referral
  simp only [hch, hart]
  rw [dedupVerdict_status]
  have hlook : lookupArticle "Art.5" =
      some ⟨.convention, 5, "Art.5", "Right to liberty and security",
            "Ozgurluk ve guvenlik hakki", .limitedClosedExceptions, .derogableUnderArt15⟩ := by
    decide
  rw [hlook]
  simp only [isSectionIOrProtocolSubstantiveRight, ↓reduceIte, Verdict.allOf,
             verdict_and_status, Verdict.mkViol]
  have hnc : (Verdict.and
      (Verdict.requireFact ref.art47CommitteeMajorityVote
        "art47_3:no_committee_of_ministers_majority_vote"
        "art47_3:committee_of_ministers_vote_fact")
      (match ref.art47CouldAriseInContentious with
       | .no => Verdict.mkSat
       | .yes => Verdict.mkViol "art47_2:question_for_contentious_proceedings_excluded"
       | .unknown => Verdict.mkOpenTexture (.custom "art47_2_advisory_scope_assessment"))).status ≠ .conf := by
    apply verdict_and_ne_conf (requireFact_ne_conf _ _ _)
    cases ref.art47CouldAriseInContentious <;>
      simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]
  exact statusTag_and_viol_left hnc

/-- Protocol No. 16 gate (B3 & R2-2): `advisoryOpinionProtocol16` requires Protocol 16
    in force for the State, designated highest court, pending domestic case,
    question of principle relating to rights/freedoms, and a substantive Convention
    or Protocol right! -/
theorem protocol16_requires_ratification_highest_court_and_pending_case
    (ref : Art32ReferralInput) (mat : RationeMateriaeInput)
    (hch : ref.channel = .advisoryOpinionProtocol16) :
    (mat.ratifiedInstruments.contains .protocol16 = false →
      (evalArt32Referral ref mat).status = .viol) ∧
    (ref.p16DesignatedHighestCourt = .no →
      (evalArt32Referral ref mat).status = .viol) ∧
    (ref.p16PendingDomesticCase = .no →
      (evalArt32Referral ref mat).status = .viol) ∧
    (ref.isQuestionOfPrincipleRelatingToRights = .no →
      (evalArt32Referral ref mat).status = .viol) := by
  have hncRights : (match lookupArticle mat.invokedArticleCode with
      | none => Verdict.mkViol "p16_art1_1:unrecognized_provision"
      | some art =>
        if isSubstantiveConventionOrProtocolRightForP16 art then Verdict.mkSat
        else Verdict.mkViol "p16_art1_1:provision_not_convention_or_protocol_right_or_freedom").status ≠ .conf := by
    cases lookupArticle mat.invokedArticleCode with
    | none => simp [Verdict.mkViol]
    | some art =>
      dsimp only
      split <;> simp [Verdict.mkSat, Verdict.mkViol]
  have hncP16 : (if mat.ratifiedInstruments.contains .protocol16 then Verdict.mkSat
      else Verdict.mkViol "p16_art1:protocol16_not_in_force_for_state").status ≠ .conf := by
    split <;> simp [Verdict.mkSat, Verdict.mkViol]
  have hncHC := requireFact_ne_conf ref.p16DesignatedHighestCourt
    "p16_art1_10:not_designated_highest_court" "p16_art1_10:designated_highest_court_fact"
  have hncPend := requireFact_ne_conf ref.p16PendingDomesticCase
    "p16_art1_2:no_pending_domestic_case" "p16_art1_2:pending_domestic_case_fact"
  have hncQ := requireEvaluative_ne_conf ref.isQuestionOfPrincipleRelatingToRights
    "p16_art1_1:not_question_of_principle_relating_to_rights"
    (.custom "p16_question_of_principle_relating_to_rights")
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hnoP16
    unfold evalArt32Referral
    simp only [hch, hnoP16, Bool.false_eq_true, ↓reduceIte]
    rw [dedupVerdict_status]
    simp only [Verdict.allOf, verdict_and_status, Verdict.mkViol]
    exact statusTag_and_viol_left
      (statusTag_and_ne_conf hncHC (statusTag_and_ne_conf hncPend (statusTag_and_ne_conf hncQ hncRights)))
  · intro hnoCourt
    unfold evalArt32Referral
    simp only [hch]
    rw [dedupVerdict_status]
    simp only [Verdict.allOf, verdict_and_status]
    have hCourtViol : (Verdict.requireFact ref.p16DesignatedHighestCourt
        "p16_art1_10:not_designated_highest_court"
        "p16_art1_10:designated_highest_court_fact").status = .viol := by
      simp [hnoCourt, Verdict.requireFact, Verdict.mkViol]
    rw [hCourtViol]
    rw [statusTag_and_viol_left (statusTag_and_ne_conf hncPend (statusTag_and_ne_conf hncQ hncRights))]
    exact statusTag_and_viol_right hncP16
  · intro hnoPending
    unfold evalArt32Referral
    simp only [hch]
    rw [dedupVerdict_status]
    simp only [Verdict.allOf, verdict_and_status]
    have hPendViol : (Verdict.requireFact ref.p16PendingDomesticCase
        "p16_art1_2:no_pending_domestic_case"
        "p16_art1_2:pending_domestic_case_fact").status = .viol := by
      simp [hnoPending, Verdict.requireFact, Verdict.mkViol]
    rw [hPendViol]
    rw [statusTag_and_viol_left (statusTag_and_ne_conf hncQ hncRights)]
    rw [statusTag_and_viol_right hncHC]
    exact statusTag_and_viol_right hncP16
  · intro hnoQ
    unfold evalArt32Referral
    simp only [hch]
    rw [dedupVerdict_status]
    simp only [Verdict.allOf, verdict_and_status]
    have hQViol : (Verdict.requireEvaluative ref.isQuestionOfPrincipleRelatingToRights
        "p16_art1_1:not_question_of_principle_relating_to_rights"
        (.custom "p16_question_of_principle_relating_to_rights")).status = .viol := by
      simp [hnoQ, Verdict.requireEvaluative, Verdict.mkViol]
    rw [hQViol]
    rw [statusTag_and_viol_left hncRights]
    rw [statusTag_and_viol_right hncPend]
    rw [statusTag_and_viol_right hncHC]
    exact statusTag_and_viol_right hncP16

/-- Art. 34 standalone substantive-right gate (B3): final/territorial clauses
    (e.g. Art. 57) and institutional clauses (e.g. Art. 32) CANNOT be invoked as
    standalone rights in an Art. 34 individual application, while Art. 34 hindrance
    IS permitted when `isArt34HindranceComplaint = true`. -/
theorem art34_excludes_final_and_institutional_clauses_except_art34_hindrance :
    (evalRationeMateriae { channel := .individualArt34 }
      { invokedArticleCode := "Art.57", ratifiedInstruments := [.convention] }).status = .viol ∧
    (evalRationeMateriae { channel := .individualArt34 }
      { invokedArticleCode := "Art.32", ratifiedInstruments := [.convention] }).status = .viol ∧
    (evalRationeMateriae { channel := .individualArt34, isArt34HindranceComplaint := false }
      { invokedArticleCode := "Art.34", ratifiedInstruments := [.convention] }).status = .viol ∧
    (evalRationeMateriae { channel := .individualArt34, isArt34HindranceComplaint := true }
      { invokedArticleCode := "Art.34", ratifiedInstruments := [.convention] }).status = .sat := by
  decide

/-- Art. 32 § 2 *Kompetenz-Kompetenz* (B3): a party's jurisdictional dispute never
    divests the Court; the Court decides under Art. 32 § 2 (or Art. 48 for Art. 47)
    and competence verdicts are invariant to `jurisdictionDisputedByParty`. -/
theorem art32_2_dispute_never_divests_court_competence (r : JurisdictionReading)
    (inp : CompetenceInput) :
    let disputed : CompetenceInput :=
      { inp with referral := { inp.referral with jurisdictionDisputedByParty := true } }
    evalFullCompetence r disputed = evalFullCompetence r inp ∧
    (decidingAuthorityArt32_2 disputed.referral = .courtUnderArt32_2 ∨
     decidingAuthorityArt32_2 disputed.referral = .courtUnderArt48Advisory) := by
  constructor
  · unfold evalFullCompetence evalArt32Referral evalRationeLoci evalArt1Jurisdiction evalRationeMateriae
    rfl
  · unfold decidingAuthorityArt32_2
    cases inp.referral.channel <;> simp

/-- Invoking an article from an unratified Protocol is always inadmissible *ratione materiae*. -/
theorem unratified_protocol_always_viol_ratione_materiae (ref : Art32ReferralInput)
    (inp : RationeMateriaeInput) (art : TreatyArticle)
    (hlook : lookupArticle inp.invokedArticleCode = some art)
    (hunrat : inp.ratifiedInstruments.contains art.instrument = false) :
    (evalRationeMateriae ref inp).status = .viol := by
  unfold evalRationeMateriae
  simp only [hlook, hunrat, Bool.not_false, ↓reduceIte, Verdict.mkViol]

/-- Invoking a right absent from the ECHR and its Protocols is inadmissible *ratione materiae*. -/
theorem unrecognized_article_always_viol_ratione_materiae (ref : Art32ReferralInput)
    (inp : RationeMateriaeInput) (hnone : lookupArticle inp.invokedArticleCode = none) :
    (evalRationeMateriae ref inp).status = .viol := by
  simp [evalRationeMateriae, hnone, Verdict.mkViol]

/-! ### 13. Landmark Grand Chamber Scenarios & Verification Theorems -/

/-- *Assanidze v. Georgia* [GC] (2004): detention in Adjaria (metropolitan territory). -/
def assanidzeScenario : CompetenceInput := {
  eventDate := ⟨2001, 1, 29⟩
  art1 := { location := .withinMetropolitanTerritory }
  rationePersonae := {
    respondentWasContractingPartyAtTimeOfFacts := .yes
    attribution := .stateOrganOrAgent
  }
  rationeTemporis := { criticalDate := ⟨1999, 5, 20⟩ }
  rationeMateriae := { invokedArticleCode := "Art.5", ratifiedInstruments := [.convention] }
}

/-- *Ilascu and Others v. Moldova and Russia* [GC] (2004): Transdniestria is part of
    Moldova's metropolitan territory where Moldova lacks effective control — Art. 1
    jurisdiction STILL holds while positive obligations are restricted. -/
def ilascuMoldovaScenario : CompetenceInput := {
  eventDate := ⟨1999, 4, 5⟩
  art1 := {
    location := .metropolitanTerritoryRestrictedControl
    ilascuPositiveObligationScope := .yes
  }
  rationePersonae := {
    respondentWasContractingPartyAtTimeOfFacts := .yes
    attribution := .stateOrganOrAgent
  }
  rationeTemporis := { criticalDate := ⟨1997, 9, 12⟩ }
  rationeMateriae := { invokedArticleCode := "Art.3", ratifiedInstruments := [.convention] }
}

/-- *Loizidou v. Turkey* (1995): effective overall control over northern Cyprus
    inside the Council of Europe *espace juridique*. -/
def loizidouArt1Scenario : Art1Input := {
  location := .extraterritorial
  withinEspaceJuridique := true
  effectiveControlOverArea := .yes
}

def loizidouScenario : CompetenceInput := {
  eventDate := ⟨1974, 7, 20⟩
  art1 := loizidouArt1Scenario
  rationePersonae := {
    respondentWasContractingPartyAtTimeOfFacts := .yes
    attribution := .stateOrganOrAgent
  }
  rationeTemporis := {
    criticalDate := ⟨1990, 1, 22⟩
    continuingViolationAfterCriticalDate := .yes
  }
  rationeMateriae := {
    invokedArticleCode := "P1-Art.1"
    ratifiedInstruments := [.convention, .protocol1]
  }
}

/-- *Cyprus v. Turkey* [GC] (2001): inter-State Art. 33 application. -/
def cyprusVTurkeyScenario : CompetenceInput := {
  referral := { channel := .interStateArt33 }
  eventDate := ⟨1994, 11, 22⟩
  art1 := loizidouArt1Scenario
  rationePersonae := {
    respondentWasContractingPartyAtTimeOfFacts := .yes
    attribution := .stateOrganOrAgent
  }
  rationeTemporis := { criticalDate := ⟨1954, 5, 18⟩ }
  rationeMateriae := {
    invokedArticleCode := "Art.8"
    ratifiedInstruments := [.convention, .protocol1]
  }
}

/-- *Al-Skeini and Others v. the United Kingdom* [GC] (2011): security operations
    in Basra (Iraq, outside *espace juridique*) exercising public powers. -/
def alSkeiniArt1Scenario : Art1Input := {
  location := .extraterritorial
  withinEspaceJuridique := false
  activeHostilitiesContextOfChaos := false
  actIsCombatHostilities := false
  exerciseOfPublicPowers := .yes
}

def alSkeiniScenario : CompetenceInput := {
  eventDate := ⟨2003, 8, 4⟩
  art1 := alSkeiniArt1Scenario
  rationePersonae := {
    respondentWasContractingPartyAtTimeOfFacts := .yes
    attribution := .stateOrganOrAgent
  }
  rationeTemporis := { criticalDate := ⟨1953, 9, 3⟩ }
  rationeMateriae := { invokedArticleCode := "Art.2", ratifiedInstruments := [.convention] }
}

/-- *Jaloud v. the Netherlands* [GC] (2014): fatal shooting at a checkpoint in
    south-eastern Iraq under Dutch military authority and control. -/
def jaloudArt1Scenario : Art1Input := {
  location := .extraterritorial
  withinEspaceJuridique := false
  otherPhysicalPowerAndControl := .yes
}

/-- *M.N. and Others v. Belgium* [GC] (2020): Syrian applicants submitting visa
    requests at the Belgian Embassy in Beirut — diplomatic presence WITHOUT
    exercise of authority and control over the applicants. -/
def mnVBelgiumEmbassyScenario : Art1Input := {
  location := .extraterritorial
  withinEspaceJuridique := false
  diplomaticOrConsularPresence := .yes
  diplomaticOrConsularAuthorityAndControl := .no
}

/-- *Guzelyurtlu and Others v. Cyprus and Turkey* [GC] (2019): procedural Art. 2
    jurisdictional link (ordinary context, inside *espace juridique*). -/
def guzelyurtluArt1Scenario : Art1Input := {
  location := .extraterritorial
  withinEspaceJuridique := true
  art2Or3ProceduralClaim := true
  isHananUnMandatedArmedConflictOutsideEspace := false
  domesticInvestigationOpened := .yes
  guzelyurtluSpecialFeatures := .yes
}

/-- *Hanan v. Germany* [GC] (2021): Kunduz airstrike in Afghanistan (UN-mandated
    ISAF armed conflict outside *espace juridique*) — domestic investigation +
    special features (exclusive SOFA jurisdiction, IHL duty, domestic duty). -/
def hananVGermanyArt1Scenario : Art1Input := {
  location := .extraterritorial
  withinEspaceJuridique := false
  art2Or3ProceduralClaim := true
  isHananUnMandatedArmedConflictOutsideEspace := true
  domesticInvestigationOpened := .yes
  guzelyurtluSpecialFeatures := .yes
}

/-- *Georgia v. Russia (II)* [GC] (2021): non-custodial active-phase combat
    hostilities in August 2008 in a context of chaos, with undetermined effective
    control and no pre-existing effective control. -/
def georgiaVRussiaIIActiveHostilitiesScenario : Art1Input := {
  location := .extraterritorial
  withinEspaceJuridique := true
  activeHostilitiesContextOfChaos := true
  actIsCombatHostilities := true
  preExistingOrContinuingEffectiveControl := .no
  diplomaticOrConsularPresence := .no
  diplomaticOrConsularAuthorityAndControl := .no
  physicalCustodyDetention := .no
  effectiveControlOverArea := .unknown
  otherPhysicalPowerAndControl := .unknown
  art2Or3ProceduralClaim := false
}

/-- *Georgia v. Russia (II)* [GC] §§ 238–239: Georgian civilians/POWs held in
    physical custody during the August 2008 conflict. -/
def georgiaVRussiaIICustodyScenario : Art1Input := {
  location := .extraterritorial
  withinEspaceJuridique := true
  activeHostilitiesContextOfChaos := true
  actIsCombatHostilities := true
  preExistingOrContinuingEffectiveControl := .no
  physicalCustodyDetention := .yes
}

/-- *Ukraine and the Netherlands v. Russia* [GC] (9 July 2025): pre-existing and
    continuing effective control over territory despite active hostilities. -/
def ukraineNetherlandsVRussiaScenario : Art1Input := {
  location := .extraterritorial
  withinEspaceJuridique := true
  activeHostilitiesContextOfChaos := true
  actIsCombatHostilities := true
  preExistingOrContinuingEffectiveControl := .yes
  effectiveControlOverArea := .yes
}

/-- *Behrami and Saramati* [GC] (2007) vs *Al-Jedda v. UK* [GC] (2011). -/
def behramiRationePersonae : RationePersonaeInput := {
  respondentWasContractingPartyAtTimeOfFacts := .yes
  attribution := .ioOrUnMission .yes .no
}

def alJeddaRationePersonae : RationePersonaeInput := {
  respondentWasContractingPartyAtTimeOfFacts := .yes
  attribution := .ioOrUnMission .no .yes
}

/-- *Bosphorus Hava Yollari v. Ireland* [GC] (2005): impounding aircraft under
    binding EC Regulation 990/93 with no discretion, CJEU supervisory machinery
    fully deployed, equivalent EU protection, and no manifest deficiency. -/
def bosphorusScenario : CompetenceInput := {
  eventDate := ⟨1993, 5, 28⟩
  art1 := { location := .withinMetropolitanTerritory }
  rationePersonae := {
    respondentWasContractingPartyAtTimeOfFacts := .yes
    attribution := .stateImplementingIoObligation
  }
  bosphorus := {
    strictIoMembershipObligation := true
    stateHadDiscretion := .no
    ioSupervisoryMachineryFullyDeployed := .yes
    ioEquivalentProtection := .yes
    manifestDeficiency := .no
  }
  rationeTemporis := { criticalDate := ⟨1953, 9, 3⟩ }
  rationeMateriae := {
    invokedArticleCode := "P1-Art.1"
    ratifiedInstruments := [.convention, .protocol1]
  }
}

/-- *Blecic v. Croatia* [GC] (2006): termination of tenancy on 15 Feb 1996 before
    Croatia's ratification on 5 Nov 1997; unsuccessful 1999 Constitutional Court
    remedy did NOT turn the instantaneous act into a continuing violation. -/
def blecicTemporisScenario : RationeTemporisInput := {
  criticalDate := ⟨1997, 11, 5⟩
  continuingViolationAfterCriticalDate := .no
  unsuccessfulPostCriticalRemedies := true
  detachableProceduralClaim := false
}

/-- *Silih v. Slovenia* [GC] (2009): death on 19 May 1993, ratification 28 June
    1994 (~13 months later), extensive post-ratification domestic proceedings. -/
def silihTemporisScenario : RationeTemporisInput := {
  criticalDate := ⟨1994, 6, 28⟩
  continuingViolationAfterCriticalDate := .no
  detachableProceduralClaim := true
  proceduralActOrOmissionDate := some ⟨1997, 10, 15⟩
  reviewablePostCriticalProceduralAct := .yes
  significantProceduralActsPostCritical := .yes
  genuineConnectionEvaluative := .yes
  negatesConventionFoundations := .no
}

/-- *Janowiec and Others v. Russia* [GC] (2013): Katyn massacre (April 1940),
    Russia ratification 5 May 1998 — per Grand Chamber § 159, NO significant
    procedural acts took place after ratification (`significantProceduralActsPostCritical := .no`),
    and event predates 4 Nov 1950 Convention adoption (B9). -/
def janowiecTemporisScenario : RationeTemporisInput := {
  criticalDate := ⟨1998, 5, 5⟩
  continuingViolationAfterCriticalDate := .no
  detachableProceduralClaim := true
  proceduralActOrOmissionDate := none
  reviewablePostCriticalProceduralAct := .no
  significantProceduralActsPostCritical := .no
  genuineConnectionEvaluative := .no
  negatesConventionFoundations := .yes
}

/-- Post-1950 extraordinary atrocity occurring >10 years before ratification WITH a
    reviewable post-critical procedural act: isolates exact divergence on Axis 4. -/
def post1950ConventionValuesScenario : RationeTemporisInput := {
  criticalDate := ⟨1995, 1, 1⟩
  continuingViolationAfterCriticalDate := .no
  detachableProceduralClaim := true
  proceduralActOrOmissionDate := some ⟨1996, 6, 1⟩
  reviewablePostCriticalProceduralAct := .yes
  significantProceduralActsPostCritical := .no
  genuineConnectionEvaluative := .no
  negatesConventionFoundations := .yes
}

/-- *Quark Fishing Ltd v. UK* (2006) (B1): UK extended the Convention (with Art. 56 § 4)
    to South Georgia & South Sandwich Islands, but did NOT extend Protocol No. 1! -/
def quarkFishingArt1Scenario : Art1Input := {
  location := .overseasArt56Territory
  art56 := {
    declarationMade := .yes
    extendedInstruments := [.convention]
    declarationReceiptDate := some ⟨1953, 10, 23⟩
    art34CompetenceDeclared := .yes
    denouncedEffectiveBeforeEvent := .no
  }
  effectiveControlOverArea := .yes
}

def quarkFishingP1Scenario : CompetenceInput := {
  referral := { channel := .individualArt34 }
  eventDate := ⟨2001, 6, 7⟩
  art1 := quarkFishingArt1Scenario
  rationePersonae := {
    respondentWasContractingPartyAtTimeOfFacts := .yes
    attribution := .stateOrganOrAgent
  }
  rationeTemporis := { criticalDate := ⟨1953, 9, 3⟩ }
  rationeMateriae := {
    invokedArticleCode := "P1-Art.1"
    ratifiedInstruments := [.convention, .protocol1]
  }
}

theorem landmark_assanidze_v_georgia_sat_all_readings (r : JurisdictionReading) :
    (evalCompetenceWithBosphorusGate r assanidzeScenario).status = .sat := by
  exact strictest_sat_implies_all_readings_sat assanidzeScenario (by decide) r

theorem landmark_ilascu_moldova_jurisdiction_preserved_and_scope_flagged :
    let rep := evalJurisdictionReport r_strasbourg ilascuMoldovaScenario
    rep.art1RationeLoci.status = .sat ∧
    rep.fullCompetence.status = .sat ∧
    isRestrictedPositiveObligationScope ilascuMoldovaScenario.art1 = true := by
  decide

theorem landmark_loizidou_v_turkey_sat_all_readings (r : JurisdictionReading) :
    (evalCompetenceWithBosphorusGate r loizidouScenario).status = .sat := by
  exact strictest_sat_implies_all_readings_sat loizidouScenario (by decide) r

theorem landmark_cyprus_v_turkey_interstate_sat :
    (evalCompetenceWithBosphorusGate r_strasbourg cyprusVTurkeyScenario).status = .sat := by
  decide

theorem landmark_al_skeini_v_uk_strasbourg_vs_bankovic :
    (evalCompetenceWithBosphorusGate r_strasbourg alSkeiniScenario).status = .sat ∧
    (evalCompetenceWithBosphorusGate r_strictest alSkeiniScenario).status = .viol := by
  decide

theorem landmark_jaloud_v_netherlands_checkpoint_saa_sat :
    (evalArt1Jurisdiction r_strasbourg jaloudArt1Scenario).status = .sat := by
  decide

theorem landmark_mn_v_belgium_embassy_presence_without_control_viol :
    (evalArt1Jurisdiction r_strasbourg mnVBelgiumEmbassyScenario).status = .viol ∧
    (evalArt1Jurisdiction r_broadest mnVBelgiumEmbassyScenario).status = .viol := by
  decide

theorem landmark_guzelyurtlu_and_hanan_procedural_links :
    let hananNoSpec : Art1Input := { hananVGermanyArt1Scenario with guzelyurtluSpecialFeatures := .no }
    (evalArt1Jurisdiction r_strasbourg guzelyurtluArt1Scenario ⟨2020, 1, 1⟩ .individualArt34 "Art.2").status = .sat ∧
    (evalArt1Jurisdiction r_strictest guzelyurtluArt1Scenario ⟨2020, 1, 1⟩ .individualArt34 "Art.2").status = .viol ∧
    (evalArt1Jurisdiction r_strasbourg guzelyurtluArt1Scenario ⟨2020, 1, 1⟩ .individualArt34 "Art.5").status = .viol ∧
    (evalArt1Jurisdiction r_strasbourg hananVGermanyArt1Scenario ⟨2020, 1, 1⟩ .individualArt34 "Art.2").status = .sat ∧
    (evalArt1Jurisdiction r_strasbourg hananNoSpec ⟨2020, 1, 1⟩ .individualArt34 "Art.2").status = .viol := by
  decide

theorem landmark_georgia_v_russia_ii_and_ukraine_netherlands_2025 :
    let vStras := evalArt1Jurisdiction r_strasbourg georgiaVRussiaIIActiveHostilitiesScenario
    let vBroad := evalArt1Jurisdiction r_broadest georgiaVRussiaIIActiveHostilitiesScenario
    vStras.status = .viol ∧
    vStras.violations.eraseDups.length = vStras.violations.length ∧
    vBroad.status = .undet ∧
    vBroad.hasOpenTexture = true ∧
    vBroad.hasMissingFact = false ∧
    vBroad.uncertain.eraseDups.length = vBroad.uncertain.length ∧
    (evalArt1Jurisdiction r_strasbourg georgiaVRussiaIICustodyScenario).status = .sat ∧
    (evalArt1Jurisdiction r_strasbourg ukraineNetherlandsVRussiaScenario).status = .sat := by
  decide

theorem landmark_behrami_vs_al_jedda_attribution :
    (evalRationePersonae behramiRationePersonae).status = .viol ∧
    (evalRationePersonae alJeddaRationePersonae).status = .sat := by
  decide

theorem landmark_bosphorus_michaud_avotins_presumption_and_rebuttal :
    let rep := evalJurisdictionReport r_strasbourg bosphorusScenario
    let michaud : BosphorusInput :=
      { bosphorusScenario.bosphorus with ioSupervisoryMachineryFullyDeployed := .no }
    let rebutted : BosphorusInput :=
      { bosphorusScenario.bosphorus with manifestDeficiency := .yes }
    let rebuttedUnknownEq : BosphorusInput :=
      { bosphorusScenario.bosphorus with ioEquivalentProtection := .unknown, manifestDeficiency := .yes }
    let unknownDef : BosphorusInput :=
      { bosphorusScenario.bosphorus with manifestDeficiency := .unknown }
    rep.rationePersonae.status = .sat ∧
    rep.fullCompetence.status = .sat ∧
    rep.bosphorusScrutiny.status = .viol ∧
    (evalBosphorusScrutiny r_strasbourg michaud).status = .sat ∧
    (evalBosphorusScrutiny r_strictest michaud).status = .sat ∧
    (evalBosphorusScrutiny r_strasbourg rebutted).status = .sat ∧
    (evalBosphorusScrutiny r_strictest rebutted).status = .viol ∧
    (evalBosphorusScrutiny r_strasbourg rebuttedUnknownEq).status = .sat ∧
    (evalBosphorusScrutiny r_strasbourg unknownDef).status = .undet ∧
    (evalBosphorusScrutiny r_strasbourg unknownDef).hasOpenTexture = true := by
  decide

theorem landmark_blecic_v_croatia_instantaneous_act_viol_all_readings (r : JurisdictionReading) :
    (evalRationeTemporis r ⟨1996, 2, 15⟩ blecicTemporisScenario).status = .viol := by
  exact blecic_instantaneous_pre_ratification_act_not_continuing_viol r ⟨1996, 2, 15⟩
    blecicTemporisScenario (by decide) rfl rfl rfl

theorem landmark_silih_v_slovenia_sat_all_readings (r : JurisdictionReading) :
    (evalRationeTemporis r ⟨1993, 5, 19⟩ silihTemporisScenario).status = .sat := by
  rcases r with ⟨e, a, b, s⟩
  cases e <;> cases a <;> cases b <;> cases s <;> decide

theorem landmark_janowiec_v_russia_katyn_viol_all_readings (r : JurisdictionReading) :
    (evalRationeTemporis r ⟨1940, 4, 1⟩ janowiecTemporisScenario).status = .viol := by
  rcases r with ⟨e, a, b, s⟩
  cases e <;> cases a <;> cases b <;> cases s <;> decide

theorem landmark_post_1950_convention_values_divergence :
    (evalRationeTemporis r_strasbourg ⟨1965, 6, 15⟩ post1950ConventionValuesScenario).status = .sat ∧
    (evalRationeTemporis r_strictest ⟨1965, 6, 15⟩ post1950ConventionValuesScenario).status = .viol := by
  decide

theorem landmark_art56_quark_fishing_instrument_specific_and_30_day_rule :
    let repP1 := evalJurisdictionReport r_strasbourg quarkFishingP1Scenario
    let quarkConv : CompetenceInput :=
      { quarkFishingP1Scenario with
        rationeMateriae := { invokedArticleCode := "Art.6", ratifiedInstruments := [.convention, .protocol1] } }
    let repConv := evalJurisdictionReport r_strasbourg quarkConv
    repP1.art1RationeLoci.status = .viol ∧
    repP1.art56TerritorialExtension.map (·.status) = some .viol ∧
    repP1.art56IndividualPetition.map (·.status) = some .sat ∧
    repConv.art1RationeLoci.status = .sat ∧
    repConv.art56TerritorialExtension.map (·.status) = some .sat ∧
    repConv.art56IndividualPetition.map (·.status) = some .sat ∧
    art56EffectiveDate ⟨2024, 3, 1⟩ = ⟨2024, 3, 31⟩ ∧
    (evalArt56Extension {
      declarationMade := .yes
      extendedInstruments := [.convention]
      declarationReceiptDate := some ⟨2024, 3, 1⟩
      art34CompetenceDeclared := .yes
    } ⟨2024, 3, 30⟩ .individualArt34 .convention).status = .viol ∧
    (evalArt56Extension {
      declarationMade := .yes
      extendedInstruments := [.convention]
      declarationReceiptDate := some ⟨2024, 3, 1⟩
      art34CompetenceDeclared := .yes
    } ⟨2024, 3, 31⟩ .individualArt34 .convention).status = .sat := by
  decide

theorem landmark_art58_russia_coe_cessation_survival_and_premature_notice :
    let russiaPreCessation : CompetenceInput := {
      eventDate := ⟨2022, 9, 15⟩
      art1 := { location := .withinMetropolitanTerritory }
      rationePersonae := {
        respondentWasContractingPartyAtTimeOfFacts := .yes
        respondentIsStillContractingPartyToday := .no
        attribution := .stateOrganOrAgent
      }
      rationeTemporis := {
        criticalDate := ⟨1998, 5, 5⟩
        art58Cessation := .coeMembershipCessation ⟨2022, 3, 16⟩
      }
      rationeMateriae := { invokedArticleCode := "Art.10", ratifiedInstruments := [.convention] }
    }
    let russiaPostCessation : CompetenceInput :=
      { russiaPreCessation with eventDate := ⟨2022, 9, 16⟩ }
    let russiaPostCessationProcStep : RationeTemporisInput := {
      criticalDate := ⟨1998, 5, 5⟩
      art58Cessation := .coeMembershipCessation ⟨2022, 3, 16⟩
      detachableProceduralClaim := true
      proceduralActOrOmissionDate := some ⟨2022, 10, 1⟩
    }
    art58WaitingPeriodMet ⟨1998, 5, 5⟩ ⟨2022, 3, 16⟩ = true ∧
    art58WaitingPeriodMet ⟨2020, 1, 1⟩ ⟨2020, 1, 1⟩ = false ∧
    art58EffectiveDate ⟨2022, 3, 16⟩ = ⟨2022, 9, 16⟩ ∧
    (evalFullCompetence r_strasbourg russiaPreCessation).status = .sat ∧
    (evalFullCompetence r_strasbourg russiaPostCessation).status = .viol ∧
    (evalRationeTemporis r_strasbourg ⟨2022, 5, 1⟩ russiaPostCessationProcStep).status = .viol ∧
    (evalRationeTemporis r_strasbourg ⟨2021, 1, 1⟩ {
      criticalDate := ⟨2020, 1, 1⟩
      art58Cessation := .voluntaryDenunciation ⟨2020, 1, 1⟩
    }).status = .sat ∧
    (evalRationeTemporis r_strasbourg ⟨2022, 2, 31⟩ {
      criticalDate := ⟨1998, 5, 5⟩
    }).status = .viol := by
  decide

/-! ### 14. Rev 3 Doctrinal & Regression Theorems (Closing R2-1 through R2-5) -/

/-- R2-1: Instrument-specific territorial extension effective dates verified
    against the treaty text (`convention_eng.txt`):
      - Protocol No. 6 Art. 5 § 2: first day of the month following receipt
        (`2020-01-20` -> `2020-02-01` is `.sat`; `2020-01-31` is `.viol`).
      - Protocol No. 7 Art. 6 § 2: first day of the month after 2 months
        (`2020-01-20` -> `2020-04-01` is `.sat`; `2020-03-31` is `.viol`).
      - Protocol No. 12 Art. 2 § 2 & Protocol No. 13 Art. 4 § 2: first day of
        the month after 3 months (`2020-01-20` + 3m = `2020-04-20` -> `2020-05-01`:
        `2020-03-01` is `.viol`, `2020-04-30` is `.viol`, `2020-05-01` is `.sat`).
      - Protocol No. 1 Art. 4 & Protocol No. 4 Art. 5 §§ 1–3: 30 days after receipt.
      - Protocol No. 16: no territorial-extension clause (Art. 8 applies to State as a whole). -/
theorem r2_1_instrument_specific_territorial_extension_effective_dates :
    let extAll : Art56Input := {
      declarationMade := .yes
      extendedInstruments := [.convention, .protocol1, .protocol4, .protocol6,
                              .protocol7, .protocol12, .protocol13, .protocol16]
      declarationReceiptDate := some ⟨2020, 1, 20⟩
      art34CompetenceDeclared := .yes
      denouncedEffectiveBeforeEvent := .no
    }
    -- Protocol No. 6 Art. 5 § 2: 2020-01-20 -> 2020-02-01
    territorialExtensionEffectiveDate .protocol6 ⟨2020, 1, 20⟩ = ⟨2020, 2, 1⟩ ∧
    (evalArt56TerritorialExtension extAll ⟨2020, 1, 31⟩ .protocol6).status = .viol ∧
    (evalArt56TerritorialExtension extAll ⟨2020, 2, 1⟩ .protocol6).status = .sat ∧
    -- Protocol No. 7 Art. 6 § 2: 2020-01-20 + 2m = 2020-03-20 -> 2020-04-01
    territorialExtensionEffectiveDate .protocol7 ⟨2020, 1, 20⟩ = ⟨2020, 4, 1⟩ ∧
    (evalArt56TerritorialExtension extAll ⟨2020, 3, 31⟩ .protocol7).status = .viol ∧
    (evalArt56TerritorialExtension extAll ⟨2020, 4, 1⟩ .protocol7).status = .sat ∧
    -- Protocol No. 12 Art. 2 § 2 & Protocol No. 13 Art. 4 § 2: 2020-01-20 + 3m -> 2020-05-01
    territorialExtensionEffectiveDate .protocol12 ⟨2020, 1, 20⟩ = ⟨2020, 5, 1⟩ ∧
    territorialExtensionEffectiveDate .protocol13 ⟨2020, 1, 20⟩ = ⟨2020, 5, 1⟩ ∧
    (evalArt56TerritorialExtension extAll ⟨2020, 3, 1⟩ .protocol12).status = .viol ∧
    (evalArt56TerritorialExtension extAll ⟨2020, 5, 1⟩ .protocol12).status = .sat ∧
    (evalArt56TerritorialExtension extAll ⟨2020, 3, 1⟩ .protocol13).status = .viol ∧
    (evalArt56TerritorialExtension extAll ⟨2020, 4, 30⟩ .protocol13).status = .viol ∧
    (evalArt56TerritorialExtension extAll ⟨2020, 5, 1⟩ .protocol13).status = .sat ∧
    -- Convention / P1 / P4: 30 days after receipt (2020-01-20 + 30d = 2020-02-19)
    territorialExtensionEffectiveDate .convention ⟨2020, 1, 20⟩ = ⟨2020, 2, 19⟩ ∧
    territorialExtensionEffectiveDate .protocol1 ⟨2020, 1, 20⟩ = ⟨2020, 2, 19⟩ ∧
    territorialExtensionEffectiveDate .protocol4 ⟨2020, 1, 20⟩ = ⟨2020, 2, 19⟩ ∧
    (evalArt56TerritorialExtension extAll ⟨2020, 2, 18⟩ .protocol1).status = .viol ∧
    (evalArt56TerritorialExtension extAll ⟨2020, 2, 19⟩ .protocol1).status = .sat ∧
    -- Protocol No. 16 has no territorial-extension clause (P16 Art. 8)
    instrumentHasTerritorialExtensionClause .protocol16 = false ∧
    (evalArt56TerritorialExtension extAll ⟨2025, 1, 1⟩ .protocol16).status = .viol := by
  decide

/-- R2-2 (Part 1): Under `individualArt34`, standalone `"Art.14"`, `"Art.15"`,
    `"Art.16"`, `"Art.17"`, and `"Art.18"` are rejected (`.viol`). Ancillary
    `"Art.14"` and `"Art.18"` succeed ONLY with a valid ratified standalone
    underlying substantive right, whereas `"Art.17"` is NEVER a standalone
    Art. 34 substantive right; general non-discrimination `"P12-Art.1"` remains
    standalone. -/
theorem r2_2_art34_ancillary_and_non_standalone_rights :
    let ref34 : Art32ReferralInput := { channel := .individualArt34 }
    (evalRationeMateriae ref34 {
      invokedArticleCode := "Art.14"
      ratifiedInstruments := [.convention]
    }).status = .viol ∧
    (evalRationeMateriae ref34 {
      invokedArticleCode := "Art.14"
      ancillaryUnderlyingArticleCode := some "Art.8"
      ratifiedInstruments := [.convention]
    }).status = .sat ∧
    (evalRationeMateriae ref34 {
      invokedArticleCode := "Art.14"
      ancillaryUnderlyingArticleCode := some "Art.17"
      ratifiedInstruments := [.convention]
    }).status = .viol ∧
    (evalRationeMateriae ref34 {
      invokedArticleCode := "Art.14"
      ancillaryUnderlyingArticleCode := some "P1-Art.1"
      ratifiedInstruments := [.convention]
    }).status = .viol ∧
    (evalRationeMateriae ref34 {
      invokedArticleCode := "Art.15"
      ratifiedInstruments := [.convention]
    }).status = .viol ∧
    (evalRationeMateriae ref34 {
      invokedArticleCode := "Art.16"
      ratifiedInstruments := [.convention]
    }).status = .viol ∧
    (evalRationeMateriae ref34 {
      invokedArticleCode := "Art.17"
      ratifiedInstruments := [.convention]
    }).status = .viol ∧
    (evalRationeMateriae ref34 {
      invokedArticleCode := "Art.17"
      ancillaryUnderlyingArticleCode := some "Art.10"
      ratifiedInstruments := [.convention]
    }).status = .viol ∧
    (evalRationeMateriae ref34 {
      invokedArticleCode := "Art.18"
      ratifiedInstruments := [.convention]
    }).status = .viol ∧
    (evalRationeMateriae ref34 {
      invokedArticleCode := "Art.18"
      ancillaryUnderlyingArticleCode := some "Art.5"
      ratifiedInstruments := [.convention]
    }).status = .sat ∧
    (evalRationeMateriae ref34 {
      invokedArticleCode := "P12-Art.1"
      ratifiedInstruments := [.convention, .protocol12]
    }).status = .sat := by
  decide

/-- R2-2 (Part 2): Under `advisoryOpinionProtocol16` (P16 Art. 1 § 1), invoking
    a final/territorial clause like `"Art.57"` (or institutional `"Art.32"`) yields
    `.viol`, and `isQuestionOfPrincipleRelatingToRights` gates the advisory request. -/
theorem r2_2_protocol16_substantive_rights_and_question_of_principle_gate :
    let refP16 : Art32ReferralInput := {
      channel := .advisoryOpinionProtocol16
      p16DesignatedHighestCourt := .yes
      p16PendingDomesticCase := .yes
      isQuestionOfPrincipleRelatingToRights := .yes
    }
    let matArt57 : RationeMateriaeInput := {
      invokedArticleCode := "Art.57"
      ratifiedInstruments := [.convention, .protocol16]
    }
    let matArt8 : RationeMateriaeInput := {
      invokedArticleCode := "Art.8"
      ratifiedInstruments := [.convention, .protocol16]
    }
    let compP16Art57 : CompetenceInput := {
      referral := refP16
      eventDate := ⟨2023, 6, 1⟩
      art1 := { location := .withinMetropolitanTerritory }
      rationeTemporis := { criticalDate := ⟨1953, 9, 3⟩ }
      rationeMateriae := matArt57
    }
    let compP16Art8 : CompetenceInput :=
      { compP16Art57 with rationeMateriae := matArt8 }
    (evalArt32Referral refP16 matArt57).status = .viol ∧
    (evalRationeMateriae refP16 matArt57).status = .viol ∧
    (evalFullCompetence r_strasbourg compP16Art57).status = .viol ∧
    (evalArt32Referral refP16 { matArt57 with invokedArticleCode := "Art.32" }).status = .viol ∧
    (evalArt32Referral { refP16 with isQuestionOfPrincipleRelatingToRights := .no } matArt8).status = .viol ∧
    (evalArt32Referral { refP16 with isQuestionOfPrincipleRelatingToRights := .unknown } matArt8).status = .undet ∧
    (evalArt32Referral { refP16 with isQuestionOfPrincipleRelatingToRights := .unknown } matArt8).hasOpenTexture = true ∧
    (evalFullCompetence r_strasbourg compP16Art8).status = .sat := by
  decide

/-- R2-3 (Universal): The *Silih*/*Janowiec* detachable procedural obligation
    NEVER applies to complaints outside `"Art.2"` or `"Art.3"` (e.g., `"Art.5"`). -/
theorem silih_detachable_obligation_never_applies_outside_art2_or_art3
    (r : JurisdictionReading) (eventDate : SimpleDate) (inp : RationeTemporisInput)
    (code : String)
    (hnotArt23 : isArt2Or3ArticleCode code = false)
    (hpreCrit : inp.criticalDate.le eventDate = false)
    (hnoCont : inp.continuingViolationAfterCriticalDate = .no)
    (hconsistent : checkProceduralActDateConsistency eventDate inp.proceduralActOrOmissionDate = none) :
    (evalRationeTemporis r eventDate inp code).status = .viol := by
  unfold evalRationeTemporis
  cases hdv : (!inp.criticalDate.isValid || !eventDate.isValid) with
  | true => simp [Verdict.mkViol]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases resolveArt58 inp.criticalDate inp.art58Cessation with
    | invalidDate _ => simp [Verdict.mkViol]
    | activeParty =>
      simp only [hconsistent, hpreCrit, Bool.false_eq_true, ↓reduceIte]
      rw [dedupVerdict_status]
      cases inp.detachableProceduralClaim <;>
        simp [hnotArt23, hnoCont, Verdict.requireEvaluative, Verdict.mkViol, Verdict.or]
    | terminatedOn effDate _ =>
      simp only []
      cases effDate.le eventDate with
      | true => simp [Verdict.mkViol]
      | false =>
        simp only [hconsistent, hpreCrit, Bool.false_eq_true, ↓reduceIte]
        rw [dedupVerdict_status]
        cases inp.detachableProceduralClaim <;>
          simp [hnotArt23, hnoCont, Verdict.requireEvaluative, Verdict.mkViol, Verdict.or]

/-- R2-3 (Universal): Any chronologically impossible `proceduralActOrOmissionDate`
    preceding `eventDate` (`procDate < eventDate`) returns
    `.undet (.missingFact "RationeTemporis:inconsistent_procedural_act_before_event")`
    across ALL branches (including post-ratification!). -/
theorem procedural_act_before_event_always_undet_missing_fact
    (r : JurisdictionReading) (eventDate procDate : SimpleDate) (inp : RationeTemporisInput)
    (code : String)
    (hcv : inp.criticalDate.isValid = true)
    (hev : eventDate.isValid = true)
    (hnoCess : inp.art58Cessation = .none)
    (hproc : inp.proceduralActOrOmissionDate = some procDate)
    (hpv : procDate.isValid = true)
    (hbefore : eventDate.le procDate = false) :
    evalRationeTemporis r eventDate inp code =
      Verdict.mkMissing "RationeTemporis:inconsistent_procedural_act_before_event" := by
  simp [evalRationeTemporis, resolveArt58, checkProceduralActDateConsistency,
        hcv, hev, hnoCess, hproc, hpv, hbefore]

/-- R2-3 (Regression): Verifies both independent audit counterexamples directly:
      1. Art. 5 detention + *Silih* detachable claim -> `.viol` (while Art. 2 & Art. 3 -> `.sat`).
      2. Post-ratification event (2001) + procedural act in 1989 -> `.undet` with
         `missingFact "RationeTemporis:inconsistent_procedural_act_before_event"`. -/
theorem r2_3_silih_art5_viol_and_chronological_inconsistency_undet :
    let compArt5Silih : CompetenceInput := {
      eventDate := ⟨1993, 5, 19⟩
      art1 := { location := .withinMetropolitanTerritory }
      rationeTemporis := silihTemporisScenario
      rationeMateriae := { invokedArticleCode := "Art.5", ratifiedInstruments := [.convention] }
    }
    let inconsistentPostRat : RationeTemporisInput := {
      criticalDate := ⟨1998, 5, 5⟩
      detachableProceduralClaim := false
      proceduralActOrOmissionDate := some ⟨1989, 1, 1⟩
    }
    let inconsistentPostRatDet : RationeTemporisInput :=
      { inconsistentPostRat with detachableProceduralClaim := true }
    let vIncons := evalRationeTemporis r_strasbourg ⟨2001, 5, 1⟩ inconsistentPostRat "Art.2"
    let vInconsDet := evalRationeTemporis r_strasbourg ⟨2001, 5, 1⟩ inconsistentPostRatDet "Art.2"
    (evalRationeTemporis r_strasbourg ⟨1993, 5, 19⟩ silihTemporisScenario "Art.2").status = .sat ∧
    (evalRationeTemporis r_strasbourg ⟨1993, 5, 19⟩ silihTemporisScenario "Art.3").status = .sat ∧
    (evalRationeTemporis r_strasbourg ⟨1993, 5, 19⟩ silihTemporisScenario "Art.5").status = .viol ∧
    (evalFullCompetence r_strasbourg compArt5Silih).status = .viol ∧
    vIncons.status = .undet ∧
    vIncons.hasMissingFact = true ∧
    vIncons.uncertain = [.missingFact "RationeTemporis:inconsistent_procedural_act_before_event"] ∧
    vInconsDet.status = .undet ∧
    vInconsDet.uncertain = [.missingFact "RationeTemporis:inconsistent_procedural_act_before_event"] := by
  decide

/-- R2-4 (Regression): When `ioSupervisoryMachineryFullyDeployed = .no`, full
    Convention scrutiny (`.sat`) applies across ALL 16 readings even when
    `stateHadDiscretion = .unknown`! -/
theorem r2_4_michaud_short_circuits_unknown_discretion_all_readings (r : JurisdictionReading) :
    let inp : BosphorusInput := {
      strictIoMembershipObligation := true
      stateHadDiscretion := .unknown
      ioSupervisoryMachineryFullyDeployed := .no
      ioEquivalentProtection := .yes
      manifestDeficiency := .no
    }
    (evalBosphorusScrutiny r inp).status = .sat := by
  exact michaud_undeployed_supervisory_machinery_removes_presumption r _ rfl

private theorem statusTag_or_sat_iff {a b : StatusTag} (ha : a ≠ .conf) (hb : b ≠ .conf) :
    StatusTag.or a b = .sat ↔ (a = .sat ∨ b = .sat) := by
  cases a <;> cases b <;> simp [StatusTag.or] at ha hb ⊢

private theorem list_filter_map_ne_nil_iff_exists_sat (l : List (JurisdictionHead × Verdict)) :
    (l.filter (fun p => p.2.status == .sat)).map Prod.fst ≠ [] ↔
      ∃ p ∈ l, p.2.status = .sat := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hst : x.2.status <;> simp [hst, ih]

private theorem six_heads_sat_iff (h1 h2 h3 h4 h5 h6 : JurisdictionHead)
    (v1 v2 v3 v4 v5 v6 : Verdict)
    (hc1 : v1.status ≠ .conf) (hc2 : v2.status ≠ .conf) (hc3 : v3.status ≠ .conf)
    (hc4 : v4.status ≠ .conf) (hc5 : v5.status ≠ .conf) (hc6 : v6.status ≠ .conf) :
    (Verdict.anyOf "art1:no_extraterritorial_jurisdiction" [v1, v2, v3, v4, v5, v6]).status = .sat ↔
      ([(h1, v1), (h2, v2), (h3, v3), (h4, v4), (h5, v5), (h6, v6)].filter
        (fun p => p.2.status == .sat)).map Prod.fst ≠ [] := by
  simp only [Verdict.anyOf, verdict_or_status]
  have h23456 : StatusTag.or v2.status (StatusTag.or v3.status (StatusTag.or v4.status
      (StatusTag.or v5.status v6.status))) ≠ .conf :=
    statusTag_or_ne_conf hc2 (statusTag_or_ne_conf hc3 (statusTag_or_ne_conf hc4 (statusTag_or_ne_conf hc5 hc6)))
  have h3456 : StatusTag.or v3.status (StatusTag.or v4.status (StatusTag.or v5.status v6.status)) ≠ .conf :=
    statusTag_or_ne_conf hc3 (statusTag_or_ne_conf hc4 (statusTag_or_ne_conf hc5 hc6))
  have h456 : StatusTag.or v4.status (StatusTag.or v5.status v6.status) ≠ .conf :=
    statusTag_or_ne_conf hc4 (statusTag_or_ne_conf hc5 hc6)
  have h56 : StatusTag.or v5.status v6.status ≠ .conf := statusTag_or_ne_conf hc5 hc6
  rw [statusTag_or_sat_iff hc1 h23456, statusTag_or_sat_iff hc2 h3456,
      statusTag_or_sat_iff hc3 h456, statusTag_or_sat_iff hc4 h56,
      statusTag_or_sat_iff hc5 hc6, list_filter_map_ne_nil_iff_exists_sat]
  simp

/-- R2-5 (Universal Soundness): Whenever the Art. 1 input is not contradictory
    (`isContradictoryChaosAndControl inp = false`), `evalArt1Jurisdiction` yields
    `.sat` IF AND ONLY IF `evalSatisfiedJurisdictionHeads` is non-empty! -/
theorem r2_5_satisfiedJurisdictionHeads_nonempty_iff_art1_sat
    (r : JurisdictionReading) (inp : Art1Input)
    (eventDate : SimpleDate) (referral : ReferralChannel) (code : String)
    (anc : Option String := none)
    (hcons : isContradictoryChaosAndControl inp = false) :
    (evalArt1Jurisdiction r inp eventDate referral code anc).status = .sat ↔
      evalSatisfiedJurisdictionHeads r inp eventDate referral code anc ≠ [] := by
  unfold evalArt1Jurisdiction evalSatisfiedJurisdictionHeads evalArt1HeadVerdicts
  cases inp.location with
  | withinMetropolitanTerritory =>
    simp [Verdict.mkSat]
  | metropolitanTerritoryRestrictedControl =>
    simp [Verdict.mkSat]
  | overseasArt56Territory =>
    cases hst : (evalArt56ExtensionForArticles inp.art56 eventDate referral code anc).status <;>
      simp [hst]
  | extraterritorial =>
    simp only [hcons, Bool.false_eq_true, ↓reduceIte]
    rw [dedupVerdict_status]
    apply six_heads_sat_iff
    · exact evalDiplomaticAuthorityAndControl_ne_conf _
    · cases r.extraterritorial with
      | bankovicStrict => simp [Verdict.mkViol]
      | alSkeiniFunctional => exact requireFact_ne_conf _ _ _
    · cases r.extraterritorial with
      | bankovicStrict => simp [Verdict.mkViol]
      | alSkeiniFunctional => exact evalGuzelyurtluProceduralLink_ne_conf _ _
    · cases inp.activeHostilitiesContextOfChaos <;> cases inp.actIsCombatHostilities <;>
      cases r.activeHostilities <;> cases r.extraterritorial <;>
      cases inp.withinEspaceJuridique <;> cases inp.effectiveControlOverArea <;>
      cases inp.preExistingOrContinuingEffectiveControl <;>
      simp [Verdict.mkViol, Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet,
            Verdict.requireEvaluative]
    · cases inp.activeHostilitiesContextOfChaos <;> cases inp.actIsCombatHostilities <;>
      cases r.activeHostilities <;> cases r.extraterritorial <;>
      simp [Verdict.mkViol] <;> exact requireFact_ne_conf _ _ _
    · cases inp.activeHostilitiesContextOfChaos <;> cases inp.actIsCombatHostilities <;>
      cases r.activeHostilities <;> cases r.extraterritorial <;>
      simp [Verdict.mkViol] <;> exact requireEvaluative_ne_conf _ _ _

/-- R2-5 (Regression): Physical custody vs effective control over an area produce
    distinct, auditable `JurisdictionReport` values (`reportCustody ≠ reportEffectiveControl`)
    even though both satisfy Art. 1 jurisdiction and full Art. 32 competence! -/
theorem r2_5_custody_vs_effective_control_distinct_jurisdiction_reports :
    let compCustody : CompetenceInput := {
      eventDate := ⟨2020, 6, 1⟩
      art1 := {
        location := .extraterritorial
        withinEspaceJuridique := true
        physicalCustodyDetention := .yes
      }
      rationeTemporis := { criticalDate := ⟨1953, 9, 3⟩ }
      rationeMateriae := { invokedArticleCode := "Art.5", ratifiedInstruments := [.convention] }
    }
    let compEffectiveControl : CompetenceInput := {
      compCustody with
      art1 := {
        location := .extraterritorial
        withinEspaceJuridique := true
        effectiveControlOverArea := .yes
      }
    }
    let reportCustody := evalJurisdictionReport r_strasbourg compCustody
    let reportEffectiveControl := evalJurisdictionReport r_strasbourg compEffectiveControl
    reportCustody.art1RationeLoci.status = .sat ∧
    reportEffectiveControl.art1RationeLoci.status = .sat ∧
    reportCustody.fullCompetence.status = .sat ∧
    reportEffectiveControl.fullCompetence.status = .sat ∧
    reportCustody.satisfiedJurisdictionHeads = [.stateAgentPhysicalCustody] ∧
    reportEffectiveControl.satisfiedJurisdictionHeads = [.effectiveControlOverArea] ∧
    reportCustody ≠ reportEffectiveControl := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro h
  have hheads := congrArg JurisdictionReport.satisfiedJurisdictionHeads h
  have hc : (evalJurisdictionReport r_strasbourg {
      eventDate := ⟨2020, 6, 1⟩
      art1 := {
        location := .extraterritorial
        withinEspaceJuridique := true
        physicalCustodyDetention := .yes
      }
      rationeTemporis := { criticalDate := ⟨1953, 9, 3⟩ }
      rationeMateriae := { invokedArticleCode := "Art.5", ratifiedInstruments := [.convention] }
    }).satisfiedJurisdictionHeads = [.stateAgentPhysicalCustody] := by decide
  have he : (evalJurisdictionReport r_strasbourg {
      eventDate := ⟨2020, 6, 1⟩
      art1 := {
        location := .extraterritorial
        withinEspaceJuridique := true
        effectiveControlOverArea := .yes
      }
      rationeTemporis := { criticalDate := ⟨1953, 9, 3⟩ }
      rationeMateriae := { invokedArticleCode := "Art.5", ratifiedInstruments := [.convention] }
    }).satisfiedJurisdictionHeads = [.effectiveControlOverArea] := by decide
  rw [hc, he] at hheads
  cases hheads

/-- R2-5 (Auditability): Landmark scenarios record their exact Art. 1 jurisdictional
    head in `JurisdictionReport.satisfiedJurisdictionHeads`. -/
theorem r2_5_landmark_satisfied_jurisdiction_heads :
    (evalJurisdictionReport r_strasbourg assanidzeScenario).satisfiedJurisdictionHeads =
      [.metropolitanTerritorial] ∧
    (evalJurisdictionReport r_strasbourg ilascuMoldovaScenario).satisfiedJurisdictionHeads =
      [.metropolitanRestrictedControlIlascu] ∧
    (evalJurisdictionReport r_strasbourg loizidouScenario).satisfiedJurisdictionHeads =
      [.effectiveControlOverArea] ∧
    (evalJurisdictionReport r_strasbourg alSkeiniScenario).satisfiedJurisdictionHeads =
      [.stateAgentPublicPowers] ∧
    evalSatisfiedJurisdictionHeads r_strasbourg jaloudArt1Scenario =
      [.stateAgentCheckpointPower] ∧
    evalSatisfiedJurisdictionHeads r_strasbourg guzelyurtluArt1Scenario =
      [.proceduralLinkGuzelyurtluHanan] := by
  decide

/-! ### 16. R3-1 & R3-2 Regression Theorems (Art. 18 Restrictable-Right Scope & Art. 56 Ancillary Protocol Extension) -/

/-- R3-1 (Regression): Art. 18 CANNOT be paired with absolute or non-restrictable
    rights (such as Art. 3, Art. 7, P4-Art. 4, P6-Art. 1, P7-Art. 4, P13-Art. 1)
    (*Guide on Article 18*, §§ 16–17), while pairing Art. 18 with restrictable
    rights (e.g., Art. 5, Art. 10, P1-Art. 1) succeeds. -/
theorem r3_1_art18_rejects_absolute_rights_and_accepts_restrictable :
    let base : CompetenceInput := {
      eventDate := ⟨2022, 6, 1⟩
      art1 := { location := .withinMetropolitanTerritory }
      rationeTemporis := { criticalDate := ⟨1953, 9, 3⟩ }
      rationeMateriae := {
        invokedArticleCode := "Art.18"
        ancillaryUnderlyingArticleCode := some "Art.3"
        ratifiedInstruments := [.convention, .protocol1, .protocol4, .protocol6, .protocol7, .protocol13]
      }
    }
    (evalFullCompetence r_strasbourg base).status = .viol ∧
    (evalFullCompetence r_strasbourg { base with
      rationeMateriae := { base.rationeMateriae with ancillaryUnderlyingArticleCode := some "Art.7" }
    }).status = .viol ∧
    (evalFullCompetence r_strasbourg { base with
      rationeMateriae := { base.rationeMateriae with ancillaryUnderlyingArticleCode := some "P13-Art.1" }
    }).status = .viol ∧
    (evalFullCompetence r_strasbourg { base with
      rationeMateriae := { base.rationeMateriae with ancillaryUnderlyingArticleCode := some "Art.5" }
    }).status = .sat ∧
    (evalFullCompetence r_strasbourg { base with
      rationeMateriae := { base.rationeMateriae with ancillaryUnderlyingArticleCode := some "Art.10" }
    }).status = .sat ∧
    (evalFullCompetence r_strasbourg { base with
      rationeMateriae := { base.rationeMateriae with ancillaryUnderlyingArticleCode := some "P1-Art.1" }
    }).status = .sat := by
  decide

/-- R3-1 (Universal): No `.absoluteRight` can EVER be accepted by
    `isRestrictableRightForArt18`, and every `.absoluteRight` in `coreArticles`
    is rejected when paired with `"Art.18"`! -/
theorem r3_1_art18_never_accepts_any_absolute_right (art : TreatyArticle)
    (habs : art.category = .absoluteRight) :
    isRestrictableRightForArt18 art = false := by
  simp [isRestrictableRightForArt18, habs]

theorem r3_1_art18_all_corpus_absolute_rights_rejected :
    coreArticles.all (fun a =>
      if a.category == .absoluteRight then !isRestrictableRightForArt18 a else true) = true := by
  decide

/-- R3-2 (Regression): Art. 56 territorial applicability ALSO checks the instrument
    of `ancillaryUnderlyingArticleCode` for Art. 14 and Art. 18! On `quarkFishingP1Scenario`
    (where `.convention` IS extended to South Georgia but `.protocol1` is NOT),
    invoking `"Art.14"` or `"Art.18"` in conjunction with `"P1-Art.1"` yields `.viol`
    across ALL 16 readings, and `JurisdictionReport.art56TerritorialExtension` reports `.viol`;
    extending `.protocol1` makes it `.sat`! -/
theorem r3_2_art56_checks_ancillary_protocol_territorial_extension :
    let qArt14P1 : CompetenceInput := {
      quarkFishingP1Scenario with
      rationeMateriae := {
        quarkFishingP1Scenario.rationeMateriae with
        invokedArticleCode := "Art.14"
        ancillaryUnderlyingArticleCode := some "P1-Art.1"
      }
    }
    let qArt18P1 : CompetenceInput := {
      quarkFishingP1Scenario with
      rationeMateriae := {
        quarkFishingP1Scenario.rationeMateriae with
        invokedArticleCode := "Art.18"
        ancillaryUnderlyingArticleCode := some "P1-Art.1"
      }
    }
    let qArt14P1Extended : CompetenceInput := {
      qArt14P1 with
      art1 := {
        qArt14P1.art1 with
        art56 := { qArt14P1.art1.art56 with extendedInstruments := [.convention, .protocol1] }
      }
    }
    (evalFullCompetence r_strasbourg qArt14P1).status = .viol ∧
    (evalFullCompetence r_broadest qArt14P1).status = .viol ∧
    (evalFullCompetence r_strasbourg qArt18P1).status = .viol ∧
    (evalJurisdictionReport r_strasbourg qArt14P1).art56TerritorialExtension.map (·.status) = some .viol ∧
    (evalFullCompetence r_strasbourg qArt14P1Extended).status = .sat := by
  decide

/-- R4-1 (Regression): *Ukraine v. Russia (re Crimea)* [GC], §§ 1335–1340 —
    Art. 18 (and ancillary Art. 14) restrictions apply equally in Art. 33
    inter-State applications: invoking Art. 18 alone or with absolute/non-restrictable
    rights (Art. 3, Art. 7, P13-Art. 1) yields `.viol`, while pairing Art. 18 with
    restrictable rights (Art. 5, Art. 10, P1-Art. 1) yields `.sat`! -/
theorem r4_1_interState_art33_art18_rejects_absolute_rights_and_accepts_restrictable :
    let base : CompetenceInput := {
      referral := { channel := .interStateArt33 }
      eventDate := ⟨2022, 6, 1⟩
      art1 := { location := .withinMetropolitanTerritory }
      rationeTemporis := { criticalDate := ⟨1953, 9, 3⟩ }
      rationeMateriae := {
        invokedArticleCode := "Art.18"
        ancillaryUnderlyingArticleCode := none
        ratifiedInstruments := [.convention, .protocol1, .protocol13]
      }
    }
    (evalFullCompetence r_strasbourg base).status = .viol ∧
    (evalFullCompetence r_strasbourg { base with
      rationeMateriae := { base.rationeMateriae with ancillaryUnderlyingArticleCode := some "Art.3" }
    }).status = .viol ∧
    (evalFullCompetence r_strasbourg { base with
      rationeMateriae := { base.rationeMateriae with ancillaryUnderlyingArticleCode := some "Art.7" }
    }).status = .viol ∧
    (evalFullCompetence r_strasbourg { base with
      rationeMateriae := { base.rationeMateriae with ancillaryUnderlyingArticleCode := some "P13-Art.1" }
    }).status = .viol ∧
    (evalFullCompetence r_strasbourg { base with
      rationeMateriae := { base.rationeMateriae with ancillaryUnderlyingArticleCode := some "Art.5" }
    }).status = .sat ∧
    (evalFullCompetence r_strasbourg { base with
      rationeMateriae := { base.rationeMateriae with ancillaryUnderlyingArticleCode := some "Art.10" }
    }).status = .sat ∧
    (evalFullCompetence r_strasbourg { base with
      rationeMateriae := { base.rationeMateriae with
        invokedArticleCode := "Art.14"
        ancillaryUnderlyingArticleCode := none }
    }).status = .viol ∧
    (evalFullCompetence r_strasbourg { base with
      rationeMateriae := { base.rationeMateriae with
        invokedArticleCode := "Art.14"
        ancillaryUnderlyingArticleCode := some "Art.3" }
    }).status = .sat := by
  decide

/-- Safe `.unknown` defaults on `Art57ReservationInput`: an unpopulated `{}`
    reservation record NEVER silently passes as a valid reservation (`.sat`) and
    NEVER bars *ratione materiae* competence (`.viol`), preserving both missing
    historical facts and evaluative open texture. -/
theorem default_art57_reservation_input_never_valid_and_never_bars_jurisdiction :
    let vVal := evalArt57ReservationValidity .convention ({} : Art57ReservationInput)
    let vMat := evalRationeMateriae {} {
      invokedArticleCode := "Art.6"
      ratifiedInstruments := [.convention]
      withinProtectedRightScope := .yes
      art57Reservation := some ({} : Art57ReservationInput)
    }
    vVal.status = .undet ∧
    vVal.hasMissingFact = true ∧
    vVal.hasOpenTexture = true ∧
    vMat.status = .undet ∧
    vMat.status ≠ .viol := by
  decide

/-- *Belilos v. Switzerland* [Plenary] § 49 substantive characterisation and
    temporal non-withdrawal: a declaration that does not operate as a reservation
    in substance, or a reservation withdrawn / not in force on the event date,
    NEVER bars Court competence *ratione materiae* (`.sat`). -/
theorem belilos_characterisation_and_withdrawn_reservation_preserve_jurisdiction
    (res : Art57ReservationInput)
    (hnon : res.qualifiesAsReservationInSubstance = .no ∨
            res.inForceAndNotWithdrawnAtEventDate = .no) :
    (evalArt57ReservationValidity .convention res).status = .viol ∧
    (evalRationeMateriae {} {
      invokedArticleCode := "Art.6"
      ratifiedInstruments := [.convention]
      withinProtectedRightScope := .yes
      art57Reservation := some res
    }).status = .sat := by
  have hval : (evalArt57ReservationValidity .convention res).status = .viol := by
    unfold evalArt57ReservationValidity
    simp only [instrumentAllowsReservations, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [dedupVerdict_status]
    simp only [Verdict.allOf, verdict_and_status]
    rcases hnon with hq | hw
    · simp only [hq]
      cases res.inForceAndNotWithdrawnAtEventDate <;>
      cases res.coversInvokedProvision <;>
      cases res.isOfGeneralCharacter <;>
      cases res.relatesToSpecificIncompatibleLawInForce <;>
      cases res.madeAtSignatureOrRatification <;>
      cases res.containsBriefStatementOfLaw <;>
      rfl
    · simp only [hw]
      cases res.qualifiesAsReservationInSubstance <;>
      cases res.coversInvokedProvision <;>
      cases res.isOfGeneralCharacter <;>
      cases res.relatesToSpecificIncompatibleLawInForce <;>
      cases res.madeAtSignatureOrRatification <;>
      cases res.containsBriefStatementOfLaw <;>
      rfl
  refine ⟨hval, ?_⟩
  have hlook : lookupArticle "Art.6" =
      some ⟨.convention, 6, "Art.6", "Right to a fair trial", "Adil yargilanma hakki",
            .proceduralFairness, .derogableUnderArt15⟩ := by
    decide
  unfold evalRationeMateriae
  simp only [hlook, canBeInvokedAsArt34Right, canBeInvokedAsStandaloneArt34Right,
             isStandaloneSubstantiveRight, Verdict.requireEvaluative, hval]
  simp [Verdict.allOf, Verdict.mkSat, Verdict.and, StatusTag.and, dedupVerdict_status]

end Echr.Reasoning.JurisdictionAttributionDefeasible

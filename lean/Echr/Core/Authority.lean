/-
  Echr/Core/Authority.lean
  Institutional formation hierarchy and precedent-conflict calculus for the
  European Court of Human Rights (Lean 4).

  Design principles:
    - Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
    - Encodes the six institutional formations grounded directly in the Convention,
      Protocol No. 11, Protocol No. 16, and the Rules of Court:
        1. `grandChamber`    : Grand Chamber (Arts. 30, 31, 43, 44; 17 judges; from 1994)
        2. `plenaryCourt`    : Plenary Court (pre-Protocol 11, 1959-1998; historic supreme Court)
        3. `chamber`         : Chamber (Art. 29; 7 judges; from 1959; Art. 30 / Rule 72 § 2)
        4. `advisoryOpinion` : Grand Chamber Advisory Opinion (P16 Arts. 1, 5; Art. 47; from 1970)
        5. `committee`       : Committee (Art. 28 § 1(a)-(b) & § 2; 3 judges; from 1998-11-01)
        6. `commission`      : European Commission of Human Rights (1953-1999; pre-Protocol 11)
        7. `unclassified`    : Unknown/missing formation metadata (fail-closed `.undet`)
    - Enforces institutional era bounds (rejecting anachronistic dates such as post-1998
      Plenary Court or pre-1994 Grand Chamber), primary vs secondary document kinds
      (distinguishing advisory opinion texts from Registry summaries/panel decisions and
      Committee Art. 28 § 1(a) inadmissibility decisions from Art. 28 § 1(b) WECL judgments),
      same-application proceeding posture (separating Art. 43 referrals with the 3-month
      window under Art. 43 § 1 / Art. 44 § 2 from Art. 46 § 4 infringement and Art. 41
      just-satisfaction judgments), and cross-case `sameLegalIssue` + chronological vs
      institutional priority (`supersedes` vs `prevailsInstitutionally`).
-/

import Echr.Core.Date
import Echr.Core.Verdict
import Echr.Core.Partial

namespace Echr.Core.Authority

open Echr.Core.Date
open Echr.Core.Verdict
open Echr.Core.Partial

/-! ### 1. Institutional Formation Tiers, Document Kinds & Proceeding Postures -/

/-- Institutional formations in the ECHR judicial architecture. -/
inductive FormationTier where
  | grandChamber
  | plenaryCourt
  | chamber
  | advisoryOpinion
  | committee
  | commission
  | unclassified
  deriving DecidableEq, Repr

/-- Granular HUDOC document kind distinguishing primary rulings from Registry summaries
    and panel competence decisions. -/
inductive DocumentKind where
  | judgment
  | decision
  | advisoryOpinionText
  | advisoryRequestDecision
  | advisoryLegalSummary
  | unknownKind
  deriving DecidableEq, Repr

/-- Verified procedural posture when two rulings share the same application number. -/
inductive SameApplicationProceeding where
  | art43GrandChamberReferral
  | preP11Rule51Relinquishment
  | art46Infringement
  | art41JustSatisfaction
  | revisionOrInterpretation
  | admissibilityVsMerits
  | unknownProceeding
  deriving DecidableEq, Repr

def FormationTier.toCode : FormationTier → String
  | .grandChamber    => "GC"
  | .plenaryCourt    => "PL_COURT"
  | .chamber         => "CH"
  | .advisoryOpinion => "AO"
  | .committee       => "CM"
  | .commission      => "COMM"
  | .unclassified    => "OT"

def DocumentKind.toCode : DocumentKind → String
  | .judgment                => "judgment"
  | .decision                => "decision"
  | .advisoryOpinionText     => "advisory_opinion_text"
  | .advisoryRequestDecision => "advisory_request_decision"
  | .advisoryLegalSummary    => "advisory_legal_summary"
  | .unknownKind             => "unknown"

def SameApplicationProceeding.toCode : SameApplicationProceeding → String
  | .art43GrandChamberReferral  => "art43_referral"
  | .preP11Rule51Relinquishment => "pre_p11_rule51_relinquishment"
  | .art46Infringement          => "art46_4_infringement"
  | .art41JustSatisfaction      => "art41_just_satisfaction"
  | .revisionOrInterpretation   => "revision_or_interpretation"
  | .admissibilityVsMerits      => "admissibility_vs_merits"
  | .unknownProceeding          => "unknown"

/-! ### 2. Institutional Era Milestones & Bounds -/

def conventionEntryIntoForceDate : SimpleDate := ⟨1953, 9, 3⟩
def courtEstablishmentDate       : SimpleDate := ⟨1959, 1, 21⟩
def protocol2EntryIntoForceDate  : SimpleDate := ⟨1970, 9, 21⟩
def preP11GrandChamberStartDate  : SimpleDate := ⟨1994, 1, 1⟩
def protocol11CutoffDate         : SimpleDate := ⟨1998, 11, 1⟩
def plenaryCourtEndDate          : SimpleDate := ⟨1998, 10, 31⟩
def commissionTransitionalEnd    : SimpleDate := ⟨1999, 10, 31⟩

/-- Verify that a valid calendar date falls within the historical institutional era
    of the stated formation. -/
def isWithinFormationEra (f : FormationTier) (d : SimpleDate) : Bool :=
  match f with
  | .grandChamber    => preP11GrandChamberStartDate.le d
  | .plenaryCourt    => courtEstablishmentDate.le d && d.le plenaryCourtEndDate
  | .chamber         => courtEstablishmentDate.le d
  | .advisoryOpinion => protocol2EntryIntoForceDate.le d
  | .committee       => protocol11CutoffDate.le d
  | .commission      => conventionEntryIntoForceDate.le d && d.le commissionTransitionalEnd
  | .unclassified    => true

/-! ### 3. Precedent Conflict Input & Structured Resolution -/

/-- Input describing an asserted precedent override: `challenger` is claimed
    to supersede or institutionally prevail over `baseline`. -/
structure PrecedentConflictInput where
  challengerFormation        : FormationTier
  baselineFormation          : FormationTier
  challengerDate             : Option SimpleDate := none
  baselineDate               : Option SimpleDate := none
  challengerDocKind          : DocumentKind := .unknownKind
  baselineDocKind            : DocumentKind := .unknownKind
  sameApplication            : TriBool := .unknown
  sameApplicationProceeding  : SameApplicationProceeding := .unknownProceeding
  art43ReferralWithin3Months : TriBool := .unknown
  sameLegalIssue             : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Structured institutional resolution of a precedent-authority claim. -/
inductive AuthorityResolution where
  | supersedes
  | prevailsInstitutionally
  | prevailsOverNonBindingAdvisory
  | blockedNonBindingAdvisory
  | blockedNotPrimaryAuthority
  | blockedCommitteeCannotOverride
  | blockedPreP11Commission
  | blockedRelinquishmentRequired
  | blockedFinalityViolation
  | blockedNonReferralProceeding
  | blockedAnachronisticFormationDate
  | blockedChronologyOrder
  | inapplicableDistinctLegalIssues
  | unresolvedChamberSplit
  | unresolvedWeclDepartureCheck
  | unresolvedAdvisoryGuidanceDivergence
  | unresolvedCommissionDivergence
  | insufficientFormationOrDateData
  deriving DecidableEq, Repr

def AuthorityResolution.toCode : AuthorityResolution → String
  | .supersedes                           => "supersedes"
  | .prevailsInstitutionally              => "prevails_institutionally"
  | .prevailsOverNonBindingAdvisory       => "prevails_over_non_binding_advisory"
  | .blockedNonBindingAdvisory            => "blocked_non_binding_advisory"
  | .blockedNotPrimaryAuthority           => "blocked_not_primary_authority"
  | .blockedCommitteeCannotOverride       => "blocked_committee_cannot_override"
  | .blockedPreP11Commission              => "blocked_pre_p11_commission"
  | .blockedRelinquishmentRequired        => "blocked_relinquishment_required"
  | .blockedFinalityViolation             => "blocked_finality_violation"
  | .blockedNonReferralProceeding         => "blocked_non_referral_proceeding"
  | .blockedAnachronisticFormationDate    => "blocked_anachronistic_formation_date"
  | .blockedChronologyOrder               => "blocked_chronology_order"
  | .inapplicableDistinctLegalIssues      => "inapplicable_distinct_legal_issues"
  | .unresolvedChamberSplit               => "unresolved_chamber_split"
  | .unresolvedWeclDepartureCheck         => "unresolved_wecl_departure_check"
  | .unresolvedAdvisoryGuidanceDivergence => "unresolved_advisory_guidance_divergence"
  | .unresolvedCommissionDivergence       => "unresolved_commission_divergence"
  | .insufficientFormationOrDateData      => "insufficient_formation_or_date_data"

/-- Validate optional dates for BOTH Gregorian calendar validity (fail-closed `.undet`)
    and historical formation-era compatibility (hard `.viol`). -/
def validateDatesAndEras (fc fb : FormationTier) (dc db : Option SimpleDate) : Verdict :=
  let v1 :=
    match dc with
    | none => Verdict.mkSat
    | some d =>
      if !d.isValid then
        Verdict.mkMissing "Authority:invalid_challenger_calendar_date"
      else if !isWithinFormationEra fc d then
        Verdict.mkViol "Authority:anachronistic_challenger_formation_date"
      else
        Verdict.mkSat
  let v2 :=
    match db with
    | none => Verdict.mkSat
    | some d =>
      if !d.isValid then
        Verdict.mkMissing "Authority:invalid_baseline_calendar_date"
      else if !isWithinFormationEra fb d then
        Verdict.mkViol "Authority:anachronistic_baseline_formation_date"
      else
        Verdict.mkSat
  Verdict.and v1 v2

/-- Strict chronology helper (`db < dc`) requiring both dates present, calendar-valid,
    and within their formation eras. -/
def checkStrictPostdating (fc fb : FormationTier) (dChall dBase : Option SimpleDate)
    (missingCode violCode : String) : AuthorityResolution × Verdict :=
  match dChall, dBase with
  | some dc, some db =>
    if dc.isValid && db.isValid then
      if !isWithinFormationEra fc dc || !isWithinFormationEra fb db then
        (.blockedAnachronisticFormationDate, Verdict.mkViol "Authority:anachronistic_formation_date")
      else if db.lt dc then
        (.supersedes, Verdict.mkSat)
      else
        (.blockedChronologyOrder, Verdict.mkViol violCode)
    else
      (.insufficientFormationOrDateData, Verdict.mkMissing missingCode)
  | _, _ =>
    (.insufficientFormationOrDateData, Verdict.mkMissing missingCode)

/-- Helper requiring BOTH dates present, calendar-valid, and era-consistent; returns
    `.supersedes` if strictly later (`db < dc`) or `.prevailsInstitutionally` if earlier/equal. -/
def checkCrossCaseHigherOverLower (fc fb : FormationTier) (dChall dBase : Option SimpleDate)
    (sameLegalIssue : TriBool) : AuthorityResolution × Verdict :=
  match sameLegalIssue with
  | .no =>
    (.inapplicableDistinctLegalIssues,
      Verdict.mkViol "Authority:distinct_legal_issues_no_precedent_conflict")
  | .unknown =>
    (.insufficientFormationOrDateData,
      Verdict.mkMissing "Authority:same_legal_issue_fact")
  | .yes =>
    match dChall, dBase with
    | some dc, some db =>
      if dc.isValid && db.isValid then
        if !isWithinFormationEra fc dc || !isWithinFormationEra fb db then
          (.blockedAnachronisticFormationDate, Verdict.mkViol "Authority:anachronistic_formation_date")
        else if db.lt dc then
          (.supersedes, Verdict.mkSat)
        else
          (.prevailsInstitutionally, Verdict.mkSat)
      else
        (.insufficientFormationOrDateData, Verdict.mkMissing "Authority:chronology_dates_fact")
    | _, _ =>
      (.insufficientFormationOrDateData, Verdict.mkMissing "Authority:chronology_dates_fact")

/-- Helper for binding supreme Court judgment prevailing over a non-binding Advisory Opinion
    (Protocol 16 Art. 5 / Art. 47) regardless of chronological order, once dates and
    `sameLegalIssue = .yes` are verified. -/
def checkSupremeOverAdvisory (fc fb : FormationTier) (dChall dBase : Option SimpleDate)
    (sameLegalIssue : TriBool) : AuthorityResolution × Verdict :=
  match sameLegalIssue with
  | .no =>
    (.inapplicableDistinctLegalIssues,
      Verdict.mkViol "Authority:distinct_legal_issues_no_precedent_conflict")
  | .unknown =>
    (.insufficientFormationOrDateData,
      Verdict.mkMissing "Authority:same_legal_issue_fact")
  | .yes =>
    match dChall, dBase with
    | some dc, some db =>
      if dc.isValid && db.isValid then
        if !isWithinFormationEra fc dc || !isWithinFormationEra fb db then
          (.blockedAnachronisticFormationDate, Verdict.mkViol "Authority:anachronistic_formation_date")
        else
          (.prevailsOverNonBindingAdvisory, Verdict.mkSat)
      else
        (.insufficientFormationOrDateData, Verdict.mkMissing "Authority:chronology_dates_fact")
    | _, _ =>
      (.insufficientFormationOrDateData, Verdict.mkMissing "Authority:chronology_dates_fact")

/-- Helper for same-application supreme-over-chamber proceeding check (Art. 43 referral
    with 3-month window vs pre-P11 Rule 51 relinquishment vs non-referral proceedings). -/
def checkSameAppSupremeOverChamber (fc : FormationTier) (dkc dkb : DocumentKind)
    (proc : SameApplicationProceeding) (w3 : TriBool) (dc db : Option SimpleDate) :
    AuthorityResolution × Verdict :=
  match proc with
  | .art46Infringement =>
    (.blockedNonReferralProceeding,
      Verdict.mkViol "Authority:Art46_4_infringement_judgment_does_not_supersede_merits")
  | .art41JustSatisfaction =>
    (.blockedNonReferralProceeding,
      Verdict.mkViol "Authority:Art41_just_satisfaction_supplements_not_supersedes")
  | .revisionOrInterpretation =>
    (.blockedNonReferralProceeding,
      Verdict.mkViol "Authority:Rule79_80_distinct_extraordinary_proceeding")
  | .admissibilityVsMerits =>
    (.blockedNonReferralProceeding,
      Verdict.mkViol "Authority:distinct_admissibility_and_merits_stages")
  | .unknownProceeding =>
    (.insufficientFormationOrDateData,
      Verdict.mkMissing "Authority:same_application_proceeding_posture_fact")
  | .art43GrandChamberReferral =>
    if fc != .grandChamber then
      (.blockedNonReferralProceeding,
        Verdict.mkViol "Authority:Art43_referral_requires_post_P11_grand_chamber")
    else if dkc == .decision || dkb == .decision then
      (.blockedNonReferralProceeding,
        Verdict.mkViol "Authority:Art43_referral_applies_to_chamber_merits_judgment")
    else
      match w3 with
      | .no =>
        (.blockedFinalityViolation,
          Verdict.mkViol "Authority:Art44_2_chamber_judgment_final_referral_out_of_time")
      | .unknown =>
        (.insufficientFormationOrDateData,
          Verdict.mkMissing "Authority:Art43_1_three_month_referral_window_fact")
      | .yes =>
        match dc, db with
        | some d1, some d2 =>
          if d1.isValid && d2.isValid then
            if !isWithinFormationEra .grandChamber d1 || !isWithinFormationEra .chamber d2 then
              (.blockedAnachronisticFormationDate, Verdict.mkViol "Authority:anachronistic_formation_date")
            else if !(protocol11CutoffDate.le d1 && protocol11CutoffDate.le d2) then
              (.blockedNonReferralProceeding,
                Verdict.mkViol "Authority:Art43_entered_into_force_with_protocol11_1998_11_01")
            else if d2.lt d1 then
              (.supersedes, Verdict.mkSat)
            else
              (.blockedChronologyOrder,
                Verdict.mkViol "Authority:Art43_referral_judgment_must_postdate_chamber")
          else
            (.insufficientFormationOrDateData,
              Verdict.mkMissing "Authority:Art43_referral_chronology_dates_fact")
        | _, _ =>
          (.insufficientFormationOrDateData,
            Verdict.mkMissing "Authority:Art43_referral_chronology_dates_fact")
  | .preP11Rule51Relinquishment =>
    match dc, db with
    | some d1, some d2 =>
      if d1.isValid && d2.isValid then
        if !isWithinFormationEra fc d1 || !isWithinFormationEra .chamber d2 then
          (.blockedAnachronisticFormationDate, Verdict.mkViol "Authority:anachronistic_formation_date")
        else if !(d1.le plenaryCourtEndDate && d2.le plenaryCourtEndDate) then
          (.blockedNonReferralProceeding,
            Verdict.mkViol "Authority:pre_P11_relinquishment_only_valid_before_1998_11_01")
        else if d2.lt d1 then
          (.supersedes, Verdict.mkSat)
        else
          (.blockedChronologyOrder,
            Verdict.mkViol "Authority:pre_P11_relinquishment_must_postdate_chamber")
      else
        (.insufficientFormationOrDateData,
          Verdict.mkMissing "Authority:pre_P11_relinquishment_dates_fact")
    | _, _ =>
      (.insufficientFormationOrDateData,
        Verdict.mkMissing "Authority:pre_P11_relinquishment_dates_fact")

/-- Core institutional evaluation (combined via `Verdict.and` with `validateDatesAndEras`). -/
def resolvePrecedentCore (inp : PrecedentConflictInput) : AuthorityResolution × Verdict :=
  -- Guard A: Secondary Registry summaries & panel request decisions are NEVER primary authority
  if inp.challengerDocKind == .advisoryLegalSummary || inp.challengerDocKind == .advisoryRequestDecision then
    (.blockedNotPrimaryAuthority, Verdict.mkViol "Authority:not_primary_judicial_authority")
  else
  match inp.challengerFormation, inp.baselineFormation with
  -- 0. Missing/unclassified formation fails closed
  | .unclassified, _ =>
    (.insufficientFormationOrDateData, Verdict.mkMissing "Authority:unclassified_challenger_formation")
  | _, .unclassified =>
    (.insufficientFormationOrDateData, Verdict.mkMissing "Authority:unclassified_baseline_formation")

  -- 1. Protocol 16 / Art. 47 Advisory Opinion is legally non-binding (P16 Art. 5)
  | .advisoryOpinion, _ =>
    (.blockedNonBindingAdvisory, Verdict.mkViol "Authority:P16_Art5_advisory_opinion_non_binding")

  -- 2. Committee (3 judges): Art. 28 § 1(a) inadmissibility/strike-out & § 1(b) WECL only
  | .committee, _ =>
    match inp.challengerDocKind with
    | .decision =>
      (.blockedCommitteeCannotOverride,
        Verdict.mkViol "Authority:Art28_1a_committee_inadmissibility_strikeout_cannot_override")
    | _ =>
      (.blockedCommitteeCannotOverride,
        Verdict.mkViol "Authority:Art28_1b_committee_wecl_only_cannot_override")

  -- 3. Pre-Protocol 11 Commission (1953-1999) cannot override any Court formation
  | .commission, .commission =>
    (.unresolvedCommissionDivergence,
      Verdict.mkOpenTexture (.custom "Authority:commission_peer_divergence_non_court_precedent"))
  | .commission, _ =>
    (.blockedPreP11Commission, Verdict.mkViol "Authority:pre_P11_commission_cannot_override_court")

  -- 4. Chamber (7 judges): Art. 29, Art. 30, Rule 72 § 2, Art. 28 § 2, P16 Art. 5
  | .chamber, .grandChamber =>
    (.blockedRelinquishmentRequired,
      Verdict.mkViol "Authority:Art30_Rule72_2_chamber_must_relinquish_to_grand_chamber")
  | .chamber, .plenaryCourt =>
    (.blockedRelinquishmentRequired,
      Verdict.mkViol "Authority:Art30_Rule72_2_chamber_cannot_depart_from_plenary_court")
  | .chamber, .advisoryOpinion =>
    -- Advisory opinion is non-binding under P16 Art. 5, so Chamber divergence is not a hard
    -- Art. 30 violation, but requires judicial assessment given Grand Chamber persuasive weight.
    (.unresolvedAdvisoryGuidanceDivergence,
      Verdict.mkOpenTexture (.custom "Authority:P16_Art5_advisory_opinion_persuasive_not_binding"))
  | .chamber, .chamber =>
    match inp.sameApplication with
    | .yes =>
      (.blockedFinalityViolation,
        Verdict.mkViol "Authority:Art43_chamber_cannot_overrule_chamber_same_application")
    | .no =>
      (.unresolvedChamberSplit,
        Verdict.mkOpenTexture (.custom "Authority:chamber_split_requires_grand_chamber_art30"))
    | .unknown =>
      (.insufficientFormationOrDateData,
        Verdict.mkMissing "Authority:same_application_fact_for_chamber_conflict")
  | .chamber, .committee =>
    match inp.sameApplication with
    | .yes =>
      (.blockedFinalityViolation,
        Verdict.mkViol "Authority:Art28_2_committee_judgment_final_same_application")
    | .no =>
      -- A Committee applies settled Court WECL; Chamber departure requires checking Art. 30 / Rule 72 § 2
      (.unresolvedWeclDepartureCheck,
        Verdict.mkOpenTexture (.custom "Authority:Art30_Rule72_2_verify_wecl_consistency_before_departure"))
    | .unknown =>
      (.insufficientFormationOrDateData,
        Verdict.mkMissing "Authority:same_application_fact_art28_2_finality")
  | .chamber, .commission =>
    match inp.sameApplication with
    | .yes =>
      checkStrictPostdating .chamber .commission inp.challengerDate inp.baselineDate
        "Authority:chronology_dates_fact"
        "Authority:court_judgment_must_postdate_commission_same_application"
    | .no =>
      checkCrossCaseHigherOverLower .chamber .commission inp.challengerDate inp.baselineDate inp.sameLegalIssue
    | .unknown =>
      (.insufficientFormationOrDateData,
        Verdict.mkMissing "Authority:same_application_fact_for_chamber_over_commission")

  -- 5. Supreme binding formations (Grand Chamber / Pre-1998 Plenary Court)
  | .grandChamber, .grandChamber
  | .grandChamber, .plenaryCourt
  | .plenaryCourt, .grandChamber
  | .plenaryCourt, .plenaryCourt =>
    match inp.sameApplication with
    | .yes =>
      (.blockedFinalityViolation,
        Verdict.mkViol "Authority:Art44_1_supreme_judgment_final_same_application")
    | .unknown =>
      (.insufficientFormationOrDateData,
        Verdict.mkMissing "Authority:same_application_fact_art44_1_finality")
    | .no =>
      match inp.sameLegalIssue with
      | .no =>
        (.inapplicableDistinctLegalIssues,
          Verdict.mkViol "Authority:distinct_legal_issues_no_precedent_conflict")
      | .unknown =>
        (.insufficientFormationOrDateData,
          Verdict.mkMissing "Authority:same_legal_issue_fact")
      | .yes =>
        checkStrictPostdating inp.challengerFormation inp.baselineFormation
          inp.challengerDate inp.baselineDate
          "Authority:supreme_chronology_dates_fact"
          "Authority:earlier_supreme_cannot_override_later_supreme"

  | .grandChamber, .advisoryOpinion
  | .plenaryCourt, .advisoryOpinion =>
    checkSupremeOverAdvisory inp.challengerFormation .advisoryOpinion
      inp.challengerDate inp.baselineDate inp.sameLegalIssue

  | .grandChamber, .chamber
  | .plenaryCourt, .chamber =>
    match inp.sameApplication with
    | .yes =>
      checkSameAppSupremeOverChamber inp.challengerFormation inp.challengerDocKind inp.baselineDocKind
        inp.sameApplicationProceeding inp.art43ReferralWithin3Months inp.challengerDate inp.baselineDate
    | .no =>
      checkCrossCaseHigherOverLower inp.challengerFormation .chamber
        inp.challengerDate inp.baselineDate inp.sameLegalIssue
    | .unknown =>
      (.insufficientFormationOrDateData,
        Verdict.mkMissing "Authority:same_application_fact_for_supreme_over_chamber")

  | .grandChamber, .committee
  | .plenaryCourt, .committee =>
    match inp.sameApplication with
    | .yes =>
      (.blockedFinalityViolation,
        Verdict.mkViol "Authority:Art28_2_committee_judgment_final_no_art43_referral")
    | .no =>
      checkCrossCaseHigherOverLower inp.challengerFormation .committee
        inp.challengerDate inp.baselineDate inp.sameLegalIssue
    | .unknown =>
      (.insufficientFormationOrDateData,
        Verdict.mkMissing "Authority:same_application_fact_art28_2_finality")

  | .grandChamber, .commission
  | .plenaryCourt, .commission =>
    match inp.sameApplication with
    | .yes =>
      checkStrictPostdating inp.challengerFormation .commission inp.challengerDate inp.baselineDate
        "Authority:chronology_dates_fact"
        "Authority:court_judgment_must_postdate_commission_same_application"
    | .no =>
      checkCrossCaseHigherOverLower inp.challengerFormation .commission
        inp.challengerDate inp.baselineDate inp.sameLegalIssue
    | .unknown =>
      (.insufficientFormationOrDateData,
        Verdict.mkMissing "Authority:same_application_fact_for_supreme_over_commission")

/-- Full precedent-authority evaluation combining institutional rules with strict
    calendar-validity and formation-era checks via `Verdict.and`. -/
def evalPrecedentAuthorityWithResolution (inp : PrecedentConflictInput) :
    AuthorityResolution × Verdict :=
  let vDate := validateDatesAndEras inp.challengerFormation inp.baselineFormation
    inp.challengerDate inp.baselineDate
  let (resCore, vCore) := resolvePrecedentCore inp
  let v := Verdict.and vDate vCore
  let res :=
    if vDate.status == .viol && (resCore == .supersedes || resCore == .prevailsInstitutionally || resCore == .prevailsOverNonBindingAdvisory || resCore == .insufficientFormationOrDateData) then
      .blockedAnachronisticFormationDate
    else if vDate.status == .undet && (resCore == .supersedes || resCore == .prevailsInstitutionally || resCore == .prevailsOverNonBindingAdvisory) then
      .insufficientFormationOrDateData
    else
      resCore
  (res, v)

def evalPrecedentAuthority (inp : PrecedentConflictInput) : Verdict :=
  (evalPrecedentAuthorityWithResolution inp).2

def resolvePrecedentAuthority (inp : PrecedentConflictInput) : AuthorityResolution :=
  (evalPrecedentAuthorityWithResolution inp).1

/-- Audit wrapper connecting `evalPrecedentAuthority` to `Echr.Core.Partial.AuditVerdict`. -/
def auditPrecedentAuthority (asserted : AssertedConclusion)
    (inp : PrecedentConflictInput) (internalContradictions : List String) :
    AuthorityResolution × AuditVerdict :=
  let (res, v) := evalPrecedentAuthorityWithResolution inp
  let thms : List String :=
    match res with
    | .blockedNonBindingAdvisory => ["advisory_opinion_never_legally_binding_override"]
    | .blockedNotPrimaryAuthority => ["secondary_advisory_summary_or_panel_never_primary_authority"]
    | .blockedCommitteeCannotOverride => ["committee_never_supersedes_any_precedent"]
    | .blockedPreP11Commission => ["commission_never_supersedes_court_judgment"]
    | .blockedRelinquishmentRequired => ["chamber_never_supersedes_supreme_court"]
    | .blockedFinalityViolation =>
      if inp.challengerFormation == .chamber && inp.baselineFormation == .chamber then
        ["chamber_cannot_overrule_chamber_same_application"]
      else
        ["final_judgment_same_application_never_overridden"]
    | .blockedNonReferralProceeding => ["art46_infringement_never_supersedes_chamber_merits"]
    | .blockedAnachronisticFormationDate => ["anachronistic_formation_date_always_violates"]
    | .unresolvedChamberSplit => ["chamber_split_never_auto_resolves"]
    | .unresolvedWeclDepartureCheck => ["chamber_over_committee_requires_wecl_check"]
    | _ => []
  (res, auditFromVerdict .applicable asserted v internalContradictions v.violations thms)

/-! ### 4. Universal Institutional Precedent Theorems -/

private theorem validateDatesAndEras_status_ne_conf (fc fb : FormationTier) (dc db : Option SimpleDate) :
    (validateDatesAndEras fc fb dc db).status = .sat ∨
    (validateDatesAndEras fc fb dc db).status = .undet ∨
    (validateDatesAndEras fc fb dc db).status = .viol := by
  unfold validateDatesAndEras
  cases dc with
  | none =>
    cases db with
    | none => left; rfl
    | some d2 =>
      cases h2 : d2.isValid
      · right; left; simp [h2, Verdict.and, StatusTag.and, Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet]
      · cases he2 : isWithinFormationEra fb d2
        · right; right; simp [h2, he2, Verdict.and, StatusTag.and, Verdict.mkSat, Verdict.mkViol]
        · left; simp [h2, he2, Verdict.and, StatusTag.and, Verdict.mkSat]
  | some d1 =>
    cases h1 : d1.isValid
    · cases db with
      | none =>
        right; left; simp [h1, Verdict.and, StatusTag.and, Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet]
      | some d2 =>
        cases h2 : d2.isValid
        · right; left; simp [h1, h2, Verdict.and, StatusTag.and, Verdict.mkMissing, Verdict.mkUndet]
        · cases he2 : isWithinFormationEra fb d2
          · right; right; simp [h1, h2, he2, Verdict.and, StatusTag.and, Verdict.mkMissing, Verdict.mkUndet, Verdict.mkViol]
          · right; left; simp [h1, h2, he2, Verdict.and, StatusTag.and, Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet]
    · cases he1 : isWithinFormationEra fc d1
      · cases db with
        | none =>
          right; right; simp [h1, he1, Verdict.and, StatusTag.and, Verdict.mkSat, Verdict.mkViol]
        | some d2 =>
          cases h2 : d2.isValid
          · right; right; simp [h1, he1, h2, Verdict.and, StatusTag.and, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]
          · cases he2 : isWithinFormationEra fb d2 <;>
              (right; right; simp [h1, he1, h2, he2, Verdict.and, StatusTag.and, Verdict.mkSat, Verdict.mkViol])
      · cases db with
        | none => left; simp [h1, he1, Verdict.and, StatusTag.and, Verdict.mkSat]
        | some d2 =>
          cases h2 : d2.isValid
          · right; left; simp [h1, he1, h2, Verdict.and, StatusTag.and, Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet]
          · cases he2 : isWithinFormationEra fb d2
            · right; right; simp [h1, he1, h2, he2, Verdict.and, StatusTag.and, Verdict.mkSat, Verdict.mkViol]
            · left; simp [h1, he1, h2, he2, Verdict.and, StatusTag.and, Verdict.mkSat]

private theorem eval_with_core_viol (inp : PrecedentConflictInput) (r : AuthorityResolution) (v : Verdict)
    (hCore : resolvePrecedentCore inp = (r, v))
    (hr1 : r ≠ .supersedes) (hr2 : r ≠ .prevailsInstitutionally)
    (hr3 : r ≠ .prevailsOverNonBindingAdvisory) (hr4 : r ≠ .insufficientFormationOrDateData)
    (hv : v.status = .viol) :
    resolvePrecedentAuthority inp = r ∧ (evalPrecedentAuthority inp).status = .viol := by
  have hb1 : (r == .supersedes) = false := beq_false_of_ne hr1
  have hb2 : (r == .prevailsInstitutionally) = false := beq_false_of_ne hr2
  have hb3 : (r == .prevailsOverNonBindingAdvisory) = false := beq_false_of_ne hr3
  have hb4 : (r == .insufficientFormationOrDateData) = false := beq_false_of_ne hr4
  rcases validateDatesAndEras_status_ne_conf inp.challengerFormation inp.baselineFormation
    inp.challengerDate inp.baselineDate with hsat | hund | hviol
  · constructor
    · simp [resolvePrecedentAuthority, evalPrecedentAuthorityWithResolution, hCore, hsat, hb1, hb2, hb3, hb4]
    · simp [evalPrecedentAuthority, evalPrecedentAuthorityWithResolution, hCore, Verdict.and, StatusTag.and, hsat, hv]
  · constructor
    · simp [resolvePrecedentAuthority, evalPrecedentAuthorityWithResolution, hCore, hund, hb1, hb2, hb3, hb4]
    · simp [evalPrecedentAuthority, evalPrecedentAuthorityWithResolution, hCore, Verdict.and, StatusTag.and, hund, hv]
  · constructor
    · simp [resolvePrecedentAuthority, evalPrecedentAuthorityWithResolution, hCore, hviol, hb1, hb2, hb3, hb4]
    · simp [evalPrecedentAuthority, evalPrecedentAuthorityWithResolution, hCore, Verdict.and, StatusTag.and, hviol, hv]

/-- Theorem 1 (Primary authority guard): Registry legal summaries and 5-judge panel
    request decisions NEVER supersede any precedent. -/
theorem secondary_advisory_summary_or_panel_never_primary_authority
    (inp : PrecedentConflictInput)
    (hSec : inp.challengerDocKind = .advisoryLegalSummary ∨
            inp.challengerDocKind = .advisoryRequestDecision) :
    resolvePrecedentAuthority inp = .blockedNotPrimaryAuthority ∧
    (evalPrecedentAuthority inp).status = .viol := by
  rcases hSec with h | h <;>
  exact eval_with_core_viol inp .blockedNotPrimaryAuthority
    (Verdict.mkViol "Authority:not_primary_judicial_authority")
    (by simp [resolvePrecedentCore, h]) (by decide) (by decide) (by decide) (by decide) rfl

/-- Theorem 2 (Protocol 16 Art. 5): A Grand Chamber Advisory Opinion text is legally
    non-binding and NEVER supersedes any classified precedent. -/
theorem advisory_opinion_never_legally_binding_override
    (inp : PrecedentConflictInput)
    (hChall : inp.challengerFormation = .advisoryOpinion)
    (hPrim : inp.challengerDocKind ≠ .advisoryLegalSummary ∧
             inp.challengerDocKind ≠ .advisoryRequestDecision)
    (hBase : inp.baselineFormation ≠ .unclassified) :
    resolvePrecedentAuthority inp = .blockedNonBindingAdvisory ∧
    (evalPrecedentAuthority inp).status = .viol := by
  have hb1 : (inp.challengerDocKind == .advisoryLegalSummary) = false := beq_false_of_ne hPrim.1
  have hb2 : (inp.challengerDocKind == .advisoryRequestDecision) = false := beq_false_of_ne hPrim.2
  cases hb : inp.baselineFormation with
  | unclassified => exact absurd hb hBase
  | grandChamber | plenaryCourt | chamber | advisoryOpinion | committee | commission =>
    exact eval_with_core_viol inp .blockedNonBindingAdvisory
      (Verdict.mkViol "Authority:P16_Art5_advisory_opinion_non_binding")
      (by simp [resolvePrecedentCore, hChall, hb, hb1, hb2])
      (by decide) (by decide) (by decide) (by decide) rfl

/-- Theorem 3 (Art. 28 § 1(a)-(b)): A 3-judge Committee (whether issuing an Art. 28 § 1(a)
    inadmissibility/strike-out decision or Art. 28 § 1(b) WECL judgment) NEVER supersedes
    any classified precedent. -/
theorem committee_never_supersedes_any_precedent
    (inp : PrecedentConflictInput)
    (hChall : inp.challengerFormation = .committee)
    (hPrim : inp.challengerDocKind ≠ .advisoryLegalSummary ∧
             inp.challengerDocKind ≠ .advisoryRequestDecision)
    (hBase : inp.baselineFormation ≠ .unclassified) :
    resolvePrecedentAuthority inp = .blockedCommitteeCannotOverride ∧
    (evalPrecedentAuthority inp).status = .viol := by
  have hb1 : (inp.challengerDocKind == .advisoryLegalSummary) = false := beq_false_of_ne hPrim.1
  have hb2 : (inp.challengerDocKind == .advisoryRequestDecision) = false := beq_false_of_ne hPrim.2
  cases hb : inp.baselineFormation with
  | unclassified => exact absurd hb hBase
  | grandChamber | plenaryCourt | chamber | advisoryOpinion | committee | commission =>
    cases hdk : inp.challengerDocKind with
    | advisoryLegalSummary => exact absurd hdk hPrim.1
    | advisoryRequestDecision => exact absurd hdk hPrim.2
    | decision =>
      exact eval_with_core_viol inp .blockedCommitteeCannotOverride
        (Verdict.mkViol "Authority:Art28_1a_committee_inadmissibility_strikeout_cannot_override")
        (by simp [resolvePrecedentCore, hChall, hb, hdk])
        (by decide) (by decide) (by decide) (by decide) rfl
    | judgment | advisoryOpinionText | unknownKind =>
      exact eval_with_core_viol inp .blockedCommitteeCannotOverride
        (Verdict.mkViol "Authority:Art28_1b_committee_wecl_only_cannot_override")
        (by simp [resolvePrecedentCore, hChall, hb, hdk])
        (by decide) (by decide) (by decide) (by decide) rfl

/-- Theorem 4 (Protocol 11): The former European Commission of Human Rights (1953-1999)
    NEVER supersedes any Court formation (`GC`, `PL_COURT`, `CH`, `AO`, `CM`). -/
theorem commission_never_supersedes_court_judgment
    (inp : PrecedentConflictInput)
    (hChall : inp.challengerFormation = .commission)
    (hPrim : inp.challengerDocKind ≠ .advisoryLegalSummary ∧
             inp.challengerDocKind ≠ .advisoryRequestDecision)
    (hCourt : inp.baselineFormation ≠ .commission ∧ inp.baselineFormation ≠ .unclassified) :
    resolvePrecedentAuthority inp = .blockedPreP11Commission ∧
    (evalPrecedentAuthority inp).status = .viol := by
  have hb1 : (inp.challengerDocKind == .advisoryLegalSummary) = false := beq_false_of_ne hPrim.1
  have hb2 : (inp.challengerDocKind == .advisoryRequestDecision) = false := beq_false_of_ne hPrim.2
  cases hb : inp.baselineFormation with
  | commission => exact absurd hb hCourt.1
  | unclassified => exact absurd hb hCourt.2
  | grandChamber | plenaryCourt | chamber | advisoryOpinion | committee =>
    exact eval_with_core_viol inp .blockedPreP11Commission
      (Verdict.mkViol "Authority:pre_P11_commission_cannot_override_court")
      (by simp [resolvePrecedentCore, hChall, hb, hb1, hb2])
      (by decide) (by decide) (by decide) (by decide) rfl

/-- Theorem 5 (Art. 30 & Rule 72 § 2): A 7-judge Chamber NEVER supersedes a Grand Chamber
    judgment or a pre-Protocol 11 Plenary Court judgment. -/
theorem chamber_never_supersedes_supreme_court
    (inp : PrecedentConflictInput)
    (hChall : inp.challengerFormation = .chamber)
    (hPrim : inp.challengerDocKind ≠ .advisoryLegalSummary ∧
             inp.challengerDocKind ≠ .advisoryRequestDecision)
    (hHigh : inp.baselineFormation = .grandChamber ∨ inp.baselineFormation = .plenaryCourt) :
    resolvePrecedentAuthority inp = .blockedRelinquishmentRequired ∧
    (evalPrecedentAuthority inp).status = .viol := by
  have hb1 : (inp.challengerDocKind == .advisoryLegalSummary) = false := beq_false_of_ne hPrim.1
  have hb2 : (inp.challengerDocKind == .advisoryRequestDecision) = false := beq_false_of_ne hPrim.2
  rcases hHigh with h | h
  · exact eval_with_core_viol inp .blockedRelinquishmentRequired
      (Verdict.mkViol "Authority:Art30_Rule72_2_chamber_must_relinquish_to_grand_chamber")
      (by simp [resolvePrecedentCore, hChall, h, hb1, hb2])
      (by decide) (by decide) (by decide) (by decide) rfl
  · exact eval_with_core_viol inp .blockedRelinquishmentRequired
      (Verdict.mkViol "Authority:Art30_Rule72_2_chamber_cannot_depart_from_plenary_court")
      (by simp [resolvePrecedentCore, hChall, h, hb1, hb2])
      (by decide) (by decide) (by decide) (by decide) rfl

/-- Theorem 6 (Art. 43 § 1): On the same application, one Chamber can NEVER overrule
    another Chamber judgment. -/
theorem chamber_cannot_overrule_chamber_same_application
    (inp : PrecedentConflictInput)
    (hChall : inp.challengerFormation = .chamber)
    (hBase : inp.baselineFormation = .chamber)
    (hSame : inp.sameApplication = .yes)
    (hPrim : inp.challengerDocKind ≠ .advisoryLegalSummary ∧
             inp.challengerDocKind ≠ .advisoryRequestDecision) :
    resolvePrecedentAuthority inp = .blockedFinalityViolation ∧
    (evalPrecedentAuthority inp).status = .viol := by
  have hb1 : (inp.challengerDocKind == .advisoryLegalSummary) = false := beq_false_of_ne hPrim.1
  have hb2 : (inp.challengerDocKind == .advisoryRequestDecision) = false := beq_false_of_ne hPrim.2
  exact eval_with_core_viol inp .blockedFinalityViolation
    (Verdict.mkViol "Authority:Art43_chamber_cannot_overrule_chamber_same_application")
    (by simp [resolvePrecedentCore, hChall, hBase, hSame, hb1, hb2])
    (by decide) (by decide) (by decide) (by decide) rfl

/-- Theorem 7 (Art. 30 & Art. 43): A conflict between two 7-judge Chambers NEVER
    auto-resolves to `.supersedes` or `.sat`. -/
theorem chamber_split_never_auto_resolves
    (inp : PrecedentConflictInput)
    (hChall : inp.challengerFormation = .chamber)
    (hBase : inp.baselineFormation = .chamber) :
    resolvePrecedentAuthority inp ≠ .supersedes ∧
    (evalPrecedentAuthority inp).status ≠ .sat := by
  cases hdk : inp.challengerDocKind with
  | advisoryLegalSummary =>
    have h := secondary_advisory_summary_or_panel_never_primary_authority inp (Or.inl hdk)
    exact ⟨by rw [h.1]; decide, by rw [h.2]; decide⟩
  | advisoryRequestDecision =>
    have h := secondary_advisory_summary_or_panel_never_primary_authority inp (Or.inr hdk)
    exact ⟨by rw [h.1]; decide, by rw [h.2]; decide⟩
  | judgment | decision | advisoryOpinionText | unknownKind =>
    rcases validateDatesAndEras_status_ne_conf .chamber .chamber inp.challengerDate inp.baselineDate with hsat | hund | hviol
    · cases hsa : inp.sameApplication <;>
      constructor <;>
      simp [resolvePrecedentAuthority, evalPrecedentAuthority, evalPrecedentAuthorityWithResolution,
            resolvePrecedentCore, hChall, hBase, hdk, hsa, hsat, Verdict.and, StatusTag.and,
            Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkMissing, Verdict.mkUndet]
    · cases hsa : inp.sameApplication <;>
      constructor <;>
      simp [resolvePrecedentAuthority, evalPrecedentAuthority, evalPrecedentAuthorityWithResolution,
            resolvePrecedentCore, hChall, hBase, hdk, hsa, hund, Verdict.and, StatusTag.and,
            Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkMissing, Verdict.mkUndet]
    · cases hsa : inp.sameApplication <;>
      constructor <;>
      simp [resolvePrecedentAuthority, evalPrecedentAuthority, evalPrecedentAuthorityWithResolution,
            resolvePrecedentCore, hChall, hBase, hdk, hsa, hviol, Verdict.and, StatusTag.and,
            Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkMissing, Verdict.mkUndet]

/-- Theorem 8 (Art. 30 / Rule 72 § 2 WECL guard): Cross-case, a 7-judge Chamber departing
    from a 3-judge Committee NEVER auto-resolves to `.supersedes` or `.sat`. -/
theorem chamber_over_committee_requires_wecl_check
    (inp : PrecedentConflictInput)
    (hChall : inp.challengerFormation = .chamber)
    (hBase : inp.baselineFormation = .committee) :
    resolvePrecedentAuthority inp ≠ .supersedes ∧
    (evalPrecedentAuthority inp).status ≠ .sat := by
  cases hdk : inp.challengerDocKind with
  | advisoryLegalSummary =>
    have h := secondary_advisory_summary_or_panel_never_primary_authority inp (Or.inl hdk)
    exact ⟨by rw [h.1]; decide, by rw [h.2]; decide⟩
  | advisoryRequestDecision =>
    have h := secondary_advisory_summary_or_panel_never_primary_authority inp (Or.inr hdk)
    exact ⟨by rw [h.1]; decide, by rw [h.2]; decide⟩
  | judgment | decision | advisoryOpinionText | unknownKind =>
    rcases validateDatesAndEras_status_ne_conf .chamber .committee inp.challengerDate inp.baselineDate with hsat | hund | hviol
    · cases hsa : inp.sameApplication <;>
      constructor <;>
      simp [resolvePrecedentAuthority, evalPrecedentAuthority, evalPrecedentAuthorityWithResolution,
            resolvePrecedentCore, hChall, hBase, hdk, hsa, hsat, Verdict.and, StatusTag.and,
            Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkMissing, Verdict.mkUndet]
    · cases hsa : inp.sameApplication <;>
      constructor <;>
      simp [resolvePrecedentAuthority, evalPrecedentAuthority, evalPrecedentAuthorityWithResolution,
            resolvePrecedentCore, hChall, hBase, hdk, hsa, hund, Verdict.and, StatusTag.and,
            Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkMissing, Verdict.mkUndet]
    · cases hsa : inp.sameApplication <;>
      constructor <;>
      simp [resolvePrecedentAuthority, evalPrecedentAuthority, evalPrecedentAuthorityWithResolution,
            resolvePrecedentCore, hChall, hBase, hdk, hsa, hviol, Verdict.and, StatusTag.and,
            Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkMissing, Verdict.mkUndet]

/-- Theorem 9 (Art. 28 § 2 & Art. 44 § 1): On the same application, a final Committee,
    Grand Chamber, or Plenary Court judgment can NEVER be overridden. -/
theorem final_judgment_same_application_never_overridden
    (inp : PrecedentConflictInput)
    (hFinal : inp.baselineFormation = .committee ∨
              inp.baselineFormation = .grandChamber ∨
              inp.baselineFormation = .plenaryCourt)
    (hChall : inp.challengerFormation ≠ .unclassified)
    (hSame : inp.sameApplication = .yes) :
    resolvePrecedentAuthority inp ≠ .supersedes ∧
    (evalPrecedentAuthority inp).status = .viol := by
  cases hdk : inp.challengerDocKind with
  | advisoryLegalSummary =>
    have h := secondary_advisory_summary_or_panel_never_primary_authority inp (Or.inl hdk)
    exact ⟨by rw [h.1]; decide, h.2⟩
  | advisoryRequestDecision =>
    have h := secondary_advisory_summary_or_panel_never_primary_authority inp (Or.inr hdk)
    exact ⟨by rw [h.1]; decide, h.2⟩
  | judgment | decision | advisoryOpinionText | unknownKind =>
    rcases validateDatesAndEras_status_ne_conf inp.challengerFormation inp.baselineFormation
      inp.challengerDate inp.baselineDate with hsat | hund | hviol
    · rcases hFinal with hb | hb | hb <;>
      cases hc : inp.challengerFormation with
      | unclassified => exact absurd hc hChall
      | grandChamber | plenaryCourt | chamber | advisoryOpinion | committee | commission =>
        constructor <;>
        simp [resolvePrecedentAuthority, evalPrecedentAuthority, evalPrecedentAuthorityWithResolution,
              resolvePrecedentCore, hc, hb, hdk, hSame, Verdict.and, StatusTag.and, Verdict.mkViol] at hsat ⊢ <;>
        simp [hsat]
    · rcases hFinal with hb | hb | hb <;>
      cases hc : inp.challengerFormation with
      | unclassified => exact absurd hc hChall
      | grandChamber | plenaryCourt | chamber | advisoryOpinion | committee | commission =>
        constructor <;>
        simp [resolvePrecedentAuthority, evalPrecedentAuthority, evalPrecedentAuthorityWithResolution,
              resolvePrecedentCore, hc, hb, hdk, hSame, Verdict.and, StatusTag.and, Verdict.mkViol] at hund ⊢ <;>
        simp [hund]
    · rcases hFinal with hb | hb | hb <;>
      cases hc : inp.challengerFormation with
      | unclassified => exact absurd hc hChall
      | grandChamber | plenaryCourt | chamber | advisoryOpinion | committee | commission =>
        constructor <;>
        simp [resolvePrecedentAuthority, evalPrecedentAuthority, evalPrecedentAuthorityWithResolution,
              resolvePrecedentCore, hc, hb, hdk, hSame, Verdict.and, StatusTag.and, Verdict.mkViol] at hviol ⊢ <;>
        simp [hviol]

/-- Theorem 10 (Art. 46 § 4 Infringement Guard — *Ilgar Mammadov* / *Kavala*):
    An Art. 46 § 4 infringement judgment (or Art. 41 / Rule 79-80 / admissibility proceeding)
    on the same application NEVER supersedes the earlier Chamber merits judgment. -/
theorem art46_infringement_never_supersedes_chamber_merits
    (inp : PrecedentConflictInput)
    (hChall : inp.challengerFormation = .grandChamber)
    (hBase : inp.baselineFormation = .chamber)
    (hSame : inp.sameApplication = .yes)
    (hProc : inp.sameApplicationProceeding = .art46Infringement ∨
             inp.sameApplicationProceeding = .art41JustSatisfaction ∨
             inp.sameApplicationProceeding = .revisionOrInterpretation ∨
             inp.sameApplicationProceeding = .admissibilityVsMerits)
    (hPrim : inp.challengerDocKind ≠ .advisoryLegalSummary ∧
             inp.challengerDocKind ≠ .advisoryRequestDecision) :
    resolvePrecedentAuthority inp = .blockedNonReferralProceeding ∧
    (evalPrecedentAuthority inp).status = .viol := by
  have hb1 : (inp.challengerDocKind == .advisoryLegalSummary) = false := beq_false_of_ne hPrim.1
  have hb2 : (inp.challengerDocKind == .advisoryRequestDecision) = false := beq_false_of_ne hPrim.2
  rcases hProc with hp | hp | hp | hp
  · exact eval_with_core_viol inp .blockedNonReferralProceeding
      (Verdict.mkViol "Authority:Art46_4_infringement_judgment_does_not_supersede_merits")
      (by simp [resolvePrecedentCore, checkSameAppSupremeOverChamber, hChall, hBase, hSame, hp, hb1, hb2])
      (by decide) (by decide) (by decide) (by decide) rfl
  · exact eval_with_core_viol inp .blockedNonReferralProceeding
      (Verdict.mkViol "Authority:Art41_just_satisfaction_supplements_not_supersedes")
      (by simp [resolvePrecedentCore, checkSameAppSupremeOverChamber, hChall, hBase, hSame, hp, hb1, hb2])
      (by decide) (by decide) (by decide) (by decide) rfl
  · exact eval_with_core_viol inp .blockedNonReferralProceeding
      (Verdict.mkViol "Authority:Rule79_80_distinct_extraordinary_proceeding")
      (by simp [resolvePrecedentCore, checkSameAppSupremeOverChamber, hChall, hBase, hSame, hp, hb1, hb2])
      (by decide) (by decide) (by decide) (by decide) rfl
  · exact eval_with_core_viol inp .blockedNonReferralProceeding
      (Verdict.mkViol "Authority:distinct_admissibility_and_merits_stages")
      (by simp [resolvePrecedentCore, checkSameAppSupremeOverChamber, hChall, hBase, hSame, hp, hb1, hb2])
      (by decide) (by decide) (by decide) (by decide) rfl

private theorem checkStrictPostdating_ne_conf (fc fb : FormationTier) (dc db : Option SimpleDate) (m v : String) :
    (checkStrictPostdating fc fb dc db m v).2.status ≠ .conf := by
  unfold checkStrictPostdating
  cases dc with
  | none => simp [Verdict.mkMissing, Verdict.mkUndet]
  | some d1 =>
    cases db with
    | none => simp [Verdict.mkMissing, Verdict.mkUndet]
    | some d2 =>
      cases h1 : d1.isValid <;> cases h2 : d2.isValid <;>
      cases he1 : isWithinFormationEra fc d1 <;> cases he2 : isWithinFormationEra fb d2 <;>
      cases hlt : d2.lt d1 <;>
        simp [h1, h2, he1, he2, hlt, Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]

private theorem checkCrossCaseHigherOverLower_ne_conf (fc fb : FormationTier) (dc db : Option SimpleDate) (sli : TriBool) :
    (checkCrossCaseHigherOverLower fc fb dc db sli).2.status ≠ .conf := by
  unfold checkCrossCaseHigherOverLower
  cases sli with
  | no => simp [Verdict.mkViol]
  | unknown => simp [Verdict.mkMissing, Verdict.mkUndet]
  | yes =>
    cases dc with
    | none => simp [Verdict.mkMissing, Verdict.mkUndet]
    | some d1 =>
      cases db with
      | none => simp [Verdict.mkMissing, Verdict.mkUndet]
      | some d2 =>
        cases h1 : d1.isValid <;> cases h2 : d2.isValid <;>
        cases he1 : isWithinFormationEra fc d1 <;> cases he2 : isWithinFormationEra fb d2 <;>
        cases hlt : d2.lt d1 <;>
          simp [h1, h2, he1, he2, hlt, Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]

private theorem checkSupremeOverAdvisory_ne_conf (fc fb : FormationTier) (dc db : Option SimpleDate) (sli : TriBool) :
    (checkSupremeOverAdvisory fc fb dc db sli).2.status ≠ .conf := by
  unfold checkSupremeOverAdvisory
  cases sli with
  | no => simp [Verdict.mkViol]
  | unknown => simp [Verdict.mkMissing, Verdict.mkUndet]
  | yes =>
    cases dc with
    | none => simp [Verdict.mkMissing, Verdict.mkUndet]
    | some d1 =>
      cases db with
      | none => simp [Verdict.mkMissing, Verdict.mkUndet]
      | some d2 =>
        cases h1 : d1.isValid <;> cases h2 : d2.isValid <;>
        cases he1 : isWithinFormationEra fc d1 <;> cases he2 : isWithinFormationEra fb d2 <;>
          simp [h1, h2, he1, he2, Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]

private theorem checkSameAppSupremeOverChamber_ne_conf
    (fc : FormationTier) (dkc dkb : DocumentKind) (proc : SameApplicationProceeding)
    (w3 : TriBool) (dc db : Option SimpleDate) :
    (checkSameAppSupremeOverChamber fc dkc dkb proc w3 dc db).2.status ≠ .conf := by
  unfold checkSameAppSupremeOverChamber
  cases proc with
  | art46Infringement | art41JustSatisfaction | revisionOrInterpretation | admissibilityVsMerits =>
    simp [Verdict.mkViol]
  | unknownProceeding =>
    simp [Verdict.mkMissing, Verdict.mkUndet]
  | art43GrandChamberReferral =>
    cases hfc : (fc != .grandChamber)
    · cases hdec : (dkc == .decision || dkb == .decision)
      · cases w3 with
        | no => simp [Verdict.mkViol]
        | unknown => simp [Verdict.mkMissing, Verdict.mkUndet]
        | yes =>
          cases dc with
          | none => simp [Verdict.mkMissing, Verdict.mkUndet]
          | some d1 => cases db with
            | none => simp [Verdict.mkMissing, Verdict.mkUndet]
            | some d2 =>
              cases h1 : d1.isValid <;> cases h2 : d2.isValid <;>
              cases he1 : isWithinFormationEra .grandChamber d1 <;>
              cases he2 : isWithinFormationEra .chamber d2 <;>
              cases hp11 : protocol11CutoffDate.le d1 <;>
              cases hp11b : protocol11CutoffDate.le d2 <;>
              cases hlt : d2.lt d1 <;>
                simp [h1, h2, he1, he2, hp11, hp11b, hlt, Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]
      · simp [Verdict.mkViol]
    · simp [Verdict.mkViol]
  | preP11Rule51Relinquishment =>
    cases dc with
    | none => simp [Verdict.mkMissing, Verdict.mkUndet]
    | some d1 => cases db with
      | none => simp [Verdict.mkMissing, Verdict.mkUndet]
      | some d2 =>
        cases h1 : d1.isValid <;> cases h2 : d2.isValid <;>
        cases he1 : isWithinFormationEra fc d1 <;>
        cases he2 : isWithinFormationEra .chamber d2 <;>
        cases hp1 : d1.le plenaryCourtEndDate <;> cases hp2 : d2.le plenaryCourtEndDate <;>
        cases hlt : d2.lt d1 <;>
          simp [h1, h2, he1, he2, hp1, hp2, hlt, Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]

private theorem resolvePrecedentCore_ne_conf (inp : PrecedentConflictInput) :
    (resolvePrecedentCore inp).2.status ≠ .conf := by
  cases inp with
  | mk fc fb dc db dkc dkb sa proc w3 sli =>
    unfold resolvePrecedentCore
    cases hsec : (dkc == .advisoryLegalSummary || dkc == .advisoryRequestDecision)
    · dsimp only [Bool.false_eq_true, ↓reduceIte]
      cases fc <;> cases fb <;>
        try (simp [Verdict.mkViol, Verdict.mkMissing, Verdict.mkOpenTexture, Verdict.mkUndet]; done)
      all_goals try (cases dkc <;> simp [Verdict.mkViol]; done)
      all_goals try (exact checkSupremeOverAdvisory_ne_conf _ _ _ _ _)
      all_goals (
        cases sa <;>
        try (simp [Verdict.mkViol, Verdict.mkMissing, Verdict.mkOpenTexture, Verdict.mkUndet]; done)
        all_goals try (exact checkStrictPostdating_ne_conf _ _ _ _ _ _)
        all_goals try (exact checkCrossCaseHigherOverLower_ne_conf _ _ _ _ _)
        all_goals try (exact checkSameAppSupremeOverChamber_ne_conf _ _ _ _ _ _ _)
        all_goals (
          cases sli <;>
          try (simp [Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]; done)
          exact checkStrictPostdating_ne_conf _ _ _ _ _ _
        )
      )
    · simp [Verdict.mkViol]

/-- Theorem 11 (Institutional Era Guard): Any valid calendar date outside its formation's
    historical institutional era (e.g. Plenary Court after 1998-10-31, Grand Chamber before
    1994-01-01, Chamber before 1959-01-21) ALWAYS produces `.viol` (never `.sat`). -/
theorem anachronistic_formation_date_always_violates
    (inp : PrecedentConflictInput)
    (hAna : (match inp.challengerDate with
             | some d => d.isValid = true ∧ isWithinFormationEra inp.challengerFormation d = false
             | none => False) ∨
            (match inp.baselineDate with
             | some d => d.isValid = true ∧ isWithinFormationEra inp.baselineFormation d = false
             | none => False)) :
    (evalPrecedentAuthority inp).status = .viol := by
  have hdv : (validateDatesAndEras inp.challengerFormation inp.baselineFormation
              inp.challengerDate inp.baselineDate).status = .viol := by
    unfold validateDatesAndEras
    rcases hAna with h1 | h2
    · cases hdc : inp.challengerDate with
      | none => rw [hdc] at h1; exact False.elim h1
      | some d1 =>
        rw [hdc] at h1
        cases hdb : inp.baselineDate with
        | none =>
          simp [h1.1, h1.2, Verdict.and, StatusTag.and, Verdict.mkSat, Verdict.mkViol]
        | some d2 =>
          cases hv2 : d2.isValid
          · simp [h1.1, h1.2, hv2, Verdict.and, StatusTag.and, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]
          · cases he2 : isWithinFormationEra inp.baselineFormation d2 <;>
              simp [h1.1, h1.2, hv2, he2, Verdict.and, StatusTag.and, Verdict.mkSat, Verdict.mkViol]
    · cases hdb : inp.baselineDate with
      | none => rw [hdb] at h2; exact False.elim h2
      | some d2 =>
        rw [hdb] at h2
        cases hdc : inp.challengerDate with
        | none =>
          simp [h2.1, h2.2, Verdict.and, StatusTag.and, Verdict.mkSat, Verdict.mkViol]
        | some d1 =>
          cases hv1 : d1.isValid
          · simp [h2.1, h2.2, hv1, Verdict.and, StatusTag.and, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]
          · cases he1 : isWithinFormationEra inp.challengerFormation d1 <;>
              simp [h2.1, h2.2, hv1, he1, Verdict.and, StatusTag.and, Verdict.mkSat, Verdict.mkViol]
  have hCoreNeConf := resolvePrecedentCore_ne_conf inp
  unfold evalPrecedentAuthority evalPrecedentAuthorityWithResolution
  rw [Verdict.and_status_eq, hdv]
  cases hc : (resolvePrecedentCore inp).2.status
  · rfl
  · rfl
  · rfl
  · exact absurd hc hCoreNeConf

/-- Theorem 12 (Exact information-order monotonicity over `sameApplication`):
    Refining `sameApplication` from `.unknown` to `.yes` or `.no` NEVER flips a
    definite `.sat` or `.viol` verdict. -/
theorem evalPrecedentAuthority_monotone_sameApplication
    (fc fb : FormationTier) (dc db : Option SimpleDate)
    (dkc dkb : DocumentKind) (proc : SameApplicationProceeding)
    (w3 sli : TriBool) (sa1 sa2 : TriBool) (hsa : TriBool.infoLe sa1 sa2) :
    StatusTag.infoLe
      (evalPrecedentAuthority ⟨fc, fb, dc, db, dkc, dkb, sa1, proc, w3, sli⟩).status
      (evalPrecedentAuthority ⟨fc, fb, dc, db, dkc, dkb, sa2, proc, w3, sli⟩).status := by
  suffices hCore : StatusTag.infoLe
      (resolvePrecedentCore ⟨fc, fb, dc, db, dkc, dkb, sa1, proc, w3, sli⟩).2.status
      (resolvePrecedentCore ⟨fc, fb, dc, db, dkc, dkb, sa2, proc, w3, sli⟩).2.status by
    unfold evalPrecedentAuthority evalPrecedentAuthorityWithResolution
    exact Verdict.and_status_monotone (StatusTag.infoLe_refl _) hCore
  cases sa1 <;> cases sa2 <;> simp [TriBool.infoLe] at hsa
  · exact StatusTag.infoLe_refl _
  · exact StatusTag.infoLe_refl _
  · cases dkc <;> cases fc <;> cases fb <;>
      try exact StatusTag.infoLe_refl _
    all_goals simp [resolvePrecedentCore, Verdict.mkMissing, Verdict.mkUndet, StatusTag.infoLe]
  · cases dkc <;> cases fc <;> cases fb <;>
      try exact StatusTag.infoLe_refl _
    all_goals simp [resolvePrecedentCore, Verdict.mkMissing, Verdict.mkUndet, StatusTag.infoLe]
  · exact StatusTag.infoLe_refl _

/-- Theorem 13 (Canonical ECtHR institutional landmarks verified by kernel):
    - *Salduz* [GC] (2008) supersedes *Salduz* Chamber (2007) ONLY with verified Art. 43 referral & 3-month window;
    - *Ilgar Mammadov* [GC] (2019, Art. 46 § 4) does NOT supersede *Ilgar Mammadov* Chamber (2014);
    - *Soering* (1989 Plenary Court) vs *Kavala* (2019 Chamber) with unknown `sameLegalIssue` fails closed;
    - Anachronistic `PL_COURT 2025 / GC 2020` and `GC 1000 / CH 0999` both violate;
    - Earlier *Salduz* [GC] (2008) prevails over later non-binding Advisory Opinion (2019) on same issue;
    - *Chamber* vs *Advisory Opinion* yields open-texture `unresolvedAdvisoryGuidanceDivergence` (not hard `.viol`). -/
theorem landmark_institutional_authority_checks :
    resolvePrecedentAuthority
      ⟨.grandChamber, .chamber, some ⟨2008, 11, 27⟩, some ⟨2007, 4, 26⟩,
        .judgment, .judgment, .yes, .art43GrandChamberReferral, .yes, .yes⟩ = .supersedes ∧
    resolvePrecedentAuthority
      ⟨.grandChamber, .chamber, some ⟨2019, 5, 29⟩, some ⟨2014, 5, 22⟩,
        .judgment, .judgment, .yes, .art46Infringement, .unknown, .unknown⟩ = .blockedNonReferralProceeding ∧
    resolvePrecedentAuthority
      ⟨.plenaryCourt, .chamber, some ⟨1989, 7, 7⟩, some ⟨2019, 12, 10⟩,
        .judgment, .judgment, .no, .unknownProceeding, .unknown, .unknown⟩ = .insufficientFormationOrDateData ∧
    resolvePrecedentAuthority
      ⟨.plenaryCourt, .grandChamber, some ⟨2025, 1, 1⟩, some ⟨2020, 1, 1⟩,
        .judgment, .judgment, .no, .unknownProceeding, .unknown, .yes⟩ = .blockedAnachronisticFormationDate ∧
    resolvePrecedentAuthority
      ⟨.grandChamber, .advisoryOpinion, some ⟨2008, 11, 27⟩, some ⟨2019, 4, 10⟩,
        .judgment, .advisoryOpinionText, .no, .unknownProceeding, .unknown, .yes⟩ = .prevailsOverNonBindingAdvisory ∧
    resolvePrecedentAuthority
      ⟨.chamber, .advisoryOpinion, some ⟨2024, 5, 1⟩, some ⟨2019, 4, 10⟩,
        .judgment, .advisoryOpinionText, .no, .unknownProceeding, .unknown, .yes⟩ = .unresolvedAdvisoryGuidanceDivergence ∧
    resolvePrecedentAuthority
      ⟨.committee, .grandChamber, some ⟨2024, 1, 15⟩, some ⟨2008, 11, 27⟩,
        .judgment, .judgment, .no, .unknownProceeding, .unknown, .yes⟩ = .blockedCommitteeCannotOverride := by
  decide

/-! ### 6. Out-of-Scope Institutional Body Guard (Non-ECHR Treaty Bodies & External Organs) -/

/-- Institutional body scope distinguishing Convention organs (`echrFormation`) from external
    international or domestic bodies (e.g., UN Human Rights Committee views under ICCPR Optional
    Protocol, UN CAT decisions, or domestic constitutional courts) that lie OUTSIDE the ECHR
    institutional hierarchy (Arts. 28, 30, 43, 44, 46, P16). -/
inductive ExternalAuthorityBody where
  | echrFormation (tier : FormationTier)
  | unHumanRightsCommitteeView
  | unCatCommitteeDecision
  | domesticConstitutionalCourt
  | otherNonConventionBody (label : String)
  deriving DecidableEq, Repr

def ExternalAuthorityBody.toCode : ExternalAuthorityBody → String
  | .echrFormation tier          => tier.toCode
  | .unHumanRightsCommitteeView  => "un_hrc_view"
  | .unCatCommitteeDecision      => "un_cat_decision"
  | .domesticConstitutionalCourt => "domestic_constitutional_court"
  | .otherNonConventionBody lbl  => "non_echr:" ++ lbl

def ExternalAuthorityBody.isConventionOrgan : ExternalAuthorityBody → Bool
  | .echrFormation _ => true
  | _                => false

/-- Outcome of institutional authority checking with explicit Convention-organ scope guard. -/
inductive ScopedAuthorityOutcome where
  | echrResolved (res : AuthorityResolution) (verdict : Verdict)
  | outOfScopeNonEchrBody (challengerBodyCode baselineBodyCode : String) (verdict : Verdict)
  deriving Repr

/-- Evaluate institutional precedent authority while explicitly rejecting non-Convention organs
    (such as UN Human Rights Committee Views) so they are NEVER assigned an ECHR binding tier
    or override status (`supersedes` / `prevailsInstitutionally`). -/
def evaluateAuthorityWithBodyScope
    (challengerBody baselineBody : ExternalAuthorityBody)
    (inp : PrecedentConflictInput) : ScopedAuthorityOutcome :=
  match challengerBody, baselineBody with
  | .echrFormation fc, .echrFormation fb =>
    let synced : PrecedentConflictInput := {
      inp with
      challengerFormation := fc
      baselineFormation := fb
    }
    let (res, v) := evalPrecedentAuthorityWithResolution synced
    .echrResolved res v
  | cb, bb =>
    .outOfScopeNonEchrBody cb.toCode bb.toCode
      (Verdict.mkViol "Authority:non_echr_body_out_of_convention_hierarchy")

/-- **Theorem 14 (UN Human Rights Committee Views Never Enter ECHR Binding Tiers)**:
    Keeping identical facts, dates, and `sameLegalIssue`, replacing the challenger body with
    `unHumanRightsCommitteeView` ALWAYS yields `.outOfScopeNonEchrBody` with `.viol` — NEVER
    `.echrResolved .supersedes _` or `.echrResolved .prevailsInstitutionally _`. -/
theorem un_hrc_view_never_assigned_echr_binding_tier
    (baselineBody : ExternalAuthorityBody) (inp : PrecedentConflictInput) :
    evaluateAuthorityWithBodyScope .unHumanRightsCommitteeView baselineBody inp =
      .outOfScopeNonEchrBody "un_hrc_view" baselineBody.toCode
        (Verdict.mkViol "Authority:non_echr_body_out_of_convention_hierarchy") := by
  cases baselineBody <;> rfl

/-- **Theorem 15 (Any Non-Convention Challenger or Baseline Is Flagged Out of Scope)**:
    Whenever either `challengerBody` or `baselineBody` is not a Convention organ,
    `evaluateAuthorityWithBodyScope` ALWAYS returns `.outOfScopeNonEchrBody` with `.viol`. -/
theorem non_convention_body_always_out_of_scope
    (cb bb : ExternalAuthorityBody) (inp : PrecedentConflictInput)
    (hOut : cb.isConventionOrgan = false ∨ bb.isConventionOrgan = false) :
    ∃ v, evaluateAuthorityWithBodyScope cb bb inp =
      .outOfScopeNonEchrBody cb.toCode bb.toCode v ∧ v.status = .viol := by
  cases cb <;> cases bb <;> simp [ExternalAuthorityBody.isConventionOrgan] at hOut
  all_goals exact ⟨Verdict.mkViol "Authority:non_echr_body_out_of_convention_hierarchy", rfl, rfl⟩

/-- **Theorem 16 (Convention Organs Delegate Faithfully to `evalPrecedentAuthorityWithResolution`)**:
    When both bodies are genuine ECHR formations matching `inp`, `evaluateAuthorityWithBodyScope`
    reproduces `evalPrecedentAuthorityWithResolution inp` identically. -/
theorem echr_bodies_delegate_exactly_to_authority
    (inp : PrecedentConflictInput) :
    evaluateAuthorityWithBodyScope
      (.echrFormation inp.challengerFormation)
      (.echrFormation inp.baselineFormation) inp =
      let r := evalPrecedentAuthorityWithResolution inp
      .echrResolved r.1 r.2 := by
  rfl

end Echr.Core.Authority

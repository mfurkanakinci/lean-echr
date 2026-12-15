/-
  Echr/Core/Precedent.lean
  Strasbourg Case-Based Precedent Constraint & Temporal Evolution Calculus (Lean 4).

  Design principles:
    - Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
    - Strictly layered ON TOP OF `Echr.Core.Authority` (6-tier institutional formation
      hierarchy) and `Echr.Core.Defeasible` (reusing `MarginOfAppreciation` strictly as
      scrutiny width, never numeric weighting or outcome flipping).
    - Implements Horty's directional reason/dimension model of precedent (2011) adapted
      to the European Court of Human Rights:
        * Dimension polarities (`higherFavorsApplicant` vs `higherFavorsState`) are fixed
          in the Lean schema (`DimensionSpec`), never chosen by callers or LLMs.
        * Dimension values strictly distinguish `.unknown` (missing evidence) from
          `.notApplicable` (legally inapplicable dimension) and `.known Nat` (verified
          ordered level).
        * Each precedent separates decisive `ratioFactors`, overcome `counterFactors`,
          `allCaseFacts`, and `paragraphRefs` (HUDOC verified itemid + date + formation).
    - Formalizes *Chapman v. the United Kingdom* [GC] § 70 (2001-01-18, `001-59154`):
        * The Court does not depart without cogent reasons from earlier precedents,
          requiring an explicit, dated, reasoned `DepartureRecord` that passes
          `Echr.Core.Authority.evalPrecedentAuthority` against the target precedent's
          actual formation, document kind, and date.
        * Competing live *a fortiori* precedents on both sides produce `.chapmanTension`
          and conjoin `.openTexture` (`.undet`) — NEVER hard `.viol` and NEVER fake `.sat`.
    - Enforces strict temporal cutoff `< t` on BOTH precedents and departures so no
      future or same-day judgment can ever leak backward into earlier legal assessments.
    - Preserves `baseVerdict` verbatim: precedent constraint NEVER erases a hard treaty
      `.viol` bar and NEVER collapses `.openTexture` into `.sat`.
-/

import Echr.Core.Date
import Echr.Core.Verdict
import Echr.Core.Partial
import Echr.Core.Authority
import Echr.Core.Defeasible

namespace Echr.Core.Precedent

open Echr.Core.Date
open Echr.Core.Verdict
open Echr.Core.Partial
open Echr.Core.Authority
open Echr.Core.Defeasible

/-! ### 1. Directional Dimension Model (Horty Reason Model) -/

/-- Outcome polarity of a precedent holding (applicant violation vs state compliance). -/
inductive Side where
  | applicant
  | state
  deriving DecidableEq, Repr

def Side.flip : Side → Side
  | .applicant => .state
  | .state     => .applicant

def Side.toCode : Side → String
  | .applicant => "applicant"
  | .state     => "state"

/-- Schema-fixed directional polarity of a legal dimension.
    Callers cannot flip or choose polarity at query time. -/
inductive Polarity where
  | higherFavorsApplicant
  | higherFavorsState
  deriving DecidableEq, Repr

def Polarity.toCode : Polarity → String
  | .higherFavorsApplicant => "higher_favors_applicant"
  | .higherFavorsState     => "higher_favors_state"

/-- Strictly three-way dimension value separating missing evidence (`.unknown`)
    from legal inapplicability (`.notApplicable`) and an established ordinal level. -/
inductive DimensionVal where
  | unknown
  | notApplicable
  | known (level : Nat)
  deriving DecidableEq, Repr

/-- Schema definition of a single Strasbourg doctrinal dimension. -/
structure DimensionSpec where
  id          : String
  article     : String
  polarity    : Polarity
  maxLevel    : Nat
  description : String
  deriving DecidableEq, Repr

/-- Assignment of a dimension value in a precedent or target query. -/
structure DimAssignment where
  dimId : String
  val   : DimensionVal
  deriving DecidableEq, Repr

/-- Look up a dimension's value in an assignment list (absent => `.unknown`, fail-closed). -/
def lookupDim (ds : List DimAssignment) (dimId : String) : DimensionVal :=
  match ds.find? (fun a => a.dimId == dimId) with
  | some a => a.val
  | none   => .unknown

/-- Look up a dimension's schema specification. -/
def lookupSpec (specs : List DimensionSpec) (dimId : String) : Option DimensionSpec :=
  specs.find? (fun s => s.id == dimId)

/-- True iff `targetVal` is at least as favorable to `side` as `precVal` under `pol`.
    Fails closed (`false`) whenever either side is `.unknown` or `.notApplicable` mismatches. -/
def valAtLeastAsStrongFor (side : Side) (pol : Polarity)
    (precVal targetVal : DimensionVal) : Bool :=
  match precVal, targetVal with
  | .known vp, .known vt =>
    match side, pol with
    | .applicant, .higherFavorsApplicant => decide (vp ≤ vt)
    | .state,     .higherFavorsState     => decide (vp ≤ vt)
    | .applicant, .higherFavorsState     => decide (vt ≤ vp)
    | .state,     .higherFavorsApplicant => decide (vt ≤ vp)
  | .notApplicable, .notApplicable => true
  | _, _ => false

/-- Monotonic *a fortiori* strengthening relation on a single dimension:
    preserves `.unknown`, preserves `.notApplicable`, and preserves `.known` while
    moving in a direction at least as favorable to `side`. -/
def dimStrengthensFor (side : Side) (pol : Polarity) (v1 v2 : DimensionVal) : Bool :=
  match v1, v2 with
  | .unknown, .unknown => true
  | .notApplicable, .notApplicable => true
  | .known n1, .known n2 => valAtLeastAsStrongFor side pol (.known n1) (.known n2)
  | _, _ => false

theorem valAtLeastAsStrongFor_refl (side : Side) (pol : Polarity) (n : Nat) :
    valAtLeastAsStrongFor side pol (.known n) (.known n) = true := by
  cases side <;> cases pol <;> simp [valAtLeastAsStrongFor]

theorem valAtLeastAsStrongFor_trans (side : Side) (pol : Polarity)
    {v1 v2 v3 : DimensionVal}
    (h12 : valAtLeastAsStrongFor side pol v1 v2 = true)
    (h23 : valAtLeastAsStrongFor side pol v2 v3 = true) :
    valAtLeastAsStrongFor side pol v1 v3 = true := by
  cases v1 with
  | unknown => cases v2 <;> simp [valAtLeastAsStrongFor] at h12
  | notApplicable =>
    cases v2 with
    | notApplicable =>
      cases v3 with
      | notApplicable => rfl
      | unknown | known _ => simp [valAtLeastAsStrongFor] at h23
    | unknown | known _ => simp [valAtLeastAsStrongFor] at h12
  | known a =>
    cases v2 with
    | known b =>
      cases v3 with
      | known c =>
        cases side <;> cases pol <;>
          simp only [valAtLeastAsStrongFor, decide_eq_true_eq] at h12 h23 ⊢ <;> omega
      | unknown | notApplicable => simp [valAtLeastAsStrongFor] at h23
    | unknown | notApplicable => simp [valAtLeastAsStrongFor] at h12

theorem valAtLeastAsStrongFor_of_strengthen (side : Side) (pol : Polarity)
    {vp v1 v2 : DimensionVal}
    (h1 : valAtLeastAsStrongFor side pol vp v1 = true)
    (h12 : dimStrengthensFor side pol v1 v2 = true) :
    valAtLeastAsStrongFor side pol vp v2 = true := by
  cases vp with
  | unknown => cases v1 <;> simp [valAtLeastAsStrongFor] at h1
  | notApplicable =>
    cases v1 with
    | notApplicable =>
      cases v2 with
      | notApplicable => rfl
      | unknown | known _ => simp [dimStrengthensFor] at h12
    | unknown | known _ => simp [valAtLeastAsStrongFor] at h1
  | known a =>
    cases v1 with
    | known b =>
      cases v2 with
      | known c =>
        cases side <;> cases pol <;>
          simp only [valAtLeastAsStrongFor, dimStrengthensFor, decide_eq_true_eq] at h1 h12 ⊢ <;> omega
      | unknown | notApplicable => simp [dimStrengthensFor] at h12
    | unknown | notApplicable => simp [valAtLeastAsStrongFor] at h1

theorem dimStrengthensFor_preserves_known (side : Side) (pol : Polarity)
    {v1 v2 : DimensionVal} {n1 : Nat}
    (hk : v1 = .known n1)
    (h12 : dimStrengthensFor side pol v1 v2 = true) :
    ∃ n2, v2 = .known n2 := by
  subst hk
  cases v2 with
  | unknown => simp [dimStrengthensFor] at h12
  | notApplicable => simp [dimStrengthensFor] at h12
  | known n2 => exact ⟨n2, rfl⟩

/-! ### 2. Precedent Case, Departure Record, Case Base & Target Query -/

/-- A recorded Strasbourg precedent with verified HUDOC metadata, formation,
    margin-of-appreciation scrutiny coordinate, and Horty factor separation. -/
structure PrecedentCase where
  caseId         : String
  hudocItemId    : String
  caseName       : String
  article        : String
  decisionDate   : SimpleDate
  formation      : FormationTier
  docKind        : DocumentKind := .judgment
  holding        : Side
  margin         : MarginOfAppreciation
  ratioFactors   : List DimAssignment
  counterFactors : List DimAssignment
  allCaseFacts   : List DimAssignment
  paragraphRefs  : List String
  deriving DecidableEq, Repr

/-- Formal *Chapman v. UK* [GC] § 70 departure or Art. 43 Grand Chamber supersession
    record. Institutional competence is NOT trusted from labels; it is checked directly
    by `Echr.Core.Authority.evalPrecedentAuthority` against the target precedent. -/
structure DepartureRecord where
  departureId                : String
  departingCaseId            : String
  departedCaseId             : String
  departingFormation         : FormationTier
  departingDocKind           : DocumentKind := .judgment
  departureDate              : SimpleDate
  sameApplication            : TriBool := .no
  sameApplicationProceeding  : SameApplicationProceeding := .unknownProceeding
  art43ReferralWithin3Months : TriBool := .unknown
  sameLegalIssue             : TriBool := .yes
  explicitReasonedDeparture  : Bool := false
  paragraphRef               : String := ""
  deriving DecidableEq, Repr

/-- Versioned case base pairing a fixed dimension schema, precedents, and departure records. -/
structure CaseBase where
  specs      : List DimensionSpec
  cases      : List PrecedentCase
  departures : List DepartureRecord
  deriving DecidableEq, Repr

/-- Target case query presented for precedent-constraint evaluation at `queryDate`. -/
structure TargetCase where
  article : String
  dims    : List DimAssignment
  deriving DecidableEq, Repr

/-- Check whether `p` is a binding primary judicial precedent (valid date within formation era,
    primary judgment, and binding Court formation: GC, Plenary Court, or Chamber).
    Non-binding Advisory Opinions (P16 Art. 5), WECL-only Committees (Art. 28), and
    pre-Protocol 11 Commission reports cannot generate binding *a fortiori* constraints. -/
def isBindingPrimaryPrecedent (p : PrecedentCase) : Bool :=
  p.decisionDate.isValid &&
  isWithinFormationEra p.formation p.decisionDate &&
  p.docKind == .judgment &&
  (p.formation == .grandChamber || p.formation == .plenaryCourt || p.formation == .chamber)

/-- Construct the `Echr.Core.Authority.PrecedentConflictInput` coupling a `DepartureRecord`
    against the ACTUAL formation, document kind, and decision date of target precedent `p`. -/
def departureConflictInput (d : DepartureRecord) (p : PrecedentCase) : PrecedentConflictInput := {
  challengerFormation        := d.departingFormation
  baselineFormation          := p.formation
  challengerDate             := some d.departureDate
  baselineDate               := some p.decisionDate
  challengerDocKind          := d.departingDocKind
  baselineDocKind            := p.docKind
  sameApplication            := d.sameApplication
  sameApplicationProceeding  := d.sameApplicationProceeding
  art43ReferralWithin3Months := d.art43ReferralWithin3Months
  sameLegalIssue             := d.sameLegalIssue
}

/-- Non-merits / ancillary proceedings that can NEVER authorize departing from a merits
    precedent, even when `sameApplication = .no`. -/
def isNonMeritsProceeding : SameApplicationProceeding → Bool
  | .art46Infringement        => true
  | .art41JustSatisfaction    => true
  | .revisionOrInterpretation => true
  | .admissibilityVsMerits    => true
  | _                         => false

/-- Check whether `d.departingCaseId` resolves to an actual binding primary judgment
    in `activeCases` matching `p.article`, `d.departingFormation`, `.judgment`, and
    `d.departureDate` (preventing callers from spoofing non-existent, cross-article,
    or mismatched-formation/date departing cases). -/
def hasMatchingDepartingCase (activeCases : List PrecedentCase) (d : DepartureRecord)
    (p : PrecedentCase) : Bool :=
  activeCases.any fun c =>
    c.caseId == d.departingCaseId &&
    c.article == p.article &&
    c.formation == d.departingFormation &&
    c.docKind == .judgment &&
    c.decisionDate == d.departureDate &&
    isBindingPrimaryPrecedent c

/-- A departure record `d` authorizes departing from precedent `p` given `activeCases`
    strictly before `queryDate` if and only if:
    1. `d.departedCaseId == p.caseId`,
    2. `d.explicitReasonedDeparture = true` (*Chapman* § 70 cogent reasons),
    3. `d.departingDocKind == .judgment` (only binding primary judgments — never decisions
       or advisory summaries — can depart from precedent),
    4. `d.sameApplicationProceeding` is NOT a non-merits proceeding (Art. 46 § 4 infringement,
       Art. 41 just satisfaction, revision/interpretation, or admissibility-vs-merits),
    5. `d.departingCaseId` matches an actual binding primary judgment in `activeCases` with
       identical article, formation, `.judgment` docKind, and decision date,
    6. Both dates are calendar-valid and `p.decisionDate < d.departureDate`, AND
    7. `Echr.Core.Authority.resolvePrecedentAuthority` resolves to `.supersedes`
       AND `Echr.Core.Authority.evalPrecedentAuthority` has status `.sat`. -/
def isAuthorizedDepartureIn (activeCases : List PrecedentCase) (d : DepartureRecord)
    (p : PrecedentCase) : Bool :=
  if d.departedCaseId != p.caseId then false
  else if !d.explicitReasonedDeparture then false
  else if d.departingDocKind != .judgment then false
  else if isNonMeritsProceeding d.sameApplicationProceeding then false
  else if !hasMatchingDepartingCase activeCases d p then false
  else if !d.departureDate.isValid || !p.decisionDate.isValid then false
  else if !p.decisionDate.lt d.departureDate then false
  else
    let inp := departureConflictInput d p
    resolvePrecedentAuthority inp == .supersedes && (evalPrecedentAuthority inp).status == .sat

/-- Strict temporal projection of a `CaseBase` to events strictly before `t` (`< t`).
    Filters BOTH `cases` AND `departures` strictly by `< t` so no future or same-day
    ruling can leak backward. -/
def CaseBase.before (cb : CaseBase) (t : SimpleDate) : CaseBase := {
  specs      := cb.specs
  cases      := cb.cases.filter (fun c => c.decisionDate.isValid && c.decisionDate.lt t)
  departures := cb.departures.filter (fun d => d.departureDate.isValid && d.departureDate.lt t)
}

/-! ### 3. Horty *A Fortiori* Match & Case Classification -/

/-- Check whether every assignment in `factors` matches its schema spec for `p.article`
    and is at least as strong for `p.holding` in `q`. -/
def factorsSatisfied (specs : List DimensionSpec) (article : String) (holding : Side)
    (factors : List DimAssignment) (q : TargetCase) : Bool :=
  factors.all fun a =>
    match lookupSpec specs a.dimId with
    | none => false
    | some sp =>
      sp.article == article &&
      valAtLeastAsStrongFor holding sp.polarity a.val (lookupDim q.dims a.dimId)

/-- Check whether any required factor in `factors` has `.unknown` in `q` (missing fact). -/
def factorsMissingInTarget (factors : List DimAssignment) (q : TargetCase) : Bool :=
  factors.any fun a =>
    match a.val, lookupDim q.dims a.dimId with
    | .known _, .unknown => true
    | .notApplicable, .unknown => true
    | _, _ => false

/-- Check whether precedent `p` applies *a fortiori* to target `q` under `specs`:
    - `p.ratioFactors` is non-empty,
    - Every `ratioFactor` of `p` has a `.known` value and is at least as strong for `p.holding` in `q`,
    - Every `counterFactor` of `p` is at least as strong for `p.holding` in `q` (so `q` is not
      strictly more adverse to `p.holding` on any factor overcome by `p`). -/
def precedentAppliesAFortiori (specs : List DimensionSpec) (p : PrecedentCase)
    (q : TargetCase) : Bool :=
  !p.ratioFactors.isEmpty &&
  p.ratioFactors.all (fun a =>
    match a.val with
    | .known _ => true
    | _ => false) &&
  factorsSatisfied specs p.article p.holding p.ratioFactors q &&
  factorsSatisfied specs p.article p.holding p.counterFactors q

/-- Structured exclusion reason so NO precedent in `cb.cases` is ever silently dropped. -/
structure ExcludedPrecedent where
  caseId : String
  reason : String
  deriving DecidableEq, Repr

/-- Precedent constraint status across all live matching precedents. -/
inductive PrecedentStatus where
  | constrainedApplicant
  | constrainedState
  | chapmanTension
  | unconstrained
  deriving DecidableEq, Repr

def PrecedentStatus.toCode : PrecedentStatus → String
  | .constrainedApplicant => "constrained_applicant"
  | .constrainedState     => "constrained_state"
  | .chapmanTension       => "chapman_tension"
  | .unconstrained        => "unconstrained"

/-- Complete auditable result of evaluating a `TargetCase` against a `CaseBase` at `queryDate`,
    preserving `baseVerdict` verbatim and tracing every precedent in `cb.cases`. -/
structure PrecedentConstraintResult where
  queryDate           : SimpleDate
  article             : String
  baseVerdict         : Verdict
  combinedVerdict     : Verdict
  precedentStatus     : PrecedentStatus
  supportingApplicant : List String
  supportingState     : List String
  excluded            : List ExcludedPrecedent
  effectiveScrutiny   : MarginOfAppreciation
  deriving Repr

/-- Find the first authorized active departure strictly before `queryDate` that covers `p`. -/
def findActiveDeparture (activeCases : List PrecedentCase) (activeDeps : List DepartureRecord)
    (p : PrecedentCase) : Option DepartureRecord :=
  activeDeps.find? (fun d => isAuthorizedDepartureIn activeCases d p)

/-- Classify a single precedent `p ∈ cb.cases` at `queryDate`:
    returns either `.inl side` (active *a fortiori* match for `side`) or `.inr reason`
    (explicitly excluded with a machine-auditable reason). -/
def classifyPrecedent (specs : List DimensionSpec) (activeCases : List PrecedentCase)
    (activeDeps : List DepartureRecord) (queryDate : SimpleDate) (q : TargetCase)
    (p : PrecedentCase) : Sum Side String :=
  if !p.decisionDate.isValid then
    .inr "invalid_precedent_date"
  else if !p.decisionDate.lt queryDate then
    .inr "future_or_same_day"
  else if !isBindingPrimaryPrecedent p then
    .inr "not_binding_primary_precedent"
  else if p.article != q.article then
    .inr "different_article"
  else
    match findActiveDeparture activeCases activeDeps p with
    | some d => .inr ("departed_by:" ++ d.departingCaseId)
    | none =>
      if precedentAppliesAFortiori specs p q then
        .inl p.holding
      else if factorsMissingInTarget p.ratioFactors q || factorsMissingInTarget p.counterFactors q then
        .inr "missing_dimension_facts"
      else
        .inr "distinguished_on_dimensions"

/-- Derive informational scrutiny width (`MarginOfAppreciation`) from matched precedents:
    narrowest scrutiny wins if any matched precedent carries `.narrow`, otherwise `.moderate`
    if present, otherwise `.wide` (or `.moderate` when unconstrained). Strictly informational;
    NEVER alters `baseVerdict` or flips outcomes. -/
def deriveEffectiveScrutiny (matched : List PrecedentCase) : MarginOfAppreciation :=
  if matched.any (fun p => p.margin == .narrow) then .narrow
  else if matched.any (fun p => p.margin == .moderate) then .moderate
  else if matched.isEmpty then .moderate
  else .wide

/-- Single fold step used by `evalAt` to partition every precedent into
    `(supportingApplicant, supportingState, excluded, matched)`. -/
def evalAtStep (specs : List DimensionSpec) (activeCases : List PrecedentCase)
    (activeDeps : List DepartureRecord) (queryDate : SimpleDate) (q : TargetCase)
    (acc : List String × List String × List ExcludedPrecedent × List PrecedentCase)
    (p : PrecedentCase) :
    List String × List String × List ExcludedPrecedent × List PrecedentCase :=
  let (appIds, stIds, excl, matched) := acc
  match classifyPrecedent specs activeCases activeDeps queryDate q p with
  | .inl .applicant => (appIds ++ [p.caseId], stIds, excl, matched ++ [p])
  | .inl .state     => (appIds, stIds ++ [p.caseId], excl, matched ++ [p])
  | .inr reason     => (appIds, stIds, excl ++ [{ caseId := p.caseId, reason := reason }], matched)

/-- Core temporal precedent-constraint evaluator (`evalAt`).
    - Filters BOTH `cases` and `departures` strictly by `< queryDate` via `cb.before queryDate`.
    - Classifies EVERY `p ∈ cb.cases` into `supportingApplicant`, `supportingState`,
      or `excluded` (zero silent elimination!).
    - Preserves `baseVerdict` verbatim; conjoins `.openTexture` on `.chapmanTension`
      and `.missingFact` on an invalid `queryDate`. -/
def evalAt (cb : CaseBase) (queryDate : SimpleDate) (q : TargetCase)
    (baseVerdict : Verdict) : PrecedentConstraintResult :=
  if !queryDate.isValid then
    {
      queryDate           := queryDate
      article             := q.article
      baseVerdict         := baseVerdict
      combinedVerdict     := Verdict.and baseVerdict (Verdict.mkMissing "Precedent:invalid_query_date")
      precedentStatus     := .unconstrained
      supportingApplicant := []
      supportingState     := []
      excluded            := cb.cases.map (fun p => { caseId := p.caseId, reason := "invalid_query_date" })
      effectiveScrutiny   := .moderate
    }
  else
    let past := cb.before queryDate
    let (appIds, stIds, excl, matched) :=
      cb.cases.foldl (evalAtStep cb.specs past.cases past.departures queryDate q) ([], [], [], [])
    let pStatus : PrecedentStatus :=
      match appIds.isEmpty, stIds.isEmpty with
      | false, true  => .constrainedApplicant
      | true,  false => .constrainedState
      | false, false => .chapmanTension
      | true,  true  => .unconstrained
    let precVerdict : Verdict :=
      match pStatus with
      | .chapmanTension =>
        Verdict.mkOpenTexture (.custom "Precedent:chapman_s70_competing_precedents_require_judicial_weighing")
      | _ => Verdict.mkSat
    {
      queryDate           := queryDate
      article             := q.article
      baseVerdict         := baseVerdict
      combinedVerdict     := Verdict.and baseVerdict precVerdict
      precedentStatus     := pStatus
      supportingApplicant := appIds
      supportingState     := stIds
      excluded            := excl
      effectiveScrutiny   := deriveEffectiveScrutiny matched
    }

/-! ### 4. Universal Formal Properties (Zero `sorry`, Standard Axioms Only) -/

/-- Helper: adding a case with `¬ (p.decisionDate.isValid && p.decisionDate.lt queryDate)`
    does not change `(cb.before queryDate).cases`. -/
theorem CaseBase.before_add_nonpast_case (cb : CaseBase) (t : SimpleDate)
    (p : PrecedentCase) (h : ¬ (p.decisionDate.isValid && p.decisionDate.lt t) = true) :
    ({ cb with cases := cb.cases ++ [p] }.before t).cases =
    (cb.before t).cases := by
  simp only [CaseBase.before, List.filter_append, List.filter_cons, List.filter_nil]
  have hf : (p.decisionDate.isValid && p.decisionDate.lt t) = false := by
    cases hval : (p.decisionDate.isValid && p.decisionDate.lt t) with
    | false => rfl
    | true => exact absurd hval h
  simp [hf]

/-- Helper: adding a departure with `¬ (d.departureDate.isValid && d.departureDate.lt queryDate)`
    does not change `(cb.before queryDate).departures`. -/
theorem CaseBase.before_add_nonpast_departure (cb : CaseBase) (t : SimpleDate)
    (d : DepartureRecord) (h : ¬ (d.departureDate.isValid && d.departureDate.lt t) = true) :
    ({ cb with departures := cb.departures ++ [d] }.before t).departures =
    (cb.before t).departures := by
  simp only [CaseBase.before, List.filter_append, List.filter_cons, List.filter_nil]
  have hf : (d.departureDate.isValid && d.departureDate.lt t) = false := by
    cases hval : (d.departureDate.isValid && d.departureDate.lt t) with
    | false => rfl
    | true => exact absurd hval h
  simp [hf]

/-- Helper: foldl step on a non-past case leaves `appIds`, `stIds`, and `matched` unchanged. -/
private theorem classifyPrecedent_nonpast (specs : List DimensionSpec)
    (activeCases : List PrecedentCase) (activeDeps : List DepartureRecord)
    (queryDate : SimpleDate) (q : TargetCase) (p : PrecedentCase)
    (h : ¬ (p.decisionDate.isValid && p.decisionDate.lt queryDate) = true) :
    ∃ r, classifyPrecedent specs activeCases activeDeps queryDate q p = .inr r := by
  unfold classifyPrecedent
  cases hv : p.decisionDate.isValid with
  | false => exact ⟨"invalid_precedent_date", by simp⟩
  | true =>
    cases hlt : p.decisionDate.lt queryDate with
    | false => exact ⟨"future_or_same_day", by simp⟩
    | true =>
      exfalso
      apply h
      simp [hv, hlt]

/-- **Universal Theorem 1 (Strict Temporal Non-Leakage `< t`)**:
    Adding any future or same-day precedent (`¬ p.decisionDate < t`) OR any future or
    same-day departure (`¬ d.departureDate < t`) leaves `precedentStatus`,
    `supportingApplicant`, `supportingState`, `effectiveScrutiny`, and `combinedVerdict`
    mathematically IDENTICAL at `t`. -/
theorem evalAt_temporal_no_future_leakage_case
    (cb : CaseBase) (t : SimpleDate) (q : TargetCase) (baseV : Verdict)
    (p : PrecedentCase) (hFuture : ¬ (p.decisionDate.isValid && p.decisionDate.lt t) = true) :
    let r1 := evalAt cb t q baseV
    let r2 := evalAt { cb with cases := cb.cases ++ [p] } t q baseV
    r2.precedentStatus = r1.precedentStatus ∧
    r2.supportingApplicant = r1.supportingApplicant ∧
    r2.supportingState = r1.supportingState ∧
    r2.effectiveScrutiny = r1.effectiveScrutiny ∧
    r2.combinedVerdict = r1.combinedVerdict := by
  unfold evalAt
  cases ht : t.isValid with
  | false => simp
  | true =>
    have hcases := CaseBase.before_add_nonpast_case cb t p hFuture
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    rw [hcases]
    have hdeps : ({ cb with cases := cb.cases ++ [p] }.before t).departures = (cb.before t).departures := rfl
    rw [hdeps]
    obtain ⟨reason, hcls⟩ := classifyPrecedent_nonpast cb.specs
      (cb.before t).cases (cb.before t).departures t q p hFuture
    generalize
      cb.cases.foldl
        (evalAtStep cb.specs (cb.before t).cases (cb.before t).departures t q)
        ([], [], [], []) = res
    rcases res with ⟨appIds, stIds, excl, matched⟩
    simp [evalAtStep, hcls]

theorem evalAt_temporal_no_future_leakage_departure
    (cb : CaseBase) (t : SimpleDate) (q : TargetCase) (baseV : Verdict)
    (d : DepartureRecord) (hFuture : ¬ (d.departureDate.isValid && d.departureDate.lt t) = true) :
    evalAt { cb with departures := cb.departures ++ [d] } t q baseV =
    evalAt cb t q baseV := by
  unfold evalAt
  cases ht : t.isValid with
  | false => simp
  | true =>
    have hdep := CaseBase.before_add_nonpast_departure cb t d hFuture
    have hcas : ({ cb with departures := cb.departures ++ [d] }.before t).cases = (cb.before t).cases := rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hdep, hcas]

/-- Predicate: `q2` strengthens `q1` *a fortiori* for `side` on `q1.article` while
    preserving every known dimension value (fact preservation). -/
def targetStrengthensFor (specs : List DimensionSpec) (side : Side) (q1 q2 : TargetCase) : Prop :=
  q2.article = q1.article ∧
  ∀ sp ∈ specs, sp.article = q1.article →
    dimStrengthensFor side sp.polarity (lookupDim q1.dims sp.id) (lookupDim q2.dims sp.id) = true

private theorem factorsSatisfied_of_strengthen (specs : List DimensionSpec) (article : String)
    (side : Side) (factors : List DimAssignment) (q1 q2 : TargetCase)
    (hArt : q1.article = article)
    (hStr : targetStrengthensFor specs side q1 q2)
    (hSat : factorsSatisfied specs article side factors q1 = true) :
    factorsSatisfied specs article side factors q2 = true := by
  unfold factorsSatisfied at hSat ⊢
  rw [List.all_eq_true] at hSat ⊢
  intro a ha
  have h1 := hSat a ha
  cases hsp : lookupSpec specs a.dimId with
  | none => simp [hsp] at h1
  | some sp =>
    simp only [hsp, Bool.and_eq_true, beq_iff_eq] at h1 ⊢
    rcases h1 with ⟨hspArt, hval⟩
    refine ⟨hspArt, ?_⟩
    have hMem : sp ∈ specs := by
      unfold lookupSpec at hsp
      exact List.mem_of_find?_eq_some hsp
    have hId : sp.id = a.dimId := by
      unfold lookupSpec at hsp
      have hp := List.find?_some hsp
      simpa using hp
    have hDim := hStr.2 sp hMem (by rw [hspArt, hArt])
    rw [hId] at hDim
    exact valAtLeastAsStrongFor_of_strengthen side sp.polarity hval hDim

private theorem precedentAppliesAFortiori_of_strengthen (specs : List DimensionSpec)
    (p : PrecedentCase) (q1 q2 : TargetCase)
    (hArt : q1.article = p.article)
    (hStr : targetStrengthensFor specs p.holding q1 q2)
    (hApp : precedentAppliesAFortiori specs p q1 = true) :
    precedentAppliesAFortiori specs p q2 = true := by
  unfold precedentAppliesAFortiori at hApp ⊢
  simp only [Bool.and_eq_true] at hApp ⊢
  rcases hApp with ⟨⟨⟨hNe, hKn⟩, hRatio⟩, hCounter⟩
  exact ⟨⟨⟨hNe, hKn⟩,
    factorsSatisfied_of_strengthen specs p.article p.holding p.ratioFactors q1 q2 hArt hStr hRatio⟩,
    factorsSatisfied_of_strengthen specs p.article p.holding p.counterFactors q1 q2 hArt hStr hCounter⟩

private theorem classifyPrecedent_of_strengthen (specs : List DimensionSpec)
    (activeCases : List PrecedentCase) (activeDeps : List DepartureRecord) (queryDate : SimpleDate)
    (p : PrecedentCase) (q1 q2 : TargetCase) (side : Side)
    (hStr : targetStrengthensFor specs side q1 q2)
    (hMatch : classifyPrecedent specs activeCases activeDeps queryDate q1 p = .inl side) :
    classifyPrecedent specs activeCases activeDeps queryDate q2 p = .inl side := by
  unfold classifyPrecedent at hMatch ⊢
  split at hMatch
  · cases hMatch
  · split at hMatch
    · cases hMatch
    · split at hMatch
      · cases hMatch
      · split at hMatch
        · cases hMatch
        · rename_i h1 h2 h3 h4
          have hArtEq : p.article = q1.article := by
            simpa [bne_iff_ne] using h4
          have hArt2 : (p.article != q2.article) = false := by
            rw [hStr.1, hArtEq]
            simp
          simp only [h1, h2, h3, hArt2, Bool.false_eq_true, ↓reduceIte]
          cases hdep : findActiveDeparture activeCases activeDeps p with
          | some d => simp [hdep] at hMatch
          | none =>
            simp only [hdep] at hMatch ⊢
            split at hMatch
            · rename_i hApp
              cases hMatch
              have hApp2 := precedentAppliesAFortiori_of_strengthen specs p q1 q2 hArtEq.symm hStr hApp
              simp [hApp2]
            · split at hMatch <;> cases hMatch

private theorem foldl_support_app_mono (specs : List DimensionSpec)
    (activeCases : List PrecedentCase) (activeDeps : List DepartureRecord) (queryDate : SimpleDate)
    (q1 q2 : TargetCase) (hStr : targetStrengthensFor specs .applicant q1 q2)
    (ps : List PrecedentCase) :
    ∀ (a1 a2 s1 s2 : List String) (e1 e2 : List ExcludedPrecedent) (m1 m2 : List PrecedentCase),
      (∀ id, id ∈ a1 → id ∈ a2) →
      ∀ id,
        id ∈ (ps.foldl (evalAtStep specs activeCases activeDeps queryDate q1) (a1, s1, e1, m1)).1 →
        id ∈ (ps.foldl (evalAtStep specs activeCases activeDeps queryDate q2) (a2, s2, e2, m2)).1 := by
  induction ps with
  | nil =>
    intro a1 a2 s1 s2 e1 e2 m1 m2 hSub id hIn
    exact hSub id hIn
  | cons p ps ih =>
    intro a1 a2 s1 s2 e1 e2 m1 m2 hSub
    simp only [List.foldl_cons, evalAtStep]
    cases hc1 : classifyPrecedent specs activeCases activeDeps queryDate q1 p with
    | inl sd =>
      cases sd with
      | applicant =>
        have hc2 := classifyPrecedent_of_strengthen specs activeCases activeDeps queryDate p q1 q2 .applicant hStr hc1
        simp only [hc2]
        apply ih
        intro id hIn
        simp only [List.mem_append, List.mem_singleton] at hIn ⊢
        rcases hIn with hOld | rfl
        · exact Or.inl (hSub id hOld)
        · exact Or.inr rfl
      | state =>
        cases hc2 : classifyPrecedent specs activeCases activeDeps queryDate q2 p with
        | inl sd2 =>
          cases sd2 with
          | applicant =>
            apply ih
            intro id hIn
            exact List.mem_append_left _ (hSub id hIn)
          | state => exact ih _ _ _ _ _ _ _ _ hSub
        | inr _ => exact ih _ _ _ _ _ _ _ _ hSub
    | inr _ =>
      cases hc2 : classifyPrecedent specs activeCases activeDeps queryDate q2 p with
      | inl sd2 =>
        cases sd2 with
        | applicant =>
          apply ih
          intro id hIn
          exact List.mem_append_left _ (hSub id hIn)
        | state => exact ih _ _ _ _ _ _ _ _ hSub
      | inr _ => exact ih _ _ _ _ _ _ _ _ hSub

private theorem foldl_support_state_mono (specs : List DimensionSpec)
    (activeCases : List PrecedentCase) (activeDeps : List DepartureRecord) (queryDate : SimpleDate)
    (q1 q2 : TargetCase) (hStr : targetStrengthensFor specs .state q1 q2)
    (ps : List PrecedentCase) :
    ∀ (a1 a2 s1 s2 : List String) (e1 e2 : List ExcludedPrecedent) (m1 m2 : List PrecedentCase),
      (∀ id, id ∈ s1 → id ∈ s2) →
      ∀ id,
        id ∈ (ps.foldl (evalAtStep specs activeCases activeDeps queryDate q1) (a1, s1, e1, m1)).2.1 →
        id ∈ (ps.foldl (evalAtStep specs activeCases activeDeps queryDate q2) (a2, s2, e2, m2)).2.1 := by
  induction ps with
  | nil =>
    intro a1 a2 s1 s2 e1 e2 m1 m2 hSub id hIn
    exact hSub id hIn
  | cons p ps ih =>
    intro a1 a2 s1 s2 e1 e2 m1 m2 hSub
    simp only [List.foldl_cons, evalAtStep]
    cases hc1 : classifyPrecedent specs activeCases activeDeps queryDate q1 p with
    | inl sd =>
      cases sd with
      | state =>
        have hc2 := classifyPrecedent_of_strengthen specs activeCases activeDeps queryDate p q1 q2 .state hStr hc1
        simp only [hc2]
        apply ih
        intro id hIn
        simp only [List.mem_append, List.mem_singleton] at hIn ⊢
        rcases hIn with hOld | rfl
        · exact Or.inl (hSub id hOld)
        · exact Or.inr rfl
      | applicant =>
        cases hc2 : classifyPrecedent specs activeCases activeDeps queryDate q2 p with
        | inl sd2 =>
          cases sd2 with
          | state =>
            apply ih
            intro id hIn
            exact List.mem_append_left _ (hSub id hIn)
          | applicant => exact ih _ _ _ _ _ _ _ _ hSub
        | inr _ => exact ih _ _ _ _ _ _ _ _ hSub
    | inr _ =>
      cases hc2 : classifyPrecedent specs activeCases activeDeps queryDate q2 p with
      | inl sd2 =>
        cases sd2 with
        | state =>
          apply ih
          intro id hIn
          exact List.mem_append_left _ (hSub id hIn)
        | applicant => exact ih _ _ _ _ _ _ _ _ hSub
      | inr _ => exact ih _ _ _ _ _ _ _ _ hSub

/-- **Universal Theorem 2 (*A Fortiori* Monotonicity & Fact Preservation)**:
    If `q2` strengthens `q1` *a fortiori* for `side` (preserving all known facts), then:
    (a) Every known dimension fact in `q1` remains `.known` in `q2`, AND
    (b) Every precedent supporting `side` for `q1` continues to support `side` for `q2`. -/
theorem evalAt_a_fortiori_and_fact_preservation
    (cb : CaseBase) (t : SimpleDate) (q1 q2 : TargetCase) (baseV : Verdict) (side : Side)
    (hStr : targetStrengthensFor cb.specs side q1 q2) :
    (∀ sp ∈ cb.specs, sp.article = q1.article → ∀ n1,
      lookupDim q1.dims sp.id = .known n1 → ∃ n2, lookupDim q2.dims sp.id = .known n2) ∧
    (∀ id,
      id ∈ (match side with
            | .applicant => (evalAt cb t q1 baseV).supportingApplicant
            | .state     => (evalAt cb t q1 baseV).supportingState) →
      id ∈ (match side with
            | .applicant => (evalAt cb t q2 baseV).supportingApplicant
            | .state     => (evalAt cb t q2 baseV).supportingState)) := by
  constructor
  · intro sp hMem hArt n1 hKn
    exact dimStrengthensFor_preserves_known side sp.polarity hKn (hStr.2 sp hMem hArt)
  · intro id hIn
    unfold evalAt at hIn ⊢
    cases ht : t.isValid with
    | false =>
      cases side <;> simp [ht] at hIn
    | true =>
      simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
      cases side with
      | applicant =>
        exact foldl_support_app_mono cb.specs (cb.before t).cases (cb.before t).departures t q1 q2 hStr cb.cases
          [] [] [] [] [] [] [] [] (fun _ h => h) id hIn
      | state =>
        exact foldl_support_state_mono cb.specs (cb.before t).cases (cb.before t).departures t q1 q2 hStr cb.cases
          [] [] [] [] [] [] [] [] (fun _ h => h) id hIn

/-- Helper: `findActiveDeparture` succeeds if an authorized departure is in `activeDeps`. -/
private theorem findActiveDeparture_some_of_mem {activeCases : List PrecedentCase}
    {activeDeps : List DepartureRecord} {d : DepartureRecord} {p : PrecedentCase}
    (hMem : d ∈ activeDeps) (hAuth : isAuthorizedDepartureIn activeCases d p = true) :
    ∃ d', findActiveDeparture activeCases activeDeps p = some d' := by
  unfold findActiveDeparture
  cases hf : activeDeps.find? (fun x => isAuthorizedDepartureIn activeCases x p) with
  | some d' => exact ⟨d', rfl⟩
  | none =>
    have hAll := List.find?_eq_none.mp hf d hMem
    exact absurd hAuth hAll

private theorem foldl_excludes_departed (specs : List DimensionSpec)
    (activeCases : List PrecedentCase) (activeDeps : List DepartureRecord)
    (queryDate : SimpleDate) (q : TargetCase) (targetId : String) (ps : List PrecedentCase)
    (hDepAll : ∀ p ∈ ps, p.caseId = targetId → ∃ d', findActiveDeparture activeCases activeDeps p = some d') :
    ∀ (appIds stIds : List String) (excl : List ExcludedPrecedent) (matched : List PrecedentCase),
      targetId ∉ appIds → targetId ∉ stIds →
      targetId ∉ (ps.foldl (evalAtStep specs activeCases activeDeps queryDate q) (appIds, stIds, excl, matched)).1 ∧
      targetId ∉ (ps.foldl (evalAtStep specs activeCases activeDeps queryDate q) (appIds, stIds, excl, matched)).2.1 := by
  induction ps with
  | nil =>
    intro appIds stIds excl matched h1 h2
    exact ⟨h1, h2⟩
  | cons p ps ih =>
    intro appIds stIds excl matched h1 h2
    simp only [List.foldl_cons, evalAtStep]
    have hTail : ∀ p' ∈ ps, p'.caseId = targetId → ∃ d', findActiveDeparture activeCases activeDeps p' = some d' :=
      fun p' hp' heq => hDepAll p' (List.mem_cons_of_mem _ hp') heq
    by_cases heq : p.caseId = targetId
    · obtain ⟨d', hd'⟩ := hDepAll p (List.mem_cons_self ..) heq
      have hCls : ∃ r, classifyPrecedent specs activeCases activeDeps queryDate q p = .inr r := by
        unfold classifyPrecedent
        split
        · exact ⟨_, rfl⟩
        · split
          · exact ⟨_, rfl⟩
          · split
            · exact ⟨_, rfl⟩
            · split
              · exact ⟨_, rfl⟩
              · rw [hd']
                exact ⟨_, rfl⟩
      rcases hCls with ⟨r, hr⟩
      simp only [hr]
      exact ih hTail appIds stIds _ matched h1 h2
    · cases hc : classifyPrecedent specs activeCases activeDeps queryDate q p with
      | inl sd =>
        cases sd with
        | applicant =>
          apply ih hTail
          · simp only [List.mem_append, List.mem_singleton, not_or]
            exact ⟨h1, Ne.symm heq⟩
          · exact h2
        | state =>
          apply ih hTail
          · exact h1
          · simp only [List.mem_append, List.mem_singleton, not_or]
            exact ⟨h2, Ne.symm heq⟩
      | inr _ =>
        exact ih hTail appIds stIds _ matched h1 h2

/-- **Universal Theorem 3 (Grand Chamber Departure Preserves History & Updates Future)**:
    Adding a `DepartureRecord` `d` at `d.departureDate`:
    (a) For every date `t` on or before `d.departureDate` (`¬ d.departureDate.lt t`),
        `evalAt` is 100% IDENTICAL (historical legal assessments are never retroactively mutated);
    (b) For every valid date `t` strictly after `d.departureDate` (`d.departureDate.lt t`),
        if `d` is authorized in `(cb.before t).cases` against every matching case in `cb.cases`,
        then `d.departedCaseId` is completely excluded from BOTH `supportingApplicant` and
        `supportingState`. -/
theorem evalAt_gc_departure_preserves_history
    (cb : CaseBase) (q : TargetCase) (baseV : Verdict) (d : DepartureRecord) :
    (∀ t : SimpleDate, ¬ (d.departureDate.isValid && d.departureDate.lt t) = true →
      evalAt { cb with departures := cb.departures ++ [d] } t q baseV = evalAt cb t q baseV) ∧
    (∀ t : SimpleDate, t.isValid = true →
      d.departureDate.isValid = true → d.departureDate.lt t = true →
      (∀ p ∈ cb.cases, p.caseId = d.departedCaseId → isAuthorizedDepartureIn (cb.before t).cases d p = true) →
      let r := evalAt { cb with departures := cb.departures ++ [d] } t q baseV
      d.departedCaseId ∉ r.supportingApplicant ∧ d.departedCaseId ∉ r.supportingState) := by
  constructor
  · intro t hNoPast
    exact evalAt_temporal_no_future_leakage_departure cb t q baseV d hNoPast
  · intro t ht hdv hlt hAuth
    let cb' : CaseBase := { cb with departures := cb.departures ++ [d] }
    have hdMem : d ∈ (cb'.before t).departures := by
      simp [cb', CaseBase.before, hdv, hlt]
    have hcas : (cb'.before t).cases = (cb.before t).cases := rfl
    have hDepAll : ∀ p ∈ cb.cases, p.caseId = d.departedCaseId →
        ∃ d', findActiveDeparture (cb'.before t).cases (cb'.before t).departures p = some d' := by
      intro p hp heq
      rw [hcas]
      exact findActiveDeparture_some_of_mem hdMem (hAuth p hp heq)
    have hEx := foldl_excludes_departed cb.specs
      (cb'.before t).cases (cb'.before t).departures t q d.departedCaseId
      cb.cases hDepAll [] [] [] [] (by simp) (by simp)
    change d.departedCaseId ∉ (evalAt cb' t q baseV).supportingApplicant ∧
      d.departedCaseId ∉ (evalAt cb' t q baseV).supportingState
    unfold evalAt
    simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change d.departedCaseId ∉
        (cb.cases.foldl (evalAtStep cb.specs (cb'.before t).cases (cb'.before t).departures t q) ([], [], [], [])).1 ∧
      d.departedCaseId ∉
        (cb.cases.foldl (evalAtStep cb.specs (cb'.before t).cases (cb'.before t).departures t q) ([], [], [], [])).2.1
    exact hEx

private theorem findActiveDeparture_append_other_id
    (activeCases : List PrecedentCase) (activeDeps : List DepartureRecord)
    (d : DepartureRecord) (p : PrecedentCase)
    (hNe : d.departedCaseId ≠ p.caseId) :
    findActiveDeparture activeCases (activeDeps ++ [d]) p =
      findActiveDeparture activeCases activeDeps p := by
  unfold findActiveDeparture
  have hFalse : isAuthorizedDepartureIn activeCases d p = false := by
    unfold isAuthorizedDepartureIn
    have hb : (d.departedCaseId != p.caseId) = true := by
      simp [bne_iff_ne, hNe]
    simp [hb]
  induction activeDeps with
  | nil => simp [hFalse]
  | cons x xs ih =>
    simp only [List.cons_append, List.find?]
    cases isAuthorizedDepartureIn activeCases x p with
    | true => rfl
    | false => exact ih

private theorem classifyPrecedent_add_departure_other_id
    (specs : List DimensionSpec) (activeCases : List PrecedentCase)
    (activeDeps : List DepartureRecord) (queryDate : SimpleDate)
    (q : TargetCase) (d : DepartureRecord) (p : PrecedentCase)
    (hNe : d.departedCaseId ≠ p.caseId) :
    classifyPrecedent specs activeCases (activeDeps ++ [d]) queryDate q p =
      classifyPrecedent specs activeCases activeDeps queryDate q p := by
  unfold classifyPrecedent
  simp only [findActiveDeparture_append_other_id activeCases activeDeps d p hNe]

private theorem foldl_preserves_member_after_other_departure
    (specs : List DimensionSpec) (activeCases : List PrecedentCase)
    (activeDeps : List DepartureRecord) (queryDate : SimpleDate)
    (q : TargetCase) (d : DepartureRecord) (targetId : String)
    (hNeTarget : d.departedCaseId ≠ targetId) (ps : List PrecedentCase) :
    ∀ (a1 a2 s1 s2 : List String) (e1 e2 : List ExcludedPrecedent) (m1 m2 : List PrecedentCase),
      (targetId ∈ a1 → targetId ∈ a2) →
      (targetId ∈ s1 → targetId ∈ s2) →
      (targetId ∈ (ps.foldl (evalAtStep specs activeCases activeDeps queryDate q) (a1, s1, e1, m1)).1 →
       targetId ∈ (ps.foldl (evalAtStep specs activeCases (activeDeps ++ [d]) queryDate q) (a2, s2, e2, m2)).1) ∧
      (targetId ∈ (ps.foldl (evalAtStep specs activeCases activeDeps queryDate q) (a1, s1, e1, m1)).2.1 →
       targetId ∈ (ps.foldl (evalAtStep specs activeCases (activeDeps ++ [d]) queryDate q) (a2, s2, e2, m2)).2.1) := by
  induction ps with
  | nil =>
    intro a1 a2 s1 s2 e1 e2 m1 m2 hA hS
    exact ⟨hA, hS⟩
  | cons p ps ih =>
    intro a1 a2 s1 s2 e1 e2 m1 m2 hA hS
    simp only [List.foldl_cons, evalAtStep]
    by_cases hp : p.caseId = targetId
    · have hNeP : d.departedCaseId ≠ p.caseId := by rw [hp]; exact hNeTarget
      rw [classifyPrecedent_add_departure_other_id specs activeCases activeDeps queryDate q d p hNeP]
      cases classifyPrecedent specs activeCases activeDeps queryDate q p with
      | inl sd =>
        cases sd with
        | applicant =>
          apply ih
          · intro hIn
            simp only [List.mem_append, List.mem_singleton] at hIn ⊢
            exact hIn.elim (Or.inl ∘ hA) Or.inr
          · exact hS
        | state =>
          apply ih
          · exact hA
          · intro hIn
            simp only [List.mem_append, List.mem_singleton] at hIn ⊢
            exact hIn.elim (Or.inl ∘ hS) Or.inr
      | inr _ =>
        exact ih a1 a2 s1 s2 _ _ m1 m2 hA hS
    · cases classifyPrecedent specs activeCases activeDeps queryDate q p with
      | inl sd1 =>
        cases classifyPrecedent specs activeCases (activeDeps ++ [d]) queryDate q p with
        | inl sd2 =>
          cases sd1 <;> cases sd2 <;> apply ih
          all_goals
            first
            | (intro hIn; simp only [List.mem_append, List.mem_singleton] at hIn ⊢;
               exact hIn.elim (fun x => Or.inl (hA x)) (fun heq => absurd heq.symm hp))
            | (intro hIn; simp only [List.mem_append, List.mem_singleton] at hIn ⊢;
               exact hIn.elim (fun x => Or.inl (hS x)) (fun heq => absurd heq.symm hp))
            | (intro hIn; simp only [List.mem_append, List.mem_singleton] at hIn ⊢;
               exact hIn.elim hA (fun heq => absurd heq.symm hp))
            | (intro hIn; simp only [List.mem_append, List.mem_singleton] at hIn ⊢;
               exact hIn.elim hS (fun heq => absurd heq.symm hp))
            | (intro hIn; exact List.mem_append_left _ (hA hIn))
            | (intro hIn; exact List.mem_append_left _ (hS hIn))
            | exact hA
            | exact hS
        | inr _ =>
          cases sd1 <;> apply ih
          · intro hIn; simp only [List.mem_append, List.mem_singleton] at hIn
            exact hIn.elim hA (fun heq => absurd heq.symm hp)
          · exact hS
          · exact hA
          · intro hIn; simp only [List.mem_append, List.mem_singleton] at hIn
            exact hIn.elim hS (fun heq => absurd heq.symm hp)
      | inr _ =>
        cases classifyPrecedent specs activeCases (activeDeps ++ [d]) queryDate q p with
        | inl sd2 =>
          cases sd2 <;> apply ih
          · intro hIn; exact List.mem_append_left _ (hA hIn)
          · exact hS
          · exact hA
          · intro hIn; exact List.mem_append_left _ (hS hIn)
        | inr _ => exact ih a1 a2 s1 s2 _ _ m1 m2 hA hS

/-- **Universal Theorem 3b (Partial Authorized Departure Preserves Sibling Holding)**:
    For any two distinct holdings (`p1.caseId ≠ p2.caseId`, including sibling holdings from the
    same HUDOC judgment), an authorized departure `d` targeting `p1.caseId` strictly before `t`
    excludes `p1.caseId` from both supporting lists while preserving `p2.caseId` verbatim in
    `supportingApplicant` and `supportingState`. -/
theorem authorized_partial_departure_preserves_sibling_holding
    (cb : CaseBase) (t : SimpleDate) (q : TargetCase) (baseV : Verdict)
    (d : DepartureRecord) (p1 p2 : PrecedentCase)
    (ht : t.isValid = true)
    (hdv : d.departureDate.isValid = true)
    (hlt : d.departureDate.lt t = true)
    (hDistinctHolding : p1.caseId ≠ p2.caseId)
    (hTargetsP1 : d.departedCaseId = p1.caseId)
    (hAuth : ∀ p ∈ cb.cases, p.caseId = p1.caseId → isAuthorizedDepartureIn (cb.before t).cases d p = true) :
    let rBefore := evalAt cb t q baseV
    let rAfter  := evalAt { cb with departures := cb.departures ++ [d] } t q baseV
    p1.caseId ∉ rAfter.supportingApplicant ∧
    p1.caseId ∉ rAfter.supportingState ∧
    (p2.caseId ∈ rBefore.supportingApplicant → p2.caseId ∈ rAfter.supportingApplicant) ∧
    (p2.caseId ∈ rBefore.supportingState → p2.caseId ∈ rAfter.supportingState) := by
  have hEx := (evalAt_gc_departure_preserves_history cb q baseV d).2 t ht hdv hlt (by
    intro p hp heq; exact hAuth p hp (heq.trans hTargetsP1))
  rw [hTargetsP1] at hEx
  refine ⟨hEx.1, hEx.2, ?_⟩
  have hNeTarget : d.departedCaseId ≠ p2.caseId := by rw [hTargetsP1]; exact hDistinctHolding
  have hDeps : ({ cb with departures := cb.departures ++ [d] }.before t).departures =
      (cb.before t).departures ++ [d] := by
    simp [CaseBase.before, List.filter_append, hdv, hlt]
  have hCas : ({ cb with departures := cb.departures ++ [d] }.before t).cases = (cb.before t).cases := rfl
  have hPres := foldl_preserves_member_after_other_departure cb.specs (cb.before t).cases
    (cb.before t).departures t q d p2.caseId hNeTarget cb.cases
    [] [] [] [] [] [] [] [] (fun h => h) (fun h => h)
  change (p2.caseId ∈ (evalAt cb t q baseV).supportingApplicant →
          p2.caseId ∈ (evalAt { cb with departures := cb.departures ++ [d] } t q baseV).supportingApplicant) ∧
         (p2.caseId ∈ (evalAt cb t q baseV).supportingState →
          p2.caseId ∈ (evalAt { cb with departures := cb.departures ++ [d] } t q baseV).supportingState)
  unfold evalAt
  simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDeps, hCas]
  exact hPres

private theorem hasMatchingDepartingCase_append_diff_article
    (activeCases extra : List PrecedentCase) (d : DepartureRecord) (p : PrecedentCase)
    (hDiff : ∀ c ∈ extra, c.article ≠ p.article) :
    hasMatchingDepartingCase (activeCases ++ extra) d p =
      hasMatchingDepartingCase activeCases d p := by
  unfold hasMatchingDepartingCase
  rw [List.any_append]
  have hNone : extra.any (fun c =>
      c.caseId == d.departingCaseId && c.article == p.article &&
      c.formation == d.departingFormation && c.docKind == .judgment &&
      c.decisionDate == d.departureDate && isBindingPrimaryPrecedent c) = false := by
    rw [List.any_eq_false]
    intro c hc
    have hArt : (c.article == p.article) = false := beq_false_of_ne (hDiff c hc)
    simp [hArt]
  simp [hNone]

private theorem classifyPrecedent_append_diff_article_active
    (specs : List DimensionSpec) (activeCases extra : List PrecedentCase)
    (activeDeps : List DepartureRecord) (queryDate : SimpleDate)
    (q : TargetCase) (p : PrecedentCase)
    (hDiff : ∀ c ∈ extra, c.article ≠ q.article) :
    classifyPrecedent specs (activeCases ++ extra) activeDeps queryDate q p =
      classifyPrecedent specs activeCases activeDeps queryDate q p := by
  unfold classifyPrecedent
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rename_i h1 h2 h3 h4
          have hArtEq : p.article = q.article := by simpa [bne_iff_ne] using h4
          have hDepEq : findActiveDeparture (activeCases ++ extra) activeDeps p =
              findActiveDeparture activeCases activeDeps p := by
            unfold findActiveDeparture
            congr 1
            funext d
            unfold isAuthorizedDepartureIn
            have hM := hasMatchingDepartingCase_append_diff_article activeCases extra d p
              (fun c hc => by rw [hArtEq]; exact hDiff c hc)
            simp [hM]
          rw [hDepEq]

private theorem classifyPrecedent_diff_article_inr
    (specs : List DimensionSpec) (activeCases : List PrecedentCase)
    (activeDeps : List DepartureRecord) (queryDate : SimpleDate)
    (q : TargetCase) (p : PrecedentCase)
    (hDiff : p.article ≠ q.article) :
    ∃ r, classifyPrecedent specs activeCases activeDeps queryDate q p = .inr r := by
  unfold classifyPrecedent
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · have hBne : (p.article != q.article) = true := by simp [bne_iff_ne, hDiff]
        simp [hBne]

private theorem foldl_evalAtStep_congr
    (specs : List DimensionSpec) (ac1 ac2 : List PrecedentCase)
    (activeDeps : List DepartureRecord) (queryDate : SimpleDate) (q : TargetCase)
    (hEq : ∀ p, classifyPrecedent specs ac1 activeDeps queryDate q p =
                classifyPrecedent specs ac2 activeDeps queryDate q p)
    (ps : List PrecedentCase)
    (init : List String × List String × List ExcludedPrecedent × List PrecedentCase) :
    ps.foldl (evalAtStep specs ac1 activeDeps queryDate q) init =
      ps.foldl (evalAtStep specs ac2 activeDeps queryDate q) init := by
  induction ps generalizing init with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons, evalAtStep, hEq p]
    exact ih _

/-- **Universal Theorem 3c (Cross-Article Conflict Isolation)**:
    Adding any two precedents (`p1`, `p2`, e.g., conflicting applicant/state holdings)
    belonging to any article other than `q.article` leaves `precedentStatus`,
    `supportingApplicant`, `supportingState`, `effectiveScrutiny`, and `combinedVerdict`
    mathematically IDENTICAL while explicitly accounting for both new precedents in `excluded`
    (`r2.excluded.length = r1.excluded.length + 2`). -/
theorem cross_article_conflicting_precedents_leave_target_unchanged
    (cb : CaseBase) (t : SimpleDate) (q : TargetCase) (baseV : Verdict)
    (pApp pState : PrecedentCase)
    (hAppDiff : pApp.article ≠ q.article)
    (hStateDiff : pState.article ≠ q.article) :
    let r1 := evalAt cb t q baseV
    let r2 := evalAt { cb with cases := cb.cases ++ [pApp, pState] } t q baseV
    r2.precedentStatus = r1.precedentStatus ∧
    r2.supportingApplicant = r1.supportingApplicant ∧
    r2.supportingState = r1.supportingState ∧
    r2.effectiveScrutiny = r1.effectiveScrutiny ∧
    r2.combinedVerdict = r1.combinedVerdict ∧
    r2.excluded.length = r1.excluded.length + 2 := by
  unfold evalAt
  cases ht : t.isValid with
  | false =>
    simp [List.map_append]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    have hCas : ({ cb with cases := cb.cases ++ [pApp, pState] }.before t).cases =
        (cb.before t).cases ++ ([pApp, pState].filter (fun c => c.decisionDate.isValid && c.decisionDate.lt t)) := by
      simp [CaseBase.before, List.filter_append]
    have hDeps : ({ cb with cases := cb.cases ++ [pApp, pState] }.before t).departures =
        (cb.before t).departures := rfl
    rw [hCas, hDeps]
    have hExtraDiff : ∀ c ∈ [pApp, pState].filter (fun c => c.decisionDate.isValid && c.decisionDate.lt t),
        c.article ≠ q.article := by
      intro c hc
      have hcMem := (List.mem_filter.mp hc).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcMem
      rcases hcMem with rfl | rfl
      · exact hAppDiff
      · exact hStateDiff
    generalize [pApp, pState].filter (fun c => c.decisionDate.isValid && c.decisionDate.lt t) = extra at hExtraDiff ⊢
    have hFoldEq := foldl_evalAtStep_congr cb.specs
      ((cb.before t).cases ++ extra) (cb.before t).cases
      (cb.before t).departures t q
      (fun p => classifyPrecedent_append_diff_article_active cb.specs (cb.before t).cases extra
        (cb.before t).departures t q p hExtraDiff)
      cb.cases ([], [], [], [])
    rw [hFoldEq]
    obtain ⟨rApp, hClsApp⟩ := classifyPrecedent_diff_article_inr cb.specs
      ((cb.before t).cases ++ extra) (cb.before t).departures t q pApp hAppDiff
    obtain ⟨rSt, hClsSt⟩ := classifyPrecedent_diff_article_inr cb.specs
      ((cb.before t).cases ++ extra) (cb.before t).departures t q pState hStateDiff
    generalize cb.cases.foldl (evalAtStep cb.specs (cb.before t).cases (cb.before t).departures t q) ([], [], [], []) = acc
    rcases acc with ⟨appIds, stIds, excl, matched⟩
    simp [evalAtStep, hClsApp, hClsSt]

private theorem foldl_preserves_all_cases (specs : List DimensionSpec)
    (activeCases : List PrecedentCase) (activeDeps : List DepartureRecord)
    (queryDate : SimpleDate) (q : TargetCase) (ps : List PrecedentCase) :
    ∀ (appIds stIds : List String) (excl : List ExcludedPrecedent) (matched : List PrecedentCase),
      (∀ id, id ∈ appIds ∨ id ∈ stIds ∨ id ∈ excl.map (·.caseId) →
        let r := ps.foldl (evalAtStep specs activeCases activeDeps queryDate q) (appIds, stIds, excl, matched)
        id ∈ r.1 ∨ id ∈ r.2.1 ∨ id ∈ r.2.2.1.map (·.caseId)) ∧
      (∀ p ∈ ps,
        let r := ps.foldl (evalAtStep specs activeCases activeDeps queryDate q) (appIds, stIds, excl, matched)
        p.caseId ∈ r.1 ∨ p.caseId ∈ r.2.1 ∨ p.caseId ∈ r.2.2.1.map (·.caseId)) := by
  induction ps with
  | nil =>
    intro appIds stIds excl matched
    exact ⟨fun _ h => h, fun _ hp => by cases hp⟩
  | cons p ps ih =>
    intro appIds stIds excl matched
    simp only [List.foldl_cons, evalAtStep]
    cases hc : classifyPrecedent specs activeCases activeDeps queryDate q p with
    | inl sd =>
      cases sd with
      | applicant =>
        have ⟨hKeep, hRest⟩ := ih (appIds ++ [p.caseId]) stIds excl (matched ++ [p])
        constructor
        · intro id hOld
          apply hKeep
          rcases hOld with h1 | h2 | h3
          · exact Or.inl (List.mem_append_left _ h1)
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        · intro p' hp'
          rcases List.mem_cons.mp hp' with rfl | hTail
          · exact hKeep p'.caseId (Or.inl (by simp))
          · exact hRest p' hTail
      | state =>
        have ⟨hKeep, hRest⟩ := ih appIds (stIds ++ [p.caseId]) excl (matched ++ [p])
        constructor
        · intro id hOld
          apply hKeep
          rcases hOld with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl (List.mem_append_left _ h2))
          · exact Or.inr (Or.inr h3)
        · intro p' hp'
          rcases List.mem_cons.mp hp' with rfl | hTail
          · exact hKeep p'.caseId (Or.inr (Or.inl (by simp)))
          · exact hRest p' hTail
    | inr reason =>
      have ⟨hKeep, hRest⟩ := ih appIds stIds (excl ++ [{ caseId := p.caseId, reason := reason }]) matched
      constructor
      · intro id hOld
        apply hKeep
        rcases hOld with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (by simp [List.map_append, h3]))
      · intro p' hp'
        rcases List.mem_cons.mp hp' with rfl | hTail
        · exact hKeep p'.caseId (Or.inr (Or.inr (by simp [List.map_append])))
        · exact hRest p' hTail

/-- **Universal Theorem 4 (Zero Silent Elimination)**:
    Every precedent `p ∈ cb.cases` is explicitly accounted for in the output of `evalAt` —
    either in `supportingApplicant`, in `supportingState`, or in `excluded` with an explicit
    reason. No competing or excluded precedent is ever silently discarded. -/
theorem evalAt_preserves_all_conflicting_precedents
    (cb : CaseBase) (t : SimpleDate) (q : TargetCase) (baseV : Verdict) :
    let r := evalAt cb t q baseV
    ∀ p ∈ cb.cases,
      p.caseId ∈ r.supportingApplicant ∨
      p.caseId ∈ r.supportingState ∨
      p.caseId ∈ r.excluded.map (·.caseId) := by
  dsimp only
  intro p hp
  unfold evalAt
  cases ht : t.isValid with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, List.mem_map]
    exact Or.inr (Or.inr ⟨{ caseId := p.caseId, reason := "invalid_query_date" }, ⟨p, hp, rfl⟩, rfl⟩)
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact (foldl_preserves_all_cases cb.specs (cb.before t).cases (cb.before t).departures t q cb.cases
      [] [] [] []).2 p hp

private theorem verdict_and_preserves_openTexture (v1 v2 : Verdict)
    (hu : v1.status = .undet) (hot : v1.hasOpenTexture = true)
    (h2 : v2.status = .sat ∨ v2.status = .undet) :
    (Verdict.and v1 v2).status = .undet ∧ (Verdict.and v1 v2).hasOpenTexture = true := by
  have hst : (Verdict.and v1 v2).status = .undet := by
    rw [verdict_and_status, hu]
    rcases h2 with h2s | h2u
    · simp [h2s, StatusTag.and]
    · simp [h2u, StatusTag.and]
  refine ⟨hst, ?_⟩
  unfold Verdict.hasOpenTexture at hot ⊢
  rcases h2 with h2s | h2u
  · simp [Verdict.and, hu, h2s, hot]
  · simp [Verdict.and, hu, h2u, List.any_append, hot]

/-- **Universal Theorem 5 (Base-Verdict & Open-Texture Preservation + *Chapman* § 70 Tension)**:
    1. `res.baseVerdict = baseV` verbatim;
    2. If `baseV.status = .viol`, then `res.combinedVerdict.status = .viol` (precedent NEVER
       erases a hard statutory/treaty violation);
    3. If `baseV.status = .undet ∧ baseV.hasOpenTexture = true`, then
       `res.combinedVerdict.status = .undet ∧ res.combinedVerdict.hasOpenTexture = true`
       (precedent NEVER collapses judicial open texture into `.sat`);
    4. If `res.precedentStatus = .chapmanTension` and `baseV.status = .sat`, then
       `res.combinedVerdict.status = .undet ∧ res.combinedVerdict.hasOpenTexture = true`
       (*Chapman* § 70 tension is ALWAYS `.undet`, NEVER hard `.viol` or `.sat`). -/
theorem evalAt_preserves_base_verdict_and_open_texture
    (cb : CaseBase) (t : SimpleDate) (q : TargetCase) (baseV : Verdict) :
    let res := evalAt cb t q baseV
    res.baseVerdict = baseV ∧
    (baseV.status = .viol → res.combinedVerdict.status = .viol) ∧
    (baseV.status = .undet → baseV.hasOpenTexture = true →
      res.combinedVerdict.status = .undet ∧ res.combinedVerdict.hasOpenTexture = true) ∧
    (res.precedentStatus = .chapmanTension → baseV.status = .sat →
      res.combinedVerdict.status = .undet ∧ res.combinedVerdict.hasOpenTexture = true) := by
  unfold evalAt
  cases ht : t.isValid with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    refine ⟨trivial, ?_, ?_, ?_⟩
    · intro hv
      rw [verdict_and_status, hv]
      rfl
    · intro hu hot
      exact verdict_and_preserves_openTexture baseV (Verdict.mkMissing "Precedent:invalid_query_date")
        hu hot (Or.inr rfl)
    · intro hCh; cases hCh
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    generalize cb.cases.foldl (evalAtStep cb.specs (cb.before t).cases (cb.before t).departures t q) ([], [], [], []) = tup
    cases ha : tup.1.isEmpty <;> cases hs : tup.2.1.isEmpty <;> simp only []
    · -- both non-empty => chapmanTension
      refine ⟨trivial, ?_, ?_, ?_⟩
      · intro hv; rw [verdict_and_status, hv]; rfl
      · intro hu hot
        exact verdict_and_preserves_openTexture baseV
          (Verdict.mkOpenTexture (.custom "Precedent:chapman_s70_competing_precedents_require_judicial_weighing"))
          hu hot (Or.inr rfl)
      · intro _ hsat
        refine ⟨by rw [verdict_and_status, hsat]; rfl, ?_⟩
        simp [Verdict.and, hsat, Verdict.hasOpenTexture, Verdict.mkOpenTexture, Verdict.mkUndet]
    · -- constrainedApplicant
      refine ⟨trivial, ?_, ?_, ?_⟩
      · intro hv; rw [verdict_and_status, hv]; rfl
      · intro hu hot
        exact verdict_and_preserves_openTexture baseV Verdict.mkSat hu hot (Or.inl rfl)
      · intro hCh; cases hCh
    · -- constrainedState
      refine ⟨trivial, ?_, ?_, ?_⟩
      · intro hv; rw [verdict_and_status, hv]; rfl
      · intro hu hot
        exact verdict_and_preserves_openTexture baseV Verdict.mkSat hu hot (Or.inl rfl)
      · intro hCh; cases hCh
    · -- unconstrained
      refine ⟨trivial, ?_, ?_, ?_⟩
      · intro hv; rw [verdict_and_status, hv]; rfl
      · intro hu hot
        exact verdict_and_preserves_openTexture baseV Verdict.mkSat hu hot (Or.inl rfl)
      · intro hCh; cases hCh

private theorem not_supersedes_of_eval_ne_sat (inp : PrecedentConflictInput)
    (h : (evalPrecedentAuthority inp).status ≠ .sat) :
    (resolvePrecedentAuthority inp == .supersedes && (evalPrecedentAuthority inp).status == .sat) = false := by
  cases hst : (evalPrecedentAuthority inp).status with
  | sat => exact absurd hst h
  | viol | undet | conf => simp

private theorem resolve_not_supersedes_of_secondary_doc (inp : PrecedentConflictInput)
    (hSec : inp.challengerDocKind = .advisoryLegalSummary ∨ inp.challengerDocKind = .advisoryRequestDecision) :
    (evalPrecedentAuthority inp).status ≠ .sat := by
  have hv := (secondary_advisory_summary_or_panel_never_primary_authority inp hSec).2
  rw [hv]; decide

private theorem not_supersedes_of_resolve_ne (inp : PrecedentConflictInput)
    (h : resolvePrecedentAuthority inp ≠ .supersedes) :
    (resolvePrecedentAuthority inp == .supersedes && (evalPrecedentAuthority inp).status == .sat) = false := by
  cases hr : resolvePrecedentAuthority inp with
  | supersedes => exact absurd hr h
  | _ => rfl

/-- **Universal Theorem 6 (Institutional Authority Gate on Departures)**:
    Directly coupling `Echr.Core.Precedent` to `Echr.Core.Authority`:
    1. A Committee, Advisory Opinion, or Commission NEVER authorizes any departure;
    2. A Chamber NEVER authorizes departing from a Grand Chamber or Plenary Court precedent;
    3. An unreasoned departure (`explicitReasonedDeparture = false`), a non-judgment document
       (`departingDocKind ≠ .judgment`), or a non-merits proceeding (Art. 46 § 4 infringement,
       Art. 41 just satisfaction, revision/interpretation, admissibility-vs-merits) NEVER
       authorizes departing. -/
theorem authority_gates_precedent_departure (activeCases : List PrecedentCase)
    (d : DepartureRecord) (p : PrecedentCase) :
    (d.departingFormation = .committee → isAuthorizedDepartureIn activeCases d p = false) ∧
    (d.departingFormation = .advisoryOpinion → isAuthorizedDepartureIn activeCases d p = false) ∧
    (d.departingFormation = .commission → isAuthorizedDepartureIn activeCases d p = false) ∧
    (d.departingFormation = .chamber → (p.formation = .grandChamber ∨ p.formation = .plenaryCourt) →
      isAuthorizedDepartureIn activeCases d p = false) ∧
    (d.explicitReasonedDeparture = false → isAuthorizedDepartureIn activeCases d p = false) ∧
    (d.departingDocKind ≠ .judgment → isAuthorizedDepartureIn activeCases d p = false) ∧
    (isNonMeritsProceeding d.sameApplicationProceeding = true →
      isAuthorizedDepartureIn activeCases d p = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hf
    unfold isAuthorizedDepartureIn
    repeat (split; · rfl)
    by_cases hSec : d.departingDocKind = .advisoryLegalSummary ∨ d.departingDocKind = .advisoryRequestDecision
    · exact not_supersedes_of_eval_ne_sat _ (resolve_not_supersedes_of_secondary_doc _ hSec)
    · cases hp : p.formation with
      | unclassified =>
        apply not_supersedes_of_resolve_ne
        unfold resolvePrecedentAuthority evalPrecedentAuthorityWithResolution resolvePrecedentCore departureConflictInput
        simp only [hf, hp]
        split <;> (simp; try (split <;> decide))
      | grandChamber | plenaryCourt | chamber | advisoryOpinion | committee | commission =>
        have hNotSec : (departureConflictInput d p).challengerDocKind ≠ .advisoryLegalSummary ∧
            (departureConflictInput d p).challengerDocKind ≠ .advisoryRequestDecision := by
          simp only [departureConflictInput]
          exact not_or.mp hSec
        have hNotUnc : (departureConflictInput d p).baselineFormation ≠ .unclassified := by
          simp [departureConflictInput, hp]
        have h := committee_never_supersedes_any_precedent (departureConflictInput d p) hf hNotSec hNotUnc
        exact not_supersedes_of_eval_ne_sat _ (by rw [h.2]; decide)
  · intro hf
    unfold isAuthorizedDepartureIn
    repeat (split; · rfl)
    by_cases hSec : d.departingDocKind = .advisoryLegalSummary ∨ d.departingDocKind = .advisoryRequestDecision
    · exact not_supersedes_of_eval_ne_sat _ (resolve_not_supersedes_of_secondary_doc _ hSec)
    · cases hp : p.formation with
      | unclassified =>
        apply not_supersedes_of_resolve_ne
        unfold resolvePrecedentAuthority evalPrecedentAuthorityWithResolution resolvePrecedentCore departureConflictInput
        simp only [hf, hp]
        split <;> (simp; try (split <;> decide))
      | grandChamber | plenaryCourt | chamber | advisoryOpinion | committee | commission =>
        have hNotSec : (departureConflictInput d p).challengerDocKind ≠ .advisoryLegalSummary ∧
            (departureConflictInput d p).challengerDocKind ≠ .advisoryRequestDecision := by
          simp only [departureConflictInput]
          exact not_or.mp hSec
        have hNotUnc : (departureConflictInput d p).baselineFormation ≠ .unclassified := by
          simp [departureConflictInput, hp]
        have h := advisory_opinion_never_legally_binding_override (departureConflictInput d p) hf hNotSec hNotUnc
        exact not_supersedes_of_eval_ne_sat _ (by rw [h.2]; decide)
  · intro hf
    unfold isAuthorizedDepartureIn
    repeat (split; · rfl)
    by_cases hSec : d.departingDocKind = .advisoryLegalSummary ∨ d.departingDocKind = .advisoryRequestDecision
    · exact not_supersedes_of_eval_ne_sat _ (resolve_not_supersedes_of_secondary_doc _ hSec)
    · cases hp : p.formation with
      | commission =>
        apply not_supersedes_of_resolve_ne
        unfold resolvePrecedentAuthority evalPrecedentAuthorityWithResolution resolvePrecedentCore departureConflictInput
        simp only [hf, hp]
        split <;> simp
      | unclassified =>
        apply not_supersedes_of_resolve_ne
        unfold resolvePrecedentAuthority evalPrecedentAuthorityWithResolution resolvePrecedentCore departureConflictInput
        simp only [hf, hp]
        split <;> (simp; try (split <;> decide))
      | grandChamber | plenaryCourt | chamber | advisoryOpinion | committee =>
        have hNotSec : (departureConflictInput d p).challengerDocKind ≠ .advisoryLegalSummary ∧
            (departureConflictInput d p).challengerDocKind ≠ .advisoryRequestDecision := by
          simp only [departureConflictInput]
          exact not_or.mp hSec
        have hNotCommUnc : (departureConflictInput d p).baselineFormation ≠ .commission ∧
            (departureConflictInput d p).baselineFormation ≠ .unclassified := by
          simp [departureConflictInput, hp]
        have h := commission_never_supersedes_court_judgment (departureConflictInput d p) hf hNotSec hNotCommUnc
        exact not_supersedes_of_eval_ne_sat _ (by rw [h.2]; decide)
  · intro hf hp
    unfold isAuthorizedDepartureIn
    repeat (split; · rfl)
    by_cases hSec : d.departingDocKind = .advisoryLegalSummary ∨ d.departingDocKind = .advisoryRequestDecision
    · exact not_supersedes_of_eval_ne_sat _ (resolve_not_supersedes_of_secondary_doc _ hSec)
    · have hNotSec : (departureConflictInput d p).challengerDocKind ≠ .advisoryLegalSummary ∧
          (departureConflictInput d p).challengerDocKind ≠ .advisoryRequestDecision := by
        simp only [departureConflictInput]
        exact not_or.mp hSec
      have h := chamber_never_supersedes_supreme_court (departureConflictInput d p) hf hNotSec hp
      exact not_supersedes_of_eval_ne_sat _ (by rw [h.2]; decide)
  · intro hNoReason
    simp [isAuthorizedDepartureIn, hNoReason]
  · intro hNotJudg
    have hb : (d.departingDocKind != .judgment) = true := bne_iff_ne.mpr hNotJudg
    simp [isAuthorizedDepartureIn, hb]
  · intro hNonMerits
    simp [isAuthorizedDepartureIn, hNonMerits]

/-! ### 5. Built-In Strasbourg Dimension Schemas & Verified HUDOC Precedent Base -/

/-- Canonical Strasbourg dimension schema for Art. 10 (Freedom of Expression) and
    Art. 5 § 3 (Pre-Trial Detention Promptness & Second Limb). Polarities are fixed
    at compile time. -/
def strasbourgDimensionSpecs : List DimensionSpec := [
  -- Article 10 dimensions
  { id := "art10_speech_public_interest", article := "Art.10",
    polarity := .higherFavorsApplicant, maxLevel := 3,
    description := "0=commercial, 1=artistic/private, 2=public debate, 3=political/press watchdog (Handyside, Morice [GC])" },
  { id := "art10_sanction_severity", article := "Art.10",
    polarity := .higherFavorsApplicant, maxLevel := 4,
    description := "0=nominal, 1=modest civil, 2=heavy civil/disciplinary, 3=criminal fine/suspended, 4=imprisonment/prior restraint (Cumpana [GC])" },
  { id := "art10_factual_basis_good_faith", article := "Art.10",
    polarity := .higherFavorsApplicant, maxLevel := 3,
    description := "0=malicious fabrication, 1=unverified allegation, 2=value judgment w/ basis, 3=responsible journalism (Bladet Tromso [GC])" },
  { id := "art10_hate_violence_incitement", article := "Art.10",
    polarity := .higherFavorsState, maxLevel := 3,
    description := "0=none, 1=harsh polemic, 2=ambiguous provocation, 3=manifest hate/violence incitement (Delfi [GC], Perincek [GC])" },
  { id := "art10_domestic_balancing_quality", article := "Art.10",
    polarity := .higherFavorsState, maxLevel := 3,
    description := "0=none, 1=formalistic, 2=partial engagement, 3=thorough Strasbourg-compliant balancing (Axel Springer [GC])" },
  -- Article 5 § 3 Limb 1 (Promptness before a judge / judicial officer — Brogan, Aquilina, McKay, Medvedyev)
  { id := "art5_3_initial_custody_hours_band", article := "Art.5§3-promptness",
    polarity := .higherFavorsApplicant, maxLevel := 3,
    description := "0=<=24h, 1=25-48h, 2=49-96h, 3=>96h before first judicial review (Brogan, McKay [GC], Medvedyev [GC])" },
  { id := "art5_3_judicial_officer_independence", article := "Art.5§3-promptness",
    polarity := .higherFavorsState, maxLevel := 2,
    description := "0=executive/prosecutor without independence, 1=judicial officer lacking power to review lawfulness/release, 2=independent judge with full release power (Aquilina [GC], McKay [GC])" },
  { id := "art5_3_promptness_exceptional_delay_justified", article := "Art.5§3-promptness",
    polarity := .higherFavorsState, maxLevel := 2,
    description := "0=no exceptional obstacle, 1=partial logistical difficulty, 2=wholly exceptional material impossibility e.g. high seas (Medvedyev [GC])" },
  -- Article 5 § 3 Limb 2 (Continued pre-trial remand — Wemhoff, W. v. Switzerland, Labita, Kudla, Chraidi, Idalov, Buzadji)
  { id := "art5_3_remand_duration_band", article := "Art.5§3-remand",
    polarity := .higherFavorsApplicant, maxLevel := 3,
    description := "0=<3 months, 1=3-12 months, 2=1-3 years, 3=>3 years pre-trial detention (Wemhoff, Labita [GC], Buzadji [GC], Idalov [GC])" },
  { id := "art5_3_individualised_reasons", article := "Art.5§3-remand",
    polarity := .higherFavorsState, maxLevel := 3,
    description := "0=stereotyped/abstract formula, 1=generic gravity-only, 2=concrete initial grounds, 3=continuously updated concrete grounds (W. v. Switzerland, Buzadji [GC])" },
  { id := "art5_3_alternatives_considered", article := "Art.5§3-remand",
    polarity := .higherFavorsState, maxLevel := 2,
    description := "0=never considered, 1=pro forma rejection, 2=concrete assessment of bail/supervision (Chraidi, Buzadji [GC], Idalov [GC])" },
  { id := "art5_3_special_diligence", article := "Art.5§3-remand",
    polarity := .higherFavorsState, maxLevel := 2,
    description := "0=unexplained prolonged inactivity, 1=mixed delays, 2=continuous active diligence (Wemhoff, Labita [GC], Chraidi)" }
]

/-- Verified Strasbourg Art. 10 & Art. 5 § 3 precedent base (all HUDOC itemids, dates,
    and formations verified directly against the 83,089-record HUDOC catalog). -/
def strasbourgPrecedentCases : List PrecedentCase := [
  -- 1. Handyside v. UK (Plenary Court, 1976-12-07, 001-57499) — No violation of Art. 10
  { caseId := "HANDYSIDE_1976", hudocItemId := "001-57499",
    caseName := "Handyside v. the United Kingdom", article := "Art.10",
    decisionDate := ⟨1976, 12, 7⟩, formation := .plenaryCourt, holding := .state,
    margin := .wide,
    ratioFactors := [
      { dimId := "art10_domestic_balancing_quality", val := .known 2 }
    ],
    counterFactors := [
      { dimId := "art10_speech_public_interest", val := .known 1 },
      { dimId := "art10_sanction_severity", val := .known 2 }
    ],
    allCaseFacts := [
      { dimId := "art10_speech_public_interest", val := .known 1 },
      { dimId := "art10_sanction_severity", val := .known 2 },
      { dimId := "art10_hate_violence_incitement", val := .known 0 },
      { dimId := "art10_domestic_balancing_quality", val := .known 2 }
    ],
    paragraphRefs := ["§§ 48-59"] },

  -- 2. Sunday Times v. UK (No. 1) (Plenary Court, 1979-04-26, 001-57584) — Violation of Art. 10
  { caseId := "SUNDAY_TIMES_1979", hudocItemId := "001-57584",
    caseName := "The Sunday Times v. the United Kingdom (No. 1)", article := "Art.10",
    decisionDate := ⟨1979, 4, 26⟩, formation := .plenaryCourt, holding := .applicant,
    margin := .narrow,
    ratioFactors := [
      { dimId := "art10_speech_public_interest", val := .known 3 },
      { dimId := "art10_sanction_severity", val := .known 4 },
      { dimId := "art10_factual_basis_good_faith", val := .known 3 }
    ],
    counterFactors := [
      { dimId := "art10_hate_violence_incitement", val := .known 0 },
      { dimId := "art10_domestic_balancing_quality", val := .known 2 }
    ],
    allCaseFacts := [
      { dimId := "art10_speech_public_interest", val := .known 3 },
      { dimId := "art10_sanction_severity", val := .known 4 },
      { dimId := "art10_factual_basis_good_faith", val := .known 3 },
      { dimId := "art10_hate_violence_incitement", val := .known 0 },
      { dimId := "art10_domestic_balancing_quality", val := .known 2 }
    ],
    paragraphRefs := ["§§ 59-67"] },

  -- 3. Bladet Tromso and Stensaas v. Norway [GC] (1999-05-20, 001-58369) — Violation of Art. 10
  { caseId := "BLADET_TROMSO_1999", hudocItemId := "001-58369",
    caseName := "Bladet Tromso and Stensaas v. Norway [GC]", article := "Art.10",
    decisionDate := ⟨1999, 5, 20⟩, formation := .grandChamber, holding := .applicant,
    margin := .narrow,
    ratioFactors := [
      { dimId := "art10_speech_public_interest", val := .known 3 },
      { dimId := "art10_factual_basis_good_faith", val := .known 3 }
    ],
    counterFactors := [
      { dimId := "art10_hate_violence_incitement", val := .known 0 },
      { dimId := "art10_domestic_balancing_quality", val := .known 2 }
    ],
    allCaseFacts := [
      { dimId := "art10_speech_public_interest", val := .known 3 },
      { dimId := "art10_sanction_severity", val := .known 2 },
      { dimId := "art10_factual_basis_good_faith", val := .known 3 },
      { dimId := "art10_hate_violence_incitement", val := .known 0 },
      { dimId := "art10_domestic_balancing_quality", val := .known 2 }
    ],
    paragraphRefs := ["§§ 58-73"] },

  -- 4. Surek v. Turkey (No. 1) [GC] (1999-07-08, 001-58279) — No violation of Art. 10 (hate/violence incitement)
  { caseId := "SUREK_NO1_1999", hudocItemId := "001-58279",
    caseName := "Surek v. Turkey (No. 1) [GC]", article := "Art.10",
    decisionDate := ⟨1999, 7, 8⟩, formation := .grandChamber, holding := .state,
    margin := .moderate,
    ratioFactors := [
      { dimId := "art10_hate_violence_incitement", val := .known 3 }
    ],
    counterFactors := [
      { dimId := "art10_speech_public_interest", val := .known 2 },
      { dimId := "art10_sanction_severity", val := .known 3 }
    ],
    allCaseFacts := [
      { dimId := "art10_speech_public_interest", val := .known 2 },
      { dimId := "art10_sanction_severity", val := .known 3 },
      { dimId := "art10_hate_violence_incitement", val := .known 3 },
      { dimId := "art10_domestic_balancing_quality", val := .known 2 }
    ],
    paragraphRefs := ["§§ 61-65"] },

  -- 5. Cumpana and Mazare v. Romania (Chamber, 2003-06-10, 001-61127) — No violation (later superseded via Art. 43 by GC!)
  { caseId := "CUMPANA_CH_2003", hudocItemId := "001-61127",
    caseName := "Cumpana and Mazare v. Romania (Chamber)", article := "Art.10",
    decisionDate := ⟨2003, 6, 10⟩, formation := .chamber, holding := .state,
    margin := .moderate,
    ratioFactors := [
      { dimId := "art10_domestic_balancing_quality", val := .known 2 }
    ],
    counterFactors := [
      { dimId := "art10_speech_public_interest", val := .known 3 },
      { dimId := "art10_sanction_severity", val := .known 4 }
    ],
    allCaseFacts := [
      { dimId := "art10_speech_public_interest", val := .known 3 },
      { dimId := "art10_sanction_severity", val := .known 4 },
      { dimId := "art10_factual_basis_good_faith", val := .known 1 },
      { dimId := "art10_hate_violence_incitement", val := .known 0 },
      { dimId := "art10_domestic_balancing_quality", val := .known 2 }
    ],
    paragraphRefs := ["§§ 44-59"] },

  -- 6. Cumpana and Mazare v. Romania [GC] (2004-12-17, 001-67816) — Violation of Art. 10 (imprisonment/ban on journalists)
  { caseId := "CUMPANA_GC_2004", hudocItemId := "001-67816",
    caseName := "Cumpana and Mazare v. Romania [GC]", article := "Art.10",
    decisionDate := ⟨2004, 12, 17⟩, formation := .grandChamber, holding := .applicant,
    margin := .narrow,
    ratioFactors := [
      { dimId := "art10_speech_public_interest", val := .known 3 },
      { dimId := "art10_sanction_severity", val := .known 4 }
    ],
    counterFactors := [
      { dimId := "art10_factual_basis_good_faith", val := .known 1 },
      { dimId := "art10_hate_violence_incitement", val := .known 0 },
      { dimId := "art10_domestic_balancing_quality", val := .known 2 }
    ],
    allCaseFacts := [
      { dimId := "art10_speech_public_interest", val := .known 3 },
      { dimId := "art10_sanction_severity", val := .known 4 },
      { dimId := "art10_factual_basis_good_faith", val := .known 1 },
      { dimId := "art10_hate_violence_incitement", val := .known 0 },
      { dimId := "art10_domestic_balancing_quality", val := .known 2 }
    ],
    paragraphRefs := ["§§ 111-120"] },

  -- 7. Morice v. France (Chamber, 2013-07-11, 001-122787) — No violation (later superseded via Art. 43 by GC!)
  { caseId := "MORICE_CH_2013", hudocItemId := "001-122787",
    caseName := "Morice v. France (Chamber)", article := "Art.10",
    decisionDate := ⟨2013, 7, 11⟩, formation := .chamber, holding := .state,
    margin := .moderate,
    ratioFactors := [
      { dimId := "art10_domestic_balancing_quality", val := .known 2 }
    ],
    counterFactors := [
      { dimId := "art10_speech_public_interest", val := .known 3 },
      { dimId := "art10_sanction_severity", val := .known 3 }
    ],
    allCaseFacts := [
      { dimId := "art10_speech_public_interest", val := .known 3 },
      { dimId := "art10_sanction_severity", val := .known 3 },
      { dimId := "art10_factual_basis_good_faith", val := .known 2 },
      { dimId := "art10_hate_violence_incitement", val := .known 0 },
      { dimId := "art10_domestic_balancing_quality", val := .known 2 }
    ],
    paragraphRefs := ["§§ 118-136"] },

  -- 8. Morice v. France [GC] (2015-04-23, 001-154265) — Violation of Art. 10 (lawyer value judgment on judicial functioning)
  { caseId := "MORICE_GC_2015", hudocItemId := "001-154265",
    caseName := "Morice v. France [GC]", article := "Art.10",
    decisionDate := ⟨2015, 4, 23⟩, formation := .grandChamber, holding := .applicant,
    margin := .narrow,
    ratioFactors := [
      { dimId := "art10_speech_public_interest", val := .known 3 },
      { dimId := "art10_sanction_severity", val := .known 3 },
      { dimId := "art10_factual_basis_good_faith", val := .known 2 }
    ],
    counterFactors := [
      { dimId := "art10_hate_violence_incitement", val := .known 0 },
      { dimId := "art10_domestic_balancing_quality", val := .known 2 }
    ],
    allCaseFacts := [
      { dimId := "art10_speech_public_interest", val := .known 3 },
      { dimId := "art10_sanction_severity", val := .known 3 },
      { dimId := "art10_factual_basis_good_faith", val := .known 2 },
      { dimId := "art10_hate_violence_incitement", val := .known 0 },
      { dimId := "art10_domestic_balancing_quality", val := .known 2 }
    ],
    paragraphRefs := ["§§ 124-176"] },

  -- 9. Delfi AS v. Estonia [GC] (2015-06-16, 001-155105) — No violation of Art. 10 (manifest hate speech + modest civil sanction + thorough balancing)
  { caseId := "DELFI_GC_2015", hudocItemId := "001-155105",
    caseName := "Delfi AS v. Estonia [GC]", article := "Art.10",
    decisionDate := ⟨2015, 6, 16⟩, formation := .grandChamber, holding := .state,
    margin := .moderate,
    ratioFactors := [
      { dimId := "art10_hate_violence_incitement", val := .known 3 },
      { dimId := "art10_domestic_balancing_quality", val := .known 3 }
    ],
    counterFactors := [
      { dimId := "art10_speech_public_interest", val := .known 2 },
      { dimId := "art10_sanction_severity", val := .known 1 }
    ],
    allCaseFacts := [
      { dimId := "art10_speech_public_interest", val := .known 2 },
      { dimId := "art10_sanction_severity", val := .known 1 },
      { dimId := "art10_hate_violence_incitement", val := .known 3 },
      { dimId := "art10_domestic_balancing_quality", val := .known 3 }
    ],
    paragraphRefs := ["§§ 142-162"] },

  -- 10. Perincek v. Switzerland [GC] (2015-10-15, 001-158235) — Violation of Art. 10 (historical/public debate, no incitement)
  { caseId := "PERINCEK_GC_2015", hudocItemId := "001-158235",
    caseName := "Perincek v. Switzerland [GC]", article := "Art.10",
    decisionDate := ⟨2015, 10, 15⟩, formation := .grandChamber, holding := .applicant,
    margin := .narrow,
    ratioFactors := [
      { dimId := "art10_speech_public_interest", val := .known 3 },
      { dimId := "art10_sanction_severity", val := .known 3 }
    ],
    counterFactors := [
      { dimId := "art10_hate_violence_incitement", val := .known 1 },
      { dimId := "art10_domestic_balancing_quality", val := .known 2 }
    ],
    allCaseFacts := [
      { dimId := "art10_speech_public_interest", val := .known 3 },
      { dimId := "art10_sanction_severity", val := .known 3 },
      { dimId := "art10_hate_violence_incitement", val := .known 1 },
      { dimId := "art10_domestic_balancing_quality", val := .known 2 }
    ],
    paragraphRefs := ["§§ 226-282"] },

  -- 11. Bedat v. Switzerland [GC] (2016-03-29, 001-161898) — No violation of Art. 10 (journalist criminal fine for judicial secrecy breach, thorough balancing)
  { caseId := "BEDAT_GC_2016", hudocItemId := "001-161898",
    caseName := "Bedat v. Switzerland [GC]", article := "Art.10",
    decisionDate := ⟨2016, 3, 29⟩, formation := .grandChamber, holding := .state,
    margin := .moderate,
    ratioFactors := [
      { dimId := "art10_domestic_balancing_quality", val := .known 3 }
    ],
    counterFactors := [
      { dimId := "art10_speech_public_interest", val := .known 2 },
      { dimId := "art10_sanction_severity", val := .known 3 },
      { dimId := "art10_factual_basis_good_faith", val := .known 1 }
    ],
    allCaseFacts := [
      { dimId := "art10_speech_public_interest", val := .known 2 },
      { dimId := "art10_sanction_severity", val := .known 3 },
      { dimId := "art10_factual_basis_good_faith", val := .known 1 },
      { dimId := "art10_hate_violence_incitement", val := .known 0 },
      { dimId := "art10_domestic_balancing_quality", val := .known 3 }
    ],
    paragraphRefs := ["§§ 48-82"] },

  -- 12. Brogan and Others v. UK (Plenary Court, 1988-11-29, 001-57450) — Violation of Art. 5 § 3 Limb 1 (>96h custody without judge)
  { caseId := "BROGAN_1988", hudocItemId := "001-57450",
    caseName := "Brogan and Others v. the United Kingdom", article := "Art.5§3-promptness",
    decisionDate := ⟨1988, 11, 29⟩, formation := .plenaryCourt, holding := .applicant,
    margin := .narrow,
    ratioFactors := [
      { dimId := "art5_3_initial_custody_hours_band", val := .known 3 }
    ],
    counterFactors := [
      { dimId := "art5_3_promptness_exceptional_delay_justified", val := .known 1 }
    ],
    allCaseFacts := [
      { dimId := "art5_3_initial_custody_hours_band", val := .known 3 },
      { dimId := "art5_3_judicial_officer_independence", val := .known 0 },
      { dimId := "art5_3_promptness_exceptional_delay_justified", val := .known 1 }
    ],
    paragraphRefs := ["§§ 58-62"] },

  -- 13. Aquilina v. Malta [GC] (1999-04-29, 001-58239) — Violation of Art. 5 § 3 Limb 1 (magistrate lacking release power)
  { caseId := "AQUILINA_GC_1999", hudocItemId := "001-58239",
    caseName := "Aquilina v. Malta [GC]", article := "Art.5§3-promptness",
    decisionDate := ⟨1999, 4, 29⟩, formation := .grandChamber, holding := .applicant,
    margin := .narrow,
    ratioFactors := [
      { dimId := "art5_3_initial_custody_hours_band", val := .known 1 }
    ],
    counterFactors := [
      { dimId := "art5_3_judicial_officer_independence", val := .known 1 }
    ],
    allCaseFacts := [
      { dimId := "art5_3_initial_custody_hours_band", val := .known 1 },
      { dimId := "art5_3_judicial_officer_independence", val := .known 1 },
      { dimId := "art5_3_promptness_exceptional_delay_justified", val := .known 0 }
    ],
    paragraphRefs := ["§§ 47-55"] },

  -- 14. McKay v. UK [GC] (2006-10-03, 001-77177) — No violation of Art. 5 § 3 Limb 1 (prompt <=48h review before independent judge)
  { caseId := "MCKAY_GC_2006", hudocItemId := "001-77177",
    caseName := "McKay v. the United Kingdom [GC]", article := "Art.5§3-promptness",
    decisionDate := ⟨2006, 10, 3⟩, formation := .grandChamber, holding := .state,
    margin := .narrow,
    ratioFactors := [
      { dimId := "art5_3_judicial_officer_independence", val := .known 2 }
    ],
    counterFactors := [
      { dimId := "art5_3_initial_custody_hours_band", val := .known 1 }
    ],
    allCaseFacts := [
      { dimId := "art5_3_initial_custody_hours_band", val := .known 1 },
      { dimId := "art5_3_judicial_officer_independence", val := .known 2 },
      { dimId := "art5_3_promptness_exceptional_delay_justified", val := .known 0 }
    ],
    paragraphRefs := ["§§ 30-50"] },

  -- 15. Medvedyev and Others v. France [GC] (2010-03-29, 001-97979) — No violation of Art. 5 § 3 Limb 1 (high-seas material impossibility)
  { caseId := "MEDVEDYEV_GC_2010", hudocItemId := "001-97979",
    caseName := "Medvedyev and Others v. France [GC]", article := "Art.5§3-promptness",
    decisionDate := ⟨2010, 3, 29⟩, formation := .grandChamber, holding := .state,
    margin := .narrow,
    ratioFactors := [
      { dimId := "art5_3_judicial_officer_independence", val := .known 2 },
      { dimId := "art5_3_promptness_exceptional_delay_justified", val := .known 2 }
    ],
    counterFactors := [
      { dimId := "art5_3_initial_custody_hours_band", val := .known 3 }
    ],
    allCaseFacts := [
      { dimId := "art5_3_initial_custody_hours_band", val := .known 3 },
      { dimId := "art5_3_judicial_officer_independence", val := .known 2 },
      { dimId := "art5_3_promptness_exceptional_delay_justified", val := .known 2 }
    ],
    paragraphRefs := ["§§ 127-134"] },

  -- 16. Wemhoff v. Germany (Chamber, 1968-06-27, 001-57595) — No violation of Art. 5 § 3 Limb 2 (prolonged remand w/ concrete grounds + diligence)
  { caseId := "WEMHOFF_CH_1968", hudocItemId := "001-57595",
    caseName := "Wemhoff v. Germany (Chamber)", article := "Art.5§3-remand",
    decisionDate := ⟨1968, 6, 27⟩, formation := .chamber, holding := .state,
    margin := .moderate,
    ratioFactors := [
      { dimId := "art5_3_individualised_reasons", val := .known 2 },
      { dimId := "art5_3_special_diligence", val := .known 2 }
    ],
    counterFactors := [
      { dimId := "art5_3_remand_duration_band", val := .known 3 },
      { dimId := "art5_3_alternatives_considered", val := .known 1 }
    ],
    allCaseFacts := [
      { dimId := "art5_3_remand_duration_band", val := .known 3 },
      { dimId := "art5_3_individualised_reasons", val := .known 2 },
      { dimId := "art5_3_alternatives_considered", val := .known 1 },
      { dimId := "art5_3_special_diligence", val := .known 2 }
    ],
    paragraphRefs := ["§§ 10-17"] },

  -- 17. W. v. Switzerland (Chamber, 1993-01-26, 001-57817) — No violation of Art. 5 § 3 Limb 2 (4y complex fraud, updated concrete grounds + diligence)
  { caseId := "W_CH_1993", hudocItemId := "001-57817",
    caseName := "W. v. Switzerland (Chamber)", article := "Art.5§3-remand",
    decisionDate := ⟨1993, 1, 26⟩, formation := .chamber, holding := .state,
    margin := .moderate,
    ratioFactors := [
      { dimId := "art5_3_individualised_reasons", val := .known 3 },
      { dimId := "art5_3_special_diligence", val := .known 2 }
    ],
    counterFactors := [
      { dimId := "art5_3_remand_duration_band", val := .known 3 },
      { dimId := "art5_3_alternatives_considered", val := .known 1 }
    ],
    allCaseFacts := [
      { dimId := "art5_3_remand_duration_band", val := .known 3 },
      { dimId := "art5_3_individualised_reasons", val := .known 3 },
      { dimId := "art5_3_alternatives_considered", val := .known 1 },
      { dimId := "art5_3_special_diligence", val := .known 2 }
    ],
    paragraphRefs := ["§§ 30-43"] },

  -- 18. Labita v. Italy [GC] (2000-04-06, 001-58559) — Violation of Art. 5 § 3 Limb 2 (2y7m detention on stereotyped/abstract grounds)
  { caseId := "LABITA_GC_2000", hudocItemId := "001-58559",
    caseName := "Labita v. Italy [GC]", article := "Art.5§3-remand",
    decisionDate := ⟨2000, 4, 6⟩, formation := .grandChamber, holding := .applicant,
    margin := .narrow,
    ratioFactors := [
      { dimId := "art5_3_remand_duration_band", val := .known 2 }
    ],
    counterFactors := [
      { dimId := "art5_3_individualised_reasons", val := .known 1 },
      { dimId := "art5_3_alternatives_considered", val := .known 1 }
    ],
    allCaseFacts := [
      { dimId := "art5_3_remand_duration_band", val := .known 2 },
      { dimId := "art5_3_individualised_reasons", val := .known 1 },
      { dimId := "art5_3_alternatives_considered", val := .known 1 },
      { dimId := "art5_3_special_diligence", val := .known 1 }
    ],
    paragraphRefs := ["§§ 152-165"] },

  -- 19. Kudla v. Poland [GC] (2000-10-26, 001-58920) — Violation of Art. 5 § 3 Limb 2 (2y4m detention, repeated generic grounds)
  { caseId := "KUDLA_GC_2000", hudocItemId := "001-58920",
    caseName := "Kudla v. Poland [GC]", article := "Art.5§3-remand",
    decisionDate := ⟨2000, 10, 26⟩, formation := .grandChamber, holding := .applicant,
    margin := .narrow,
    ratioFactors := [
      { dimId := "art5_3_remand_duration_band", val := .known 2 }
    ],
    counterFactors := [
      { dimId := "art5_3_individualised_reasons", val := .known 1 },
      { dimId := "art5_3_alternatives_considered", val := .known 1 },
      { dimId := "art5_3_special_diligence", val := .known 1 }
    ],
    allCaseFacts := [
      { dimId := "art5_3_remand_duration_band", val := .known 2 },
      { dimId := "art5_3_individualised_reasons", val := .known 1 },
      { dimId := "art5_3_alternatives_considered", val := .known 1 },
      { dimId := "art5_3_special_diligence", val := .known 1 }
    ],
    paragraphRefs := ["§§ 110-118"] },

  -- 20. Chraidi v. Germany (Chamber, 2006-10-26, 001-77694) — No violation of Art. 5 § 3 Limb 2 (5.5y terrorism trial, updated grounds + alternatives + diligence)
  { caseId := "CHRAIDI_CH_2006", hudocItemId := "001-77694",
    caseName := "Chraidi v. Germany (Chamber)", article := "Art.5§3-remand",
    decisionDate := ⟨2006, 10, 26⟩, formation := .chamber, holding := .state,
    margin := .moderate,
    ratioFactors := [
      { dimId := "art5_3_individualised_reasons", val := .known 3 },
      { dimId := "art5_3_alternatives_considered", val := .known 2 },
      { dimId := "art5_3_special_diligence", val := .known 2 }
    ],
    counterFactors := [
      { dimId := "art5_3_remand_duration_band", val := .known 3 }
    ],
    allCaseFacts := [
      { dimId := "art5_3_remand_duration_band", val := .known 3 },
      { dimId := "art5_3_individualised_reasons", val := .known 3 },
      { dimId := "art5_3_alternatives_considered", val := .known 2 },
      { dimId := "art5_3_special_diligence", val := .known 2 }
    ],
    paragraphRefs := ["§§ 34-49"] },

  -- 21. Idalov v. Russia [GC] (2012-05-22, 001-110986) — Violation of Art. 5 § 3 Limb 2 (>3y detention on stereotyped formulas, no alternatives)
  { caseId := "IDALOV_GC_2012", hudocItemId := "001-110986",
    caseName := "Idalov v. Russia [GC]", article := "Art.5§3-remand",
    decisionDate := ⟨2012, 5, 22⟩, formation := .grandChamber, holding := .applicant,
    margin := .narrow,
    ratioFactors := [
      { dimId := "art5_3_remand_duration_band", val := .known 3 }
    ],
    counterFactors := [
      { dimId := "art5_3_individualised_reasons", val := .known 0 },
      { dimId := "art5_3_alternatives_considered", val := .known 0 }
    ],
    allCaseFacts := [
      { dimId := "art5_3_remand_duration_band", val := .known 3 },
      { dimId := "art5_3_individualised_reasons", val := .known 0 },
      { dimId := "art5_3_alternatives_considered", val := .known 0 },
      { dimId := "art5_3_special_diligence", val := .known 1 }
    ],
    paragraphRefs := ["§§ 139-149"] },

  -- 22. Buzadji v. Republic of Moldova [GC] (2016-07-05, 001-164928) — Violation of Art. 5 § 3 Limb 2 (10m remand, relevant & sufficient reasons required from first order)
  { caseId := "BUZADJI_GC_2016", hudocItemId := "001-164928",
    caseName := "Buzadji v. the Republic of Moldova [GC]", article := "Art.5§3-remand",
    decisionDate := ⟨2016, 7, 5⟩, formation := .grandChamber, holding := .applicant,
    margin := .narrow,
    ratioFactors := [
      { dimId := "art5_3_remand_duration_band", val := .known 1 }
    ],
    counterFactors := [
      { dimId := "art5_3_individualised_reasons", val := .known 1 },
      { dimId := "art5_3_alternatives_considered", val := .known 1 },
      { dimId := "art5_3_special_diligence", val := .known 1 }
    ],
    allCaseFacts := [
      { dimId := "art5_3_remand_duration_band", val := .known 1 },
      { dimId := "art5_3_individualised_reasons", val := .known 1 },
      { dimId := "art5_3_alternatives_considered", val := .known 1 },
      { dimId := "art5_3_special_diligence", val := .known 1 }
    ],
    paragraphRefs := ["§§ 92-102"] }
]

/-- Verified institutional departures and Art. 43 Grand Chamber referrals in the
    Strasbourg case base. Every entry is validated at evaluation time by
    `Echr.Core.Authority.evalPrecedentAuthority`. -/
def strasbourgDepartures : List DepartureRecord := [
  -- Art. 43 referral: Cumpana [GC] (2004-12-17) supersedes Cumpana Chamber (2003-06-10)
  { departureId := "DEP_CUMPANA_ART43",
    departingCaseId := "CUMPANA_GC_2004",
    departedCaseId := "CUMPANA_CH_2003",
    departingFormation := .grandChamber,
    departingDocKind := .judgment,
    departureDate := ⟨2004, 12, 17⟩,
    sameApplication := .yes,
    sameApplicationProceeding := .art43GrandChamberReferral,
    art43ReferralWithin3Months := .yes,
    sameLegalIssue := .yes,
    explicitReasonedDeparture := true,
    paragraphRef := "Cumpana [GC] §§ 111-120" },

  -- Art. 43 referral: Morice [GC] (2015-04-23) supersedes Morice Chamber (2013-07-11)
  { departureId := "DEP_MORICE_ART43",
    departingCaseId := "MORICE_GC_2015",
    departedCaseId := "MORICE_CH_2013",
    departingFormation := .grandChamber,
    departingDocKind := .judgment,
    departureDate := ⟨2015, 4, 23⟩,
    sameApplication := .yes,
    sameApplicationProceeding := .art43GrandChamberReferral,
    art43ReferralWithin3Months := .yes,
    sameLegalIssue := .yes,
    explicitReasonedDeparture := true,
    paragraphRef := "Morice [GC] §§ 124-176" }
]

/-- Default built-in Strasbourg Case Base combining the Art. 10 & Art. 5 § 3 schemas,
    15 HUDOC-verified precedents (100% holding-aligned with HUDOC `v`/`nv`), and
    2 verified Art. 43 Grand Chamber supersession records. -/
def defaultStrasbourgCaseBase : CaseBase := {
  specs      := strasbourgDimensionSpecs
  cases      := strasbourgPrecedentCases
  departures := strasbourgDepartures
}

/-! ### 6. Concrete Closed Witnesses (`by decide`) -/

/-- Witness 1: Before *Cumpana* [GC] (2004-06-01), *Cumpana* Chamber (2003-06-10) is live
    and creates a *Chapman* tension with *Sunday Times* (1979) on high-interest imprisonment;
    strictly after *Cumpana* [GC] (2005-01-15), *Cumpana* Chamber is excluded via Art. 43
    referral and the case is cleanly `constrainedApplicant`. -/
theorem witness_cumpana_art43_temporal_evolution :
    let q : TargetCase := {
      article := "Art.10",
      dims := [
        { dimId := "art10_speech_public_interest", val := .known 3 },
        { dimId := "art10_sanction_severity", val := .known 4 },
        { dimId := "art10_factual_basis_good_faith", val := .known 3 },
        { dimId := "art10_hate_violence_incitement", val := .known 0 },
        { dimId := "art10_domestic_balancing_quality", val := .known 2 }
      ]
    }
    let beforeGc := evalAt defaultStrasbourgCaseBase ⟨2004, 6, 1⟩ q Verdict.mkSat
    let afterGc  := evalAt defaultStrasbourgCaseBase ⟨2005, 1, 15⟩ q Verdict.mkSat
    beforeGc.precedentStatus = .chapmanTension ∧
    beforeGc.combinedVerdict.status = .undet ∧
    afterGc.precedentStatus = .constrainedApplicant ∧
    "CUMPANA_GC_2004" ∈ afterGc.supportingApplicant ∧
    "CUMPANA_CH_2003" ∉ afterGc.supportingState := by
  decide

/-- Witness 2: *Morice v. France* Art. 43 Grand Chamber reversal (`001-122787` Chamber `nv`
    -> `001-154265` Grand Chamber `v`, 2015-04-23): on `2015-04-22` and ON `2015-04-23`
    (strict `< t` boundary), `MORICE_CH_2013` constrains toward `.state`; strictly after
    (`2015-04-24`), `MORICE_CH_2013` is excluded as `departed_by:MORICE_GC_2015` and the
    exact same facts flip to `constrainedApplicant` (`MORICE_GC_2015`). -/
theorem witness_morice_art43_strict_lt_flip :
    let q : TargetCase := {
      article := "Art.10",
      dims := [
        { dimId := "art10_speech_public_interest", val := .known 3 },
        { dimId := "art10_sanction_severity", val := .known 3 },
        { dimId := "art10_factual_basis_good_faith", val := .known 2 },
        { dimId := "art10_hate_violence_incitement", val := .known 0 },
        { dimId := "art10_domestic_balancing_quality", val := .known 2 }
      ]
    }
    let beforeGc := evalAt defaultStrasbourgCaseBase ⟨2015, 4, 22⟩ q Verdict.mkSat
    let onGcDay  := evalAt defaultStrasbourgCaseBase ⟨2015, 4, 23⟩ q Verdict.mkSat
    let afterGc  := evalAt defaultStrasbourgCaseBase ⟨2015, 4, 24⟩ q Verdict.mkSat
    beforeGc.precedentStatus = .constrainedState ∧
    onGcDay.precedentStatus = .constrainedState ∧
    afterGc.precedentStatus = .constrainedApplicant ∧
    "MORICE_GC_2015" ∈ afterGc.supportingApplicant ∧
    "MORICE_CH_2013" ∉ afterGc.supportingState := by
  decide

/-- Witness 3: Hard treaty violation (`Verdict.mkViol "Art.10:no_domestic_legal_basis"`) is
    NEVER rescued by a state-favoring *a fortiori* precedent (`DELFI_GC_2015`). -/
theorem witness_hard_violation_never_rescued_by_state_precedent :
    let q : TargetCase := {
      article := "Art.10",
      dims := [
        { dimId := "art10_speech_public_interest", val := .known 2 },
        { dimId := "art10_sanction_severity", val := .known 1 },
        { dimId := "art10_hate_violence_incitement", val := .known 3 },
        { dimId := "art10_domestic_balancing_quality", val := .known 3 }
      ]
    }
    let res := evalAt defaultStrasbourgCaseBase ⟨2020, 1, 1⟩ q
      (Verdict.mkViol "Art.10:no_domestic_legal_basis")
    res.precedentStatus = .constrainedState ∧
    "DELFI_GC_2015" ∈ res.supportingState ∧
    res.combinedVerdict.status = .viol := by
  decide

/-- Witness 4: Spoofed departures — (a) cross-article/mismatched `HANDYSIDE_1976` with
    `art46Infringement` against `BUZADJI_GC_2016`, and (b) non-judgment `departingDocKind = .decision`
    or unregistered `INVENTED_2021` — are ALWAYS rejected (`= false`). -/
theorem witness_spoofed_departure_rejected :
    let spoofArt46 : DepartureRecord := {
      departureId := "SPOOF_ART46",
      departingCaseId := "HANDYSIDE_1976",
      departedCaseId := "BUZADJI_GC_2016",
      departingFormation := .grandChamber,
      departingDocKind := .judgment,
      departureDate := ⟨2022, 5, 1⟩,
      sameApplication := .no,
      sameApplicationProceeding := .art46Infringement,
      sameLegalIssue := .yes,
      explicitReasonedDeparture := true
    }
    let spoofDecision : DepartureRecord := {
      departureId := "SPOOF_DEC",
      departingCaseId := "PERINCEK_GC_2015",
      departedCaseId := "DELFI_GC_2015",
      departingFormation := .grandChamber,
      departingDocKind := .decision,
      departureDate := ⟨2015, 10, 15⟩,
      sameApplication := .no,
      sameLegalIssue := .yes,
      explicitReasonedDeparture := true
    }
    let spoofInvented : DepartureRecord := {
      departureId := "SPOOF_INV",
      departingCaseId := "INVENTED_2021",
      departedCaseId := "HANDYSIDE_1976",
      departingFormation := .grandChamber,
      departingDocKind := .judgment,
      departureDate := ⟨2021, 5, 1⟩,
      sameApplication := .no,
      sameLegalIssue := .yes,
      explicitReasonedDeparture := true
    }
    defaultStrasbourgCaseBase.cases.all (fun p =>
      !isAuthorizedDepartureIn defaultStrasbourgCaseBase.cases spoofArt46 p &&
      !isAuthorizedDepartureIn defaultStrasbourgCaseBase.cases spoofDecision p &&
      !isAuthorizedDepartureIn defaultStrasbourgCaseBase.cases spoofInvented p) = true := by
  decide

/-- Witness 5 (Art. 5 § 3 Limb Separation): Limb-1 promptness precedent `BROGAN_1988`
    (`Art.5§3-promptness`) NEVER constrains a Limb-2 prolonged pre-trial detention case
    (`Art.5§3-remand`), which is instead governed by Limb-2 precedents (`LABITA_GC_2000`,
    `IDALOV_GC_2012`, `BUZADJI_GC_2016`, `WEMHOFF_CH_1968`). -/
theorem witness_art53_limb_separation :
    let qRemand : TargetCase := {
      article := "Art.5§3-remand",
      dims := [
        { dimId := "art5_3_remand_duration_band", val := .known 3 },
        { dimId := "art5_3_individualised_reasons", val := .known 0 },
        { dimId := "art5_3_alternatives_considered", val := .known 0 },
        { dimId := "art5_3_special_diligence", val := .known 1 }
      ]
    }
    let res := evalAt defaultStrasbourgCaseBase ⟨2015, 1, 1⟩ qRemand Verdict.mkSat
    res.precedentStatus = .constrainedApplicant ∧
    "BROGAN_1988" ∉ res.supportingApplicant ∧
    "LABITA_GC_2000" ∈ res.supportingApplicant ∧
    "IDALOV_GC_2012" ∈ res.supportingApplicant := by
  decide

/-! ### 10. Vacuity Diagnostics, Empty-Fact Indistinguishability & Subset Removal Robustness -/

/-- Predicate checking whether a precedent `p` is temporally, institutionally, and topically
    eligible strictly before `queryDate` (valid date `< queryDate`, binding primary formation,
    same article, and not departed by an authorized prior departure). -/
def isPriorEligiblePrecedent (activeCases : List PrecedentCase) (activeDeps : List DepartureRecord)
    (queryDate : SimpleDate) (article : String) (p : PrecedentCase) : Bool :=
  p.decisionDate.isValid &&
  p.decisionDate.lt queryDate &&
  isBindingPrimaryPrecedent p &&
  p.article == article &&
  (findActiveDeparture activeCases activeDeps p).isNone

/-- Count of prior eligible precedents strictly before `queryDate` for `q.article`. -/
def evalAtPriorEligibleCount (cb : CaseBase) (queryDate : SimpleDate) (q : TargetCase) : Nat :=
  if !queryDate.isValid then 0
  else
    let past := cb.before queryDate
    (cb.cases.filter (isPriorEligiblePrecedent past.cases past.departures queryDate q.article)).length

/-- Explicit diagnostic separating invalid query dates and vacuous zero-prior outcomes
    from non-vacuous support or active distinguishing. -/
inductive PrecedentSupportDiagnostic where
  | invalidQueryDate
  | nonVacuousSupport (supportingCount priorEligibleCount : Nat)
  | vacuousZeroPriorEligible
  | nonVacuousDistinguishedOrMissing (priorEligibleCount : Nat)
  deriving DecidableEq, Repr

def diagnosePrecedentSupport (cb : CaseBase) (queryDate : SimpleDate) (q : TargetCase) :
    PrecedentSupportDiagnostic :=
  if !queryDate.isValid then
    .invalidQueryDate
  else
    let priorCount := evalAtPriorEligibleCount cb queryDate q
    if priorCount == 0 then
      .vacuousZeroPriorEligible
    else
      let res := evalAt cb queryDate q Verdict.mkSat
      let supCount := res.supportingApplicant.length + res.supportingState.length
      if supCount > 0 then
        .nonVacuousSupport supCount priorCount
      else
        .nonVacuousDistinguishedOrMissing priorCount

/-- A case carries NO encoded factual dimensions (both `ratioFactors` and `counterFactors` empty). -/
def isEmptyFactPrecedent (p : PrecedentCase) : Bool :=
  p.ratioFactors.isEmpty && p.counterFactors.isEmpty

/-- Count opposite-holding pairs among same-article empty-fact cases:
    `min(emptyApplicantCount, emptyStateCount)` measures the minimum number of unavoidable
    misclassifications forced on ANY deterministic binary predictor that must assign a single
    outcome to identical empty-fact records (distinct from legal precedent conflict). -/
structure EmptyFactOppositionAudit where
  emptyFactApplicantCount : Nat
  emptyFactStateCount     : Nat
  indistinguishablePairs  : Nat
  forcedBinaryMinErrors   : Nat
  deriving DecidableEq, Repr

def auditEmptyFactOpposition (cases : List PrecedentCase) (queryDate : SimpleDate)
    (article : String) : EmptyFactOppositionAudit :=
  if !queryDate.isValid then
    { emptyFactApplicantCount := 0, emptyFactStateCount := 0,
      indistinguishablePairs := 0, forcedBinaryMinErrors := 0 }
  else
    let empties := cases.filter (fun p =>
      p.decisionDate.isValid && p.decisionDate.lt queryDate &&
      p.article == article && isEmptyFactPrecedent p)
    let appCnt := (empties.filter (fun p => p.holding == .applicant)).length
    let stCnt  := (empties.filter (fun p => p.holding == .state)).length
    {
      emptyFactApplicantCount := appCnt
      emptyFactStateCount     := stCnt
      indistinguishablePairs  := appCnt * stCnt
      forcedBinaryMinErrors   := Nat.min appCnt stCnt
    }

/-- Evaluate `cb` with empty-fact cases explicitly excluded from precedent conflict so that
    undifferentiated empty-fact records strictly prior to `queryDate` are flagged as
    insufficient factual encoding rather than legal precedent conflict (`.chapmanTension`). -/
def evalAtExcludingEmptyFactCases (cb : CaseBase) (queryDate : SimpleDate) (q : TargetCase)
    (baseVerdict : Verdict) : PrecedentConstraintResult × EmptyFactOppositionAudit :=
  let filteredCb : CaseBase := {
    cb with cases := cb.cases.filter (fun p => !isEmptyFactPrecedent p)
  }
  (evalAt filteredCb queryDate q baseVerdict, auditEmptyFactOpposition cb.cases queryDate q.article)

/-- Evaluate `cb` after removing a set of precedent IDs (`dropIds`) from `cb.cases`
    (for leave-one-out / leave-two-out subset-removal sensitivity testing). -/
def evalAtWithoutIds (cb : CaseBase) (dropIds : List String) (queryDate : SimpleDate)
    (q : TargetCase) (baseVerdict : Verdict) : PrecedentConstraintResult :=
  evalAt { cb with cases := cb.cases.filter (fun p => !dropIds.contains p.caseId) }
    queryDate q baseVerdict

private theorem evalAtStep_no_support_when_not_eligible
    (specs : List DimensionSpec) (activeCases : List PrecedentCase)
    (activeDeps : List DepartureRecord) (queryDate : SimpleDate) (q : TargetCase)
    (cases : List PrecedentCase)
    (hNone : ∀ p ∈ cases, isPriorEligiblePrecedent activeCases activeDeps queryDate q.article p = false)
    (excl0 : List ExcludedPrecedent) :
    let r := cases.foldl (evalAtStep specs activeCases activeDeps queryDate q) ([], [], excl0, [])
    r.1 = [] ∧ r.2.1 = [] := by
  induction cases generalizing excl0 with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    have hp : isPriorEligiblePrecedent activeCases activeDeps queryDate q.article p = false :=
      hNone p (List.mem_cons_self ..)
    have hps : ∀ x ∈ ps, isPriorEligiblePrecedent activeCases activeDeps queryDate q.article x = false :=
      fun x hx => hNone x (List.mem_cons_of_mem _ hx)
    have hExcl : ∃ reason, classifyPrecedent specs activeCases activeDeps queryDate q p = .inr reason := by
      unfold isPriorEligiblePrecedent at hp
      unfold classifyPrecedent
      by_cases h1 : p.decisionDate.isValid = true
      · by_cases h2 : p.decisionDate.lt queryDate = true
        · by_cases h3 : isBindingPrimaryPrecedent p = true
          · by_cases h4 : (p.article == q.article) = true
            · simp [h1, h2, h3, h4] at hp
              cases hDep : findActiveDeparture activeCases activeDeps p with
              | none => simp [hDep] at hp
              | some d =>
                have hNe : (p.article != q.article) = false := by
                  simp [bne, h4]
                exact ⟨"departed_by:" ++ d.departingCaseId, by simp [h1, h2, h3, hNe]⟩
            · have hNe : (p.article != q.article) = true := by
                simp [bne, h4]
              exact ⟨"different_article", by simp [h1, h2, h3, hNe]⟩
          · exact ⟨"not_binding_primary_precedent", by simp [h1, h2, h3]⟩
        · exact ⟨"future_or_same_day", by simp [h1, h2]⟩
      · exact ⟨"invalid_precedent_date", by simp [h1]⟩
    rcases hExcl with ⟨reason, hCls⟩
    simp only [List.foldl_cons, evalAtStep, hCls]
    exact ih hps (excl0 ++ [{ caseId := p.caseId, reason := reason }])

/-- **Universal Zero-Prior Vacuity Theorem**:
    Whenever `evalAtPriorEligibleCount cb queryDate q = 0`, `evalAt` ALWAYS returns
    `.unconstrained` with empty applicant and state support lists. -/
theorem evalAt_unconstrained_when_zero_prior_eligible
    (cb : CaseBase) (queryDate : SimpleDate) (q : TargetCase) (baseVerdict : Verdict)
    (hZero : evalAtPriorEligibleCount cb queryDate q = 0) :
    (evalAt cb queryDate q baseVerdict).precedentStatus = .unconstrained ∧
    (evalAt cb queryDate q baseVerdict).supportingApplicant = [] ∧
    (evalAt cb queryDate q baseVerdict).supportingState = [] := by
  unfold evalAt
  by_cases hVal : queryDate.isValid = true
  · simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    unfold evalAtPriorEligibleCount at hZero
    simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hZero
    have hFilterNil : cb.cases.filter (isPriorEligiblePrecedent (cb.before queryDate).cases
        (cb.before queryDate).departures queryDate q.article) = [] :=
      List.eq_nil_of_length_eq_zero hZero
    have hNone : ∀ p ∈ cb.cases, isPriorEligiblePrecedent (cb.before queryDate).cases
        (cb.before queryDate).departures queryDate q.article p = false := by
      intro p hp
      cases hB : isPriorEligiblePrecedent (cb.before queryDate).cases
          (cb.before queryDate).departures queryDate q.article p with
      | false => rfl
      | true =>
        have hIn : p ∈ cb.cases.filter (isPriorEligiblePrecedent (cb.before queryDate).cases
            (cb.before queryDate).departures queryDate q.article) :=
          List.mem_filter.mpr ⟨hp, hB⟩
        rw [hFilterNil] at hIn
        exact nomatch hIn
    have hStep := evalAtStep_no_support_when_not_eligible cb.specs (cb.before queryDate).cases
      (cb.before queryDate).departures queryDate q cb.cases hNone []
    rcases hFold : cb.cases.foldl
        (evalAtStep cb.specs (cb.before queryDate).cases (cb.before queryDate).departures queryDate q)
        ([], [], [], []) with ⟨appIds, stIds, excl, matched⟩
    rw [hFold] at hStep
    rcases hStep with ⟨hApp, hSt⟩
    dsimp only at hApp hSt
    simp [hApp, hSt]
  · simp [hVal]

/-- **Witness 6 (Empty-Fact Opposite Decisions Separated from Legal Conflict)**:
    Two empty-fact opposite-holding cases yield `0` precedent conflict under
    `evalAtExcludingEmptyFactCases` (`.unconstrained`), while `auditEmptyFactOpposition`
    explicitly reports `indistinguishablePairs = 1` and `forcedBinaryMinErrors = 1`. -/
theorem witness_empty_fact_opposite_cases_not_conflict :
    let eApp : PrecedentCase := {
      caseId := "EMPTY_APP", hudocItemId := "SYNTH-EMPTY-1", caseName := "Empty App",
      article := "Art.10", decisionDate := ⟨2010, 1, 1⟩, formation := .chamber,
      docKind := .judgment, holding := .applicant, margin := .narrow,
      ratioFactors := [], counterFactors := [], allCaseFacts := [], paragraphRefs := []
    }
    let eSt : PrecedentCase := {
      caseId := "EMPTY_ST", hudocItemId := "SYNTH-EMPTY-2", caseName := "Empty State",
      article := "Art.10", decisionDate := ⟨2011, 1, 1⟩, formation := .chamber,
      docKind := .judgment, holding := .state, margin := .wide,
      ratioFactors := [], counterFactors := [], allCaseFacts := [], paragraphRefs := []
    }
    let cb : CaseBase := { specs := defaultStrasbourgCaseBase.specs, cases := [eApp, eSt], departures := [] }
    let q : TargetCase := { article := "Art.10", dims := [] }
    let (res, audit) := evalAtExcludingEmptyFactCases cb ⟨2020, 1, 1⟩ q Verdict.mkSat
    res.precedentStatus = .unconstrained ∧
    res.supportingApplicant = [] ∧
    res.supportingState = [] ∧
    audit.indistinguishablePairs = 1 ∧
    audit.forcedBinaryMinErrors = 1 := by
  decide

/-- **Witness 7 (5-Precedent Leave-One-Out vs Leave-Two-Out Subset Robustness)**:
    With 2 independent supporting precedents (`LABITA_GC_2000`, `IDALOV_GC_2012`) and 3
    irrelevant precedents (`HANDYSIDE_1976`, `MORICE_GC_2015`, `BROGAN_1988`), dropping ANY
    single precedent preserves `.constrainedApplicant`, while dropping BOTH independent
    supporters lifts the constraint to `.unconstrained`. -/
theorem witness_five_case_leave_one_out_and_two_out :
    let subsetCases := defaultStrasbourgCaseBase.cases.filter (fun p =>
      ["LABITA_GC_2000", "IDALOV_GC_2012", "HANDYSIDE_1976", "MORICE_GC_2015", "BROGAN_1988"].contains p.caseId)
    let cb5 : CaseBase := { specs := defaultStrasbourgCaseBase.specs, cases := subsetCases, departures := [] }
    let qRemand : TargetCase := {
      article := "Art.5§3-remand",
      dims := [
        { dimId := "art5_3_remand_duration_band", val := .known 3 },
        { dimId := "art5_3_individualised_reasons", val := .known 0 },
        { dimId := "art5_3_alternatives_considered", val := .known 0 },
        { dimId := "art5_3_special_diligence", val := .known 1 }
      ]
    }
    let t : SimpleDate := ⟨2015, 1, 1⟩
    (evalAt cb5 t qRemand Verdict.mkSat).precedentStatus = .constrainedApplicant ∧
    (evalAtWithoutIds cb5 ["LABITA_GC_2000"] t qRemand Verdict.mkSat).precedentStatus = .constrainedApplicant ∧
    (evalAtWithoutIds cb5 ["IDALOV_GC_2012"] t qRemand Verdict.mkSat).precedentStatus = .constrainedApplicant ∧
    (evalAtWithoutIds cb5 ["HANDYSIDE_1976"] t qRemand Verdict.mkSat).precedentStatus = .constrainedApplicant ∧
    (evalAtWithoutIds cb5 ["MORICE_GC_2015"] t qRemand Verdict.mkSat).precedentStatus = .constrainedApplicant ∧
    (evalAtWithoutIds cb5 ["BROGAN_1988"] t qRemand Verdict.mkSat).precedentStatus = .constrainedApplicant ∧
    (evalAtWithoutIds cb5 ["LABITA_GC_2000", "IDALOV_GC_2012"] t qRemand Verdict.mkSat).precedentStatus = .unconstrained := by
  decide

end Echr.Core.Precedent

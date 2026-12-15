/-
  Echr/Core/ReadingInvariance.lean
  Reading-Invariant Strasbourg Precedent Reasoning, Maximal Applicable Ratios,
  Distinguishing Factors, and Counterfactual Flip Witnesses (Lean 4).

  Design principles:
    - Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
    - Strictly layered ON TOP OF `Echr.Core.Precedent` and `Echr.Core.Authority`.
    - Solves precedent ratio indeterminacy: even when lawyers agree on all established
      facts (`allCaseFacts`) of a prior judgment `p`, they may legitimately disagree on
      which subset of facts constituted the *ratio decidendi* vs *obiter dicta*.
    - Models a `CaseReadingSpace` associating each precedent `p` with a finite non-empty
      set of admissible readings `R(p)`.
    - Proves a polynomial-time (`O(|cb| * max |R(p)|)`) soundness and constructive
      completeness theorem quantifying universally over the exponentially large product
      space `∏_{p ∈ cb} R(p)` of ALL global reading assignments:
        * `.invariantApplicant`      ↔ EVERY global reading yields `.constrainedApplicant`
        * `.invariantState`          ↔ EVERY global reading yields `.constrainedState`
        * `.invariantChapmanTension` ↔ EVERY global reading yields `.chapmanTension`
        * `.invariantUnconstrained`  ↔ EVERY global reading yields `.unconstrained`
        * `.readingSensitive`        ↔ THERE EXIST two valid global readings yielding
                                       DISTINCT `PrecedentStatus` values (conjoins `.openTexture`)
    - Also proves refinement monotonicity, base `.viol`/`.undet` preservation, strict
      `< t` no-future-leakage, maximal applicable ratio soundness & maximality, exact
      distinguishing-factor `↔`, and counterfactual flip witness soundness.
-/

import Lean.Data.Json
import Echr.Core.Date
import Echr.Core.Verdict
import Echr.Core.Partial
import Echr.Core.Authority
import Echr.Core.Defeasible
import Echr.Core.Precedent

namespace Echr.Core.ReadingInvariance

open Lean
open Echr.Core.Date
open Echr.Core.Verdict
open Echr.Core.Partial
open Echr.Core.Authority
open Echr.Core.Defeasible
open Echr.Core.Precedent

/-! ### 1. Admissible Readings & Product Reading Space -/

/-- One legally defensible reading of a precedent's *ratio decidendi* and overcome
    counter-factors drawn from `p.allCaseFacts`. -/
structure AdmissibleReading where
  readingId      : String
  ratioFactors   : List DimAssignment
  counterFactors : List DimAssignment := []
  deriving DecidableEq, Repr

/-- Original reading encoded directly on `PrecedentCase`. -/
def originalReading (p : PrecedentCase) : AdmissibleReading := {
  readingId      := "canonical"
  ratioFactors   := p.ratioFactors
  counterFactors := p.counterFactors
}

/-- Check whether `r` is a well-formed admissible reading of `p`:
    - `ratioFactors` is non-empty and all entries have `.known _` values;
    - every factor in `ratioFactors` and `counterFactors` appears in `p.allCaseFacts`;
    - no dimension id appears in both `ratioFactors` and `counterFactors`. -/
def isAdmissibleReadingFor (p : PrecedentCase) (r : AdmissibleReading) : Bool :=
  !r.ratioFactors.isEmpty &&
  r.ratioFactors.all (fun a => match a.val with | .known _ => true | _ => false) &&
  r.ratioFactors.all (fun a => p.allCaseFacts.contains a) &&
  r.counterFactors.all (fun a => p.allCaseFacts.contains a) &&
  r.ratioFactors.all (fun a => !(r.counterFactors.any (fun c => c.dimId == a.dimId)))

/-- Apply reading `r` to precedent `p`, preserving all HUDOC metadata, formation,
    date, holding, margin, `allCaseFacts`, and `paragraphRefs` verbatim. -/
def applyReading (p : PrecedentCase) (r : AdmissibleReading) : PrecedentCase :=
  { p with ratioFactors := r.ratioFactors, counterFactors := r.counterFactors }

/-- One precedent together with its non-empty family of admissible readings. -/
structure ReadingEntry where
  baseCase : PrecedentCase
  readings : List AdmissibleReading
  deriving DecidableEq, Repr

/-- Full reading space over a Strasbourg case base. -/
structure CaseReadingSpace where
  specs      : List DimensionSpec
  entries    : List ReadingEntry
  departures : List DepartureRecord
  deriving DecidableEq, Repr

/-- Extract the underlying base `CaseBase` (ignoring reading variants). -/
def CaseReadingSpace.baseCaseBase (rs : CaseReadingSpace) : CaseBase := {
  specs      := rs.specs
  cases      := rs.entries.map (·.baseCase)
  departures := rs.departures
}

/-- Instantiate `rs` with a concrete list of chosen `PrecedentCase` readings. -/
def CaseReadingSpace.toCaseBaseWith (rs : CaseReadingSpace) (chosen : List PrecedentCase) : CaseBase := {
  specs      := rs.specs
  cases      := chosen
  departures := rs.departures
}

/-- Inductive characterization of a global reading assignment `cs ∈ ∏_{e ∈ es} e.readings`. -/
inductive IsGlobalReading : List ReadingEntry → List PrecedentCase → Prop where
  | nil : IsGlobalReading [] []
  | cons {e : ReadingEntry} {r : AdmissibleReading} {es : List ReadingEntry} {cs : List PrecedentCase}
      (hr : r ∈ e.readings) (hrest : IsGlobalReading es cs) :
      IsGlobalReading (e :: es) (applyReading e.baseCase r :: cs)

/-- Reading-space refinement: same base cases, each entry's reading set is a non-empty subset. -/
inductive RefinesEntries : List ReadingEntry → List ReadingEntry → Prop where
  | nil : RefinesEntries [] []
  | cons {e' e : ReadingEntry} {es' es : List ReadingEntry}
      (hBase : e'.baseCase = e.baseCase)
      (hNonEmpty : e'.readings ≠ [])
      (hSub : ∀ r, r ∈ e'.readings → r ∈ e.readings)
      (hRest : RefinesEntries es' es) :
      RefinesEntries (e' :: es') (e :: es)

/-! ### 2. Polynomial-Time Reading-Invariant Evaluator -/

/-- Outcome of universal quantification over all global reading assignments. -/
inductive InvariantStatus where
  | invariantApplicant
  | invariantState
  | invariantChapmanTension
  | invariantUnconstrained
  | readingSensitive
  deriving DecidableEq, Repr

def InvariantStatus.toCode : InvariantStatus → String
  | .invariantApplicant      => "invariant_applicant"
  | .invariantState          => "invariant_state"
  | .invariantChapmanTension => "invariant_chapman_tension"
  | .invariantUnconstrained  => "invariant_unconstrained"
  | .readingSensitive        => "reading_sensitive"

/-- Complete auditable result of reading-invariant precedent evaluation. -/
structure ReadingInvariantResult where
  queryDate           : SimpleDate
  article             : String
  baseVerdict         : Verdict
  combinedVerdict     : Verdict
  invariantStatus     : InvariantStatus
  mustSupportApplicant : List String
  maySupportApplicant  : List String
  mustSupportState     : List String
  maySupportState      : List String
  readingSensitiveIds  : List String
  excluded             : List ExcludedPrecedent
  deriving Repr

/-- Per-entry classification relative to `activeCases` and `activeDeps` strictly before `queryDate`.
    Returns `(mustApp, mayApp, mustState, mayState, sensitive, excluded)`. -/
def classifyEntry (specs : List DimensionSpec) (activeCases : List PrecedentCase)
    (activeDeps : List DepartureRecord) (queryDate : SimpleDate) (q : TargetCase)
    (e : ReadingEntry) :
    (Bool × Bool × Bool × Bool × Bool × Option ExcludedPrecedent) :=
  let p := e.baseCase
  if !p.decisionDate.isValid then
    (false, false, false, false, false, some { caseId := p.caseId, reason := "invalid_precedent_date" })
  else if !p.decisionDate.lt queryDate then
    (false, false, false, false, false, some { caseId := p.caseId, reason := "future_or_same_day" })
  else if !isBindingPrimaryPrecedent p then
    (false, false, false, false, false, some { caseId := p.caseId, reason := "not_binding_primary_precedent" })
  else if p.article != q.article then
    (false, false, false, false, false, some { caseId := p.caseId, reason := "different_article" })
  else
    match findActiveDeparture activeCases activeDeps p with
    | some d =>
      (false, false, false, false, false, some { caseId := p.caseId, reason := "departed_by:" ++ d.departingCaseId })
    | none =>
      let rs := if e.readings.isEmpty then [originalReading p] else e.readings
      let mustMatch := rs.all (fun r => precedentAppliesAFortiori specs (applyReading p r) q)
      let mayMatch  := rs.any (fun r => precedentAppliesAFortiori specs (applyReading p r) q)
      let sens      := mayMatch && !mustMatch
      match p.holding with
      | .applicant =>
        if mayMatch then (mustMatch, true, false, false, sens, none)
        else (false, false, false, false, false, some { caseId := p.caseId, reason := "distinguished_all_readings" })
      | .state =>
        if mayMatch then (false, false, mustMatch, true, sens, none)
        else (false, false, false, false, false, some { caseId := p.caseId, reason := "distinguished_all_readings" })

/-- Combine `must`/`may` sets into the exact `InvariantStatus`. -/
def resolveInvariantStatus (mustApp mayApp mustSt maySt : List String) : InvariantStatus :=
  match mustApp.isEmpty, mayApp.isEmpty, mustSt.isEmpty, maySt.isEmpty with
  | false, _,     true,  true  => .invariantApplicant
  | true,  true,  false, _     => .invariantState
  | false, _,     false, _     => .invariantChapmanTension
  | true,  true,  true,  true  => .invariantUnconstrained
  | _,     _,     _,     _     => .readingSensitive

/-- Fold step accumulating must/may/sensitive/excluded lists across `rs.entries`. -/
def evalReadingStep (specs : List DimensionSpec) (activeCases : List PrecedentCase)
    (activeDeps : List DepartureRecord) (queryDate : SimpleDate) (q : TargetCase)
    (acc : List String × List String × List String × List String × List String × List ExcludedPrecedent)
    (e : ReadingEntry) :
    List String × List String × List String × List String × List String × List ExcludedPrecedent :=
  let (muA, maA, muS, maS, sens, excl) := acc
  let (isMuA, isMaA, isMuS, isMaS, isSens, exOpt) :=
    classifyEntry specs activeCases activeDeps queryDate q e
  let id := e.baseCase.caseId
  ( if isMuA then muA ++ [id] else muA,
    if isMaA then maA ++ [id] else maA,
    if isMuS then muS ++ [id] else muS,
    if isMaS then maS ++ [id] else maS,
    if isSens then sens ++ [id] else sens,
    match exOpt with | some ex => excl ++ [ex] | none => excl )

/-- Polynomial-time reading-invariant precedent evaluator. -/
def evalReadingInvariantAt (rs : CaseReadingSpace) (queryDate : SimpleDate) (q : TargetCase)
    (baseVerdict : Verdict) : ReadingInvariantResult :=
  if !queryDate.isValid then
    {
      queryDate            := queryDate
      article              := q.article
      baseVerdict          := baseVerdict
      combinedVerdict      := Verdict.and baseVerdict (Verdict.mkMissing "ReadingInvariance:invalid_query_date")
      invariantStatus      := .invariantUnconstrained
      mustSupportApplicant := []
      maySupportApplicant  := []
      mustSupportState     := []
      maySupportState      := []
      readingSensitiveIds  := []
      excluded             := rs.entries.map (fun e => { caseId := e.baseCase.caseId, reason := "invalid_query_date" })
    }
  else
    let past := rs.baseCaseBase.before queryDate
    let (muA, maA, muS, maS, sens, excl) :=
      rs.entries.foldl (evalReadingStep rs.specs past.cases past.departures queryDate q)
        ([], [], [], [], [], [])
    let invSt := resolveInvariantStatus muA maA muS maS
    let precVerdict : Verdict :=
      match invSt with
      | .invariantChapmanTension =>
        Verdict.mkOpenTexture (.custom "ReadingInvariance:invariant_chapman_s70_tension")
      | .readingSensitive =>
        Verdict.mkOpenTexture (.custom "ReadingInvariance:outcome_depends_on_ratio_reading")
      | _ => Verdict.mkSat
    {
      queryDate            := queryDate
      article              := q.article
      baseVerdict          := baseVerdict
      combinedVerdict      := Verdict.and baseVerdict precVerdict
      invariantStatus      := invSt
      mustSupportApplicant := muA
      maySupportApplicant  := maA
      mustSupportState     := muS
      maySupportState      := maS
      readingSensitiveIds  := sens
      excluded             := excl
    }

/-! ### 3. Metadata & Departure Invariance Under Reading Choice -/

theorem applyReading_preserves_metadata (p : PrecedentCase) (r : AdmissibleReading) :
    (applyReading p r).caseId = p.caseId ∧
    (applyReading p r).article = p.article ∧
    (applyReading p r).decisionDate = p.decisionDate ∧
    (applyReading p r).formation = p.formation ∧
    (applyReading p r).docKind = p.docKind ∧
    (applyReading p r).holding = p.holding ∧
    (applyReading p r).margin = p.margin ∧
    (applyReading p r).allCaseFacts = p.allCaseFacts ∧
    isBindingPrimaryPrecedent (applyReading p r) = isBindingPrimaryPrecedent p := by
  simp [applyReading, isBindingPrimaryPrecedent]

private def sameCaseMeta (c1 c2 : PrecedentCase) : Prop :=
  c1.caseId = c2.caseId ∧
  c1.article = c2.article ∧
  c1.decisionDate = c2.decisionDate ∧
  c1.formation = c2.formation ∧
  c1.docKind = c2.docKind ∧
  c1.holding = c2.holding

private theorem sameCaseMeta_applyReading (p : PrecedentCase) (r : AdmissibleReading) :
    sameCaseMeta (applyReading p r) p := by
  simp [sameCaseMeta, applyReading]

private theorem sameCaseMeta_isBinding {c1 c2 : PrecedentCase} (h : sameCaseMeta c1 c2) :
    isBindingPrimaryPrecedent c1 = isBindingPrimaryPrecedent c2 := by
  rcases h with ⟨_, _, hDate, hForm, hKind, _⟩
  simp [isBindingPrimaryPrecedent, hDate, hForm, hKind]

private theorem hasMatchingDepartingCase_eq_of_global {es : List ReadingEntry}
    {cs : List PrecedentCase} (hG : IsGlobalReading es cs)
    (t : SimpleDate) (d : DepartureRecord) (p : PrecedentCase) :
    hasMatchingDepartingCase
      (cs.filter (fun c => c.decisionDate.isValid && c.decisionDate.lt t)) d p =
    hasMatchingDepartingCase
      ((es.map (·.baseCase)).filter (fun c => c.decisionDate.isValid && c.decisionDate.lt t)) d p := by
  unfold hasMatchingDepartingCase
  induction hG with
  | nil => rfl
  | @cons e r es' cs' _ _ ih =>
    have hm := applyReading_preserves_metadata e.baseCase r
    simp only [List.map_cons, List.filter_cons, hm.2.2.1]
    cases hFilt : (e.baseCase.decisionDate.isValid && e.baseCase.decisionDate.lt t) with
    | false => exact ih
    | true =>
      simp only [↓reduceIte, List.any_cons, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.2.2.2, ih]

theorem globalReading_preserves_findActiveDeparture
    (rs : CaseReadingSpace) {cs : List PrecedentCase}
    (hG : IsGlobalReading rs.entries cs) (t : SimpleDate) (p : PrecedentCase) :
    findActiveDeparture ((rs.toCaseBaseWith cs).before t).cases ((rs.toCaseBaseWith cs).before t).departures p =
    findActiveDeparture (rs.baseCaseBase.before t).cases (rs.baseCaseBase.before t).departures p := by
  unfold findActiveDeparture
  simp only [CaseReadingSpace.toCaseBaseWith, CaseReadingSpace.baseCaseBase, CaseBase.before]
  congr 1
  funext d
  unfold isAuthorizedDepartureIn
  rw [hasMatchingDepartingCase_eq_of_global hG t d p]

private theorem findActiveDeparture_applyReading
    (activeCases : List PrecedentCase) (activeDeps : List DepartureRecord)
    (p : PrecedentCase) (r : AdmissibleReading) :
    findActiveDeparture activeCases activeDeps (applyReading p r) =
    findActiveDeparture activeCases activeDeps p := by
  unfold findActiveDeparture isAuthorizedDepartureIn hasMatchingDepartingCase departureConflictInput applyReading
  rfl

/-! ### 4. Core Fold Invariants Linking Polynomial Evaluator & Global Product Space -/

private theorem evalAtStep_append_nonempty
    (specs : List DimensionSpec) (activeCases : List PrecedentCase)
    (activeDeps : List DepartureRecord) (queryDate : SimpleDate) (q : TargetCase)
    (cs : List PrecedentCase)
    (a0 s0 : List String) (ex0 : List ExcludedPrecedent) (m0 : List PrecedentCase) :
    let (a, s, _, _) := cs.foldl (evalAtStep specs activeCases activeDeps queryDate q) (a0, s0, ex0, m0)
    (a.isEmpty = false ↔ a0.isEmpty = false ∨ ∃ c ∈ cs, classifyPrecedent specs activeCases activeDeps queryDate q c = .inl .applicant) ∧
    (s.isEmpty = false ↔ s0.isEmpty = false ∨ ∃ c ∈ cs, classifyPrecedent specs activeCases activeDeps queryDate q c = .inl .state) := by
  induction cs generalizing a0 s0 ex0 m0 with
  | nil =>
    simp
  | cons c rest ih =>
    dsimp only [List.foldl_cons, evalAtStep]
    cases hCl : classifyPrecedent specs activeCases activeDeps queryDate q c with
    | inl side =>
      cases side with
      | applicant =>
        have h := ih (a0 ++ [c.caseId]) s0 ex0 (m0 ++ [c])
        constructor
        · constructor
          · intro _
            exact Or.inr ⟨c, List.mem_cons_self, hCl⟩
          · intro _
            apply h.1.mpr
            left
            cases a0 <;> simp
        · constructor
          · intro hs
            rcases h.2.mp hs with hs0 | ⟨c', hc', hCl'⟩
            · exact Or.inl hs0
            · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hCl'⟩
          · intro rhs
            apply h.2.mpr
            rcases rhs with hs0 | ⟨c', hc', hCl'⟩
            · exact Or.inl hs0
            · rcases List.mem_cons.mp hc' with rfl | hmem
              · rw [hCl] at hCl'; cases hCl'
              · exact Or.inr ⟨c', hmem, hCl'⟩
      | state =>
        have h := ih a0 (s0 ++ [c.caseId]) ex0 (m0 ++ [c])
        constructor
        · constructor
          · intro ha
            rcases h.1.mp ha with ha0 | ⟨c', hc', hCl'⟩
            · exact Or.inl ha0
            · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hCl'⟩
          · intro rhs
            apply h.1.mpr
            rcases rhs with ha0 | ⟨c', hc', hCl'⟩
            · exact Or.inl ha0
            · rcases List.mem_cons.mp hc' with rfl | hmem
              · rw [hCl] at hCl'; cases hCl'
              · exact Or.inr ⟨c', hmem, hCl'⟩
        · constructor
          · intro _
            exact Or.inr ⟨c, List.mem_cons_self, hCl⟩
          · intro _
            apply h.2.mpr
            left
            cases s0 <;> simp
    | inr reason =>
      have h := ih a0 s0 (ex0 ++ [{ caseId := c.caseId, reason := reason }]) m0
      constructor
      · constructor
        · intro ha
          rcases h.1.mp ha with ha0 | ⟨c', hc', hCl'⟩
          · exact Or.inl ha0
          · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hCl'⟩
        · intro rhs
          apply h.1.mpr
          rcases rhs with ha0 | ⟨c', hc', hCl'⟩
          · exact Or.inl ha0
          · rcases List.mem_cons.mp hc' with rfl | hmem
            · rw [hCl] at hCl'; cases hCl'
            · exact Or.inr ⟨c', hmem, hCl'⟩
      · constructor
        · intro hs
          rcases h.2.mp hs with hs0 | ⟨c', hc', hCl'⟩
          · exact Or.inl hs0
          · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hCl'⟩
        · intro rhs
          apply h.2.mpr
          rcases rhs with hs0 | ⟨c', hc', hCl'⟩
          · exact Or.inl hs0
          · rcases List.mem_cons.mp hc' with rfl | hmem
            · rw [hCl] at hCl'; cases hCl'
            · exact Or.inr ⟨c', hmem, hCl'⟩

private theorem evalReadingStep_nonempty
    (specs : List DimensionSpec) (activeCases : List PrecedentCase)
    (activeDeps : List DepartureRecord) (queryDate : SimpleDate) (q : TargetCase)
    (es : List ReadingEntry)
    (muA0 maA0 muS0 maS0 se0 : List String) (ex0 : List ExcludedPrecedent) :
    let (muA, maA, muS, maS, _, _) :=
      es.foldl (evalReadingStep specs activeCases activeDeps queryDate q)
        (muA0, maA0, muS0, maS0, se0, ex0)
    (muA.isEmpty = false ↔ muA0.isEmpty = false ∨ ∃ e ∈ es, (classifyEntry specs activeCases activeDeps queryDate q e).1 = true) ∧
    (maA.isEmpty = false ↔ maA0.isEmpty = false ∨ ∃ e ∈ es, (classifyEntry specs activeCases activeDeps queryDate q e).2.1 = true) ∧
    (muS.isEmpty = false ↔ muS0.isEmpty = false ∨ ∃ e ∈ es, (classifyEntry specs activeCases activeDeps queryDate q e).2.2.1 = true) ∧
    (maS.isEmpty = false ↔ maS0.isEmpty = false ∨ ∃ e ∈ es, (classifyEntry specs activeCases activeDeps queryDate q e).2.2.2.1 = true) := by
  induction es generalizing muA0 maA0 muS0 maS0 se0 ex0 with
  | nil => simp
  | cons e rest ih =>
    dsimp only [List.foldl_cons, evalReadingStep]
    have h := ih
      (if (classifyEntry specs activeCases activeDeps queryDate q e).1 then muA0 ++ [e.baseCase.caseId] else muA0)
      (if (classifyEntry specs activeCases activeDeps queryDate q e).2.1 then maA0 ++ [e.baseCase.caseId] else maA0)
      (if (classifyEntry specs activeCases activeDeps queryDate q e).2.2.1 then muS0 ++ [e.baseCase.caseId] else muS0)
      (if (classifyEntry specs activeCases activeDeps queryDate q e).2.2.2.1 then maS0 ++ [e.baseCase.caseId] else maS0)
      (if (classifyEntry specs activeCases activeDeps queryDate q e).2.2.2.2.1 then se0 ++ [e.baseCase.caseId] else se0)
      (match (classifyEntry specs activeCases activeDeps queryDate q e).2.2.2.2.2 with | some ex => ex0 ++ [ex] | none => ex0)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h.1]
      cases hc : (classifyEntry specs activeCases activeDeps queryDate q e).1 <;> simp [hc]
    · rw [h.2.1]
      cases hc : (classifyEntry specs activeCases activeDeps queryDate q e).2.1 <;> simp [hc]
    · rw [h.2.2.1]
      cases hc : (classifyEntry specs activeCases activeDeps queryDate q e).2.2.1 <;> simp [hc]
    · rw [h.2.2.2]
      cases hc : (classifyEntry specs activeCases activeDeps queryDate q e).2.2.2.1 <;> simp [hc]

private theorem classifyEntry_must_implies_all_readings
    (specs : List DimensionSpec) (activeCases : List PrecedentCase)
    (activeDeps : List DepartureRecord) (queryDate : SimpleDate) (q : TargetCase)
    (e : ReadingEntry) {r : AdmissibleReading} (hr : r ∈ e.readings) :
    ((classifyEntry specs activeCases activeDeps queryDate q e).1 = true →
      classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r) = .inl .applicant) ∧
    ((classifyEntry specs activeCases activeDeps queryDate q e).2.2.1 = true →
      classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r) = .inl .state) ∧
    (classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r) = .inl .applicant →
      (classifyEntry specs activeCases activeDeps queryDate q e).2.1 = true) ∧
    (classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r) = .inl .state →
      (classifyEntry specs activeCases activeDeps queryDate q e).2.2.2.1 = true) := by
  have hNonEmpty : e.readings.isEmpty = false := by
    cases h : e.readings with
    | nil => simp [h] at hr
    | cons _ _ => rfl
  have hm := applyReading_preserves_metadata e.baseCase r
  have hDep := findActiveDeparture_applyReading activeCases activeDeps e.baseCase r
  unfold classifyEntry classifyPrecedent
  simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte,
    hm.2.1, hm.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2, hDep]
  by_cases h1 : (!e.baseCase.decisionDate.isValid) = true
  · simp [h1]
  · simp only [h1]
    by_cases h2 : (!e.baseCase.decisionDate.lt queryDate) = true
    · simp [h2]
    · simp only [h2]
      by_cases h3 : (!isBindingPrimaryPrecedent e.baseCase) = true
      · simp [h3]
      · simp only [h3]
        by_cases h4 : (e.baseCase.article != q.article) = true
        · simp [h4]
        · simp only [h4]
          cases hD : findActiveDeparture activeCases activeDeps e.baseCase with
          | some _ => simp
          | none =>
            simp only
            cases hHold : e.baseCase.holding with
            | applicant =>
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro hMu
                by_cases hAny : e.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true
                · simp only [hAny, ↓reduceIte] at hMu
                  have hApp : precedentAppliesAFortiori specs (applyReading e.baseCase r) q = true :=
                    List.all_eq_true.mp hMu r hr
                  simp [hApp]
                · simp [hAny] at hMu
              · intro hMuS
                by_cases hAny : e.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true <;>
                  simp [hAny] at hMuS
              · intro hCl
                have hApp : precedentAppliesAFortiori specs (applyReading e.baseCase r) q = true := by
                  cases hf : precedentAppliesAFortiori specs (applyReading e.baseCase r) q with
                  | true => rfl
                  | false =>
                    simp [hf] at hCl
                    split at hCl <;> cases hCl
                have hAny : e.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true :=
                  List.any_eq_true.mpr ⟨r, hr, hApp⟩
                simp [hAny]
              · intro hCl
                cases hApp : precedentAppliesAFortiori specs (applyReading e.baseCase r) q with
                | true => simp [hApp] at hCl
                | false =>
                  simp [hApp] at hCl
                  split at hCl <;> cases hCl
            | state =>
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro hMuA
                by_cases hAny : e.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true <;>
                  simp [hAny] at hMuA
              · intro hMuS
                by_cases hAny : e.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true
                · simp only [hAny, ↓reduceIte] at hMuS
                  have hApp : precedentAppliesAFortiori specs (applyReading e.baseCase r) q = true :=
                    List.all_eq_true.mp hMuS r hr
                  simp [hApp]
                · simp [hAny] at hMuS
              · intro hCl
                cases hApp : precedentAppliesAFortiori specs (applyReading e.baseCase r) q with
                | true => simp [hApp] at hCl
                | false =>
                  simp [hApp] at hCl
                  split at hCl <;> cases hCl
              · intro hCl
                have hApp : precedentAppliesAFortiori specs (applyReading e.baseCase r) q = true := by
                  cases hf : precedentAppliesAFortiori specs (applyReading e.baseCase r) q with
                  | true => rfl
                  | false =>
                    simp [hf] at hCl
                    split at hCl <;> cases hCl
                have hAny : e.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true :=
                  List.any_eq_true.mpr ⟨r, hr, hApp⟩
                simp [hAny]

private theorem globalReading_mem_pair {es : List ReadingEntry} {cs : List PrecedentCase}
    (hG : IsGlobalReading es cs) :
    (∀ e ∈ es, ∃ r ∈ e.readings, applyReading e.baseCase r ∈ cs) ∧
    (∀ c ∈ cs, ∃ e ∈ es, ∃ r ∈ e.readings, c = applyReading e.baseCase r) := by
  induction hG with
  | nil => simp
  | @cons e r es' cs' hr _ ih =>
    constructor
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | hmem
      · exact ⟨r, hr, List.mem_cons_self⟩
      · rcases ih.1 e' hmem with ⟨r', hr', hc'⟩
        exact ⟨r', hr', List.mem_cons_of_mem _ hc'⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact ⟨e, List.mem_cons_self, r, hr, rfl⟩
      · rcases ih.2 c hmem with ⟨e', he', r', hr', rfl⟩
        exact ⟨e', List.mem_cons_of_mem _ he', r', hr', rfl⟩

private theorem classifyPrecedent_eq_of_global_past
    (rs : CaseReadingSpace) {cs : List PrecedentCase}
    (hG : IsGlobalReading rs.entries cs) (t : SimpleDate) (q : TargetCase)
    (c : PrecedentCase) :
    classifyPrecedent rs.specs ((rs.toCaseBaseWith cs).before t).cases
      ((rs.toCaseBaseWith cs).before t).departures t q c =
    classifyPrecedent rs.specs (rs.baseCaseBase.before t).cases
      (rs.baseCaseBase.before t).departures t q c := by
  unfold classifyPrecedent
  rw [globalReading_preserves_findActiveDeparture rs hG t c]

/-! ### 5. Universal Soundness Theorem Over the Exponential Product Reading Space -/

/-- **Theorem 1 (Universal Soundness over `∏ R(p)`):**
    Whenever the polynomial-time evaluator `evalReadingInvariantAt` returns an invariant
    outcome (`.invariantApplicant`, `.invariantState`, `.invariantChapmanTension`, or
    `.invariantUnconstrained`), EVERY valid global reading assignment `cs ∈ ∏_{e} e.readings`
    produces that exact `PrecedentStatus` under `Echr.Core.Precedent.evalAt`! -/
theorem readingInvariant_soundness
    (rs : CaseReadingSpace) (t : SimpleDate) (q : TargetCase) (baseVerdict : Verdict)
    {cs : List PrecedentCase} (hG : IsGlobalReading rs.entries cs) :
    let inv := (evalReadingInvariantAt rs t q baseVerdict).invariantStatus
    let st  := (evalAt (rs.toCaseBaseWith cs) t q baseVerdict).precedentStatus
    (inv = .invariantApplicant      → st = .constrainedApplicant) ∧
    (inv = .invariantState          → st = .constrainedState) ∧
    (inv = .invariantChapmanTension → st = .chapmanTension) ∧
    (inv = .invariantUnconstrained  → st = .unconstrained) := by
  dsimp only
  cases hVal : t.isValid with
  | false =>
    unfold evalReadingInvariantAt evalAt
    simp [hVal]
  | true =>
    unfold evalReadingInvariantAt evalAt
    simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hR := evalReadingStep_nonempty rs.specs (rs.baseCaseBase.before t).cases
      (rs.baseCaseBase.before t).departures t q rs.entries [] [] [] [] [] []
    have hE := evalAtStep_append_nonempty rs.specs ((rs.toCaseBaseWith cs).before t).cases
      ((rs.toCaseBaseWith cs).before t).departures t q cs [] [] [] []
    let resR := rs.entries.foldl
      (evalReadingStep rs.specs (rs.baseCaseBase.before t).cases (rs.baseCaseBase.before t).departures t q)
      ([], [], [], [], [], [])
    let resE := cs.foldl
      (evalAtStep rs.specs ((rs.toCaseBaseWith cs).before t).cases ((rs.toCaseBaseWith cs).before t).departures t q)
      ([], [], [], [])
    have hMuA_imp_app : resR.1.isEmpty = false → resE.1.isEmpty = false := by
      intro hMu
      rcases (hR.1.mp hMu) with hNil | ⟨e, he, hCe⟩
      · simp at hNil
      · rcases (globalReading_mem_pair hG).1 e he with ⟨r, hr, hc⟩
        apply hE.1.mpr
        right
        refine ⟨applyReading e.baseCase r, hc, ?_⟩
        rw [classifyPrecedent_eq_of_global_past rs hG t q]
        exact (classifyEntry_must_implies_all_readings _ _ _ _ _ e hr).1 hCe
    have hMuS_imp_st : resR.2.2.1.isEmpty = false → resE.2.1.isEmpty = false := by
      intro hMu
      rcases (hR.2.2.1.mp hMu) with hNil | ⟨e, he, hCe⟩
      · simp at hNil
      · rcases (globalReading_mem_pair hG).1 e he with ⟨r, hr, hc⟩
        apply hE.2.mpr
        right
        refine ⟨applyReading e.baseCase r, hc, ?_⟩
        rw [classifyPrecedent_eq_of_global_past rs hG t q]
        exact (classifyEntry_must_implies_all_readings _ _ _ _ _ e hr).2.1 hCe
    have hApp_imp_maA : resE.1.isEmpty = false → resR.2.1.isEmpty = false := by
      intro hA
      rcases (hE.1.mp hA) with hNil | ⟨c, hc, hCl⟩
      · simp at hNil
      · rcases (globalReading_mem_pair hG).2 c hc with ⟨e, he, r, hr, rfl⟩
        rw [classifyPrecedent_eq_of_global_past rs hG t q] at hCl
        apply hR.2.1.mpr
        right
        exact ⟨e, he, (classifyEntry_must_implies_all_readings _ _ _ _ _ e hr).2.2.1 hCl⟩
    have hSt_imp_maS : resE.2.1.isEmpty = false → resR.2.2.2.1.isEmpty = false := by
      intro hS
      rcases (hE.2.mp hS) with hNil | ⟨c, hc, hCl⟩
      · simp at hNil
      · rcases (globalReading_mem_pair hG).2 c hc with ⟨e, he, r, hr, rfl⟩
        rw [classifyPrecedent_eq_of_global_past rs hG t q] at hCl
        apply hR.2.2.2.mpr
        right
        exact ⟨e, he, (classifyEntry_must_implies_all_readings _ _ _ _ _ e hr).2.2.2 hCl⟩
    dsimp only [CaseReadingSpace.toCaseBaseWith, resolveInvariantStatus]
    change
      (resolveInvariantStatus resR.1 resR.2.1 resR.2.2.1 resR.2.2.2.1 = .invariantApplicant →
        (match resE.1.isEmpty, resE.2.1.isEmpty with
         | false, true => PrecedentStatus.constrainedApplicant | true, false => .constrainedState
         | false, false => .chapmanTension | true, true => .unconstrained) = .constrainedApplicant) ∧
      (resolveInvariantStatus resR.1 resR.2.1 resR.2.2.1 resR.2.2.2.1 = .invariantState →
        (match resE.1.isEmpty, resE.2.1.isEmpty with
         | false, true => PrecedentStatus.constrainedApplicant | true, false => .constrainedState
         | false, false => .chapmanTension | true, true => .unconstrained) = .constrainedState) ∧
      (resolveInvariantStatus resR.1 resR.2.1 resR.2.2.1 resR.2.2.2.1 = .invariantChapmanTension →
        (match resE.1.isEmpty, resE.2.1.isEmpty with
         | false, true => PrecedentStatus.constrainedApplicant | true, false => .constrainedState
         | false, false => .chapmanTension | true, true => .unconstrained) = .chapmanTension) ∧
      (resolveInvariantStatus resR.1 resR.2.1 resR.2.2.1 resR.2.2.2.1 = .invariantUnconstrained →
        (match resE.1.isEmpty, resE.2.1.isEmpty with
         | false, true => PrecedentStatus.constrainedApplicant | true, false => .constrainedState
         | false, false => .chapmanTension | true, true => .unconstrained) = .unconstrained)
    unfold resolveInvariantStatus
    cases h1 : resR.1.isEmpty <;> cases h2 : resR.2.1.isEmpty <;>
    cases h3 : resR.2.2.1.isEmpty <;> cases h4 : resR.2.2.2.1.isEmpty <;>
    cases hA : resE.1.isEmpty <;> cases hS : resE.2.1.isEmpty <;> simp_all

/-! ### 6. Constructive Completeness & Witness Separation on `.readingSensitive` -/

/-- Pick a reading for `e` maximizing (`wantMatch = true`) or minimizing (`wantMatch = false`)
    applicability to `q`. Always picks an element of `e.readings` when non-empty. -/
private def pickReadingFor (specs : List DimensionSpec) (q : TargetCase)
    (wantMatch : Bool) (e : ReadingEntry) : Option AdmissibleReading :=
  match e.readings.find? (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q == wantMatch) with
  | some r => some r
  | none   => e.readings.head?

private theorem pickReadingFor_mem (specs : List DimensionSpec) (q : TargetCase)
    (wantMatch : Bool) (e : ReadingEntry) (hNe : e.readings ≠ []) :
    ∃ r, pickReadingFor specs q wantMatch e = some r ∧ r ∈ e.readings := by
  unfold pickReadingFor
  cases hF : e.readings.find? (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q == wantMatch) with
  | some r => exact ⟨r, rfl, List.mem_of_find?_eq_some hF⟩
  | none =>
    cases hR : e.readings with
    | nil => exact absurd hR hNe
    | cons r0 rs => exact ⟨r0, rfl, List.mem_cons_self⟩

private theorem pickReadingFor_match_witness (specs : List DimensionSpec) (q : TargetCase)
    (wantMatch : Bool) (e : ReadingEntry) {r0 r : AdmissibleReading}
    (hr0 : r0 ∈ e.readings)
    (hWant : precedentAppliesAFortiori specs (applyReading e.baseCase r0) q = wantMatch)
    (hPick : pickReadingFor specs q wantMatch e = some r) :
    precedentAppliesAFortiori specs (applyReading e.baseCase r) q = wantMatch := by
  unfold pickReadingFor at hPick
  cases hF : e.readings.find? (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q == wantMatch) with
  | some rf =>
    rw [hF] at hPick
    injection hPick with hEq
    subst hEq
    have hp := List.find?_some hF
    simpa using hp
  | none =>
    have hAll := List.find?_eq_none.mp hF r0 hr0
    simp [hWant] at hAll

private def buildGlobalSelection (specs : List DimensionSpec) (q : TargetCase)
    (wantApp wantState : Bool) (es : List ReadingEntry) : List PrecedentCase :=
  es.map fun e =>
    let want := match e.baseCase.holding with | .applicant => wantApp | .state => wantState
    let r := (pickReadingFor specs q want e).getD (originalReading e.baseCase)
    applyReading e.baseCase r

private theorem buildGlobalSelection_valid (specs : List DimensionSpec) (q : TargetCase)
    (wantApp wantState : Bool) (es : List ReadingEntry)
    (hNe : ∀ e ∈ es, e.readings ≠ []) :
    IsGlobalReading es (buildGlobalSelection specs q wantApp wantState es) := by
  induction es with
  | nil => exact IsGlobalReading.nil
  | cons e rest ih =>
    unfold buildGlobalSelection
    have hNeE : e.readings ≠ [] := hNe e List.mem_cons_self
    have hNeR : ∀ e' ∈ rest, e'.readings ≠ [] := fun e' h => hNe e' (List.mem_cons_of_mem _ h)
    cases hHold : e.baseCase.holding with
    | applicant =>
      rcases pickReadingFor_mem specs q wantApp e hNeE with ⟨r, hPick, hMem⟩
      simp only [List.map_cons, hHold, hPick, Option.getD_some]
      exact IsGlobalReading.cons hMem (ih hNeR)
    | state =>
      rcases pickReadingFor_mem specs q wantState e hNeE with ⟨r, hPick, hMem⟩
      simp only [List.map_cons, hHold, hPick, Option.getD_some]
      exact IsGlobalReading.cons hMem (ih hNeR)

private theorem classifyEntry_may_exists_reading
    (specs : List DimensionSpec) (activeCases : List PrecedentCase)
    (activeDeps : List DepartureRecord) (queryDate : SimpleDate) (q : TargetCase)
    (e : ReadingEntry) (hNe : e.readings ≠ []) :
    ((classifyEntry specs activeCases activeDeps queryDate q e).2.1 = true →
      e.baseCase.holding = .applicant ∧
      ∃ r ∈ e.readings,
        classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r) = .inl .applicant ∧
        precedentAppliesAFortiori specs (applyReading e.baseCase r) q = true) ∧
    ((classifyEntry specs activeCases activeDeps queryDate q e).2.2.2.1 = true →
      e.baseCase.holding = .state ∧
      ∃ r ∈ e.readings,
        classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r) = .inl .state ∧
        precedentAppliesAFortiori specs (applyReading e.baseCase r) q = true) := by
  have hNonEmpty : e.readings.isEmpty = false := by
    cases h : e.readings with
    | nil => exact absurd h hNe
    | cons _ _ => rfl
  unfold classifyEntry
  simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : (!e.baseCase.decisionDate.isValid) = true
  · simp [h1]
  · simp only [h1]
    by_cases h2 : (!e.baseCase.decisionDate.lt queryDate) = true
    · simp [h2]
    · simp only [h2]
      by_cases h3 : (!isBindingPrimaryPrecedent e.baseCase) = true
      · simp [h3]
      · simp only [h3]
        by_cases h4 : (e.baseCase.article != q.article) = true
        · simp [h4]
        · simp only [h4]
          cases hD : findActiveDeparture activeCases activeDeps e.baseCase with
          | some _ => simp
          | none =>
            simp only
            cases hHold : e.baseCase.holding with
            | applicant =>
              constructor
              · intro hMa
                by_cases hAny : e.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true
                · rcases List.any_eq_true.mp hAny with ⟨r, hr, hApp⟩
                  refine ⟨rfl, r, hr, ?_, hApp⟩
                  have hm := applyReading_preserves_metadata e.baseCase r
                  have hDep := findActiveDeparture_applyReading activeCases activeDeps e.baseCase r
                  unfold classifyPrecedent
                  simp [hm.2.1, hm.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2, hDep, h1, h2, h3, h4, hD, hHold, hApp]
                · simp [hAny] at hMa
              · intro hMaS
                by_cases hAny : e.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true <;>
                  simp [hAny] at hMaS
            | state =>
              constructor
              · intro hMaA
                by_cases hAny : e.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true <;>
                  simp [hAny] at hMaA
              · intro hMaS
                by_cases hAny : e.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true
                · rcases List.any_eq_true.mp hAny with ⟨r, hr, hApp⟩
                  refine ⟨rfl, r, hr, ?_, hApp⟩
                  have hm := applyReading_preserves_metadata e.baseCase r
                  have hDep := findActiveDeparture_applyReading activeCases activeDeps e.baseCase r
                  unfold classifyPrecedent
                  simp [hm.2.1, hm.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2, hDep, h1, h2, h3, h4, hD, hHold, hApp]
                · simp [hAny] at hMaS

private theorem classifyEntry_not_must_exists_nonmatch
    (specs : List DimensionSpec) (activeCases : List PrecedentCase)
    (activeDeps : List DepartureRecord) (queryDate : SimpleDate) (q : TargetCase)
    (e : ReadingEntry) (hNe : e.readings ≠ []) :
    ((classifyEntry specs activeCases activeDeps queryDate q e).1 = false →
      e.baseCase.holding = .applicant →
      ∃ r ∈ e.readings,
        classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r) ≠ .inl .applicant ∧
        (classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r) = .inl .applicant → False) ∧
        (precedentAppliesAFortiori specs (applyReading e.baseCase r) q = false ∨
         ∀ r' ∈ e.readings, classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r') ≠ .inl .applicant)) ∧
    ((classifyEntry specs activeCases activeDeps queryDate q e).2.2.1 = false →
      e.baseCase.holding = .state →
      ∃ r ∈ e.readings,
        classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r) ≠ .inl .state ∧
        (precedentAppliesAFortiori specs (applyReading e.baseCase r) q = false ∨
         ∀ r' ∈ e.readings, classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r') ≠ .inl .state)) := by
  have hNonEmpty : e.readings.isEmpty = false := by
    cases h : e.readings with
    | nil => exact absurd h hNe
    | cons _ _ => rfl
  rcases (show ∃ r0, r0 ∈ e.readings from by cases h : e.readings with | nil => exact absurd h hNe | cons x _ => exact ⟨x, List.mem_cons_self⟩) with ⟨r0, hr0⟩
  constructor
  · intro hNotMu hHold
    unfold classifyEntry at hNotMu
    simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte] at hNotMu
    by_cases h1 : (!e.baseCase.decisionDate.isValid) = true
    · have hAll : ∀ r', classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r') ≠ .inl .applicant := by
        intro r'; unfold classifyPrecedent; have hm := applyReading_preserves_metadata e.baseCase r'; simp [hm.2.2.1, h1]
      exact ⟨r0, hr0, hAll r0, hAll r0, Or.inr (fun r' _ => hAll r')⟩
    · by_cases h2 : (!e.baseCase.decisionDate.lt queryDate) = true
      · have hAll : ∀ r', classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r') ≠ .inl .applicant := by
          intro r'; unfold classifyPrecedent; have hm := applyReading_preserves_metadata e.baseCase r'; simp [hm.2.2.1, h1, h2]
        exact ⟨r0, hr0, hAll r0, hAll r0, Or.inr (fun r' _ => hAll r')⟩
      · by_cases h3 : (!isBindingPrimaryPrecedent e.baseCase) = true
        · have hAll : ∀ r', classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r') ≠ .inl .applicant := by
            intro r'; unfold classifyPrecedent; have hm := applyReading_preserves_metadata e.baseCase r'; simp [hm.2.2.1, hm.2.2.2.2.2.2.2.2, h1, h2, h3]
          exact ⟨r0, hr0, hAll r0, hAll r0, Or.inr (fun r' _ => hAll r')⟩
        · by_cases h4 : (e.baseCase.article != q.article) = true
          · have hAll : ∀ r', classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r') ≠ .inl .applicant := by
              intro r'; unfold classifyPrecedent; have hm := applyReading_preserves_metadata e.baseCase r'; simp [hm.2.1, hm.2.2.1, hm.2.2.2.2.2.2.2.2, h1, h2, h3, h4]
            exact ⟨r0, hr0, hAll r0, hAll r0, Or.inr (fun r' _ => hAll r')⟩
          · cases hD : findActiveDeparture activeCases activeDeps e.baseCase with
            | some d =>
              have hAll : ∀ r', classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r') ≠ .inl .applicant := by
                intro r'; unfold classifyPrecedent; have hm := applyReading_preserves_metadata e.baseCase r'; have hd := findActiveDeparture_applyReading activeCases activeDeps e.baseCase r'; simp [hm.2.1, hm.2.2.1, hm.2.2.2.2.2.2.2.2, hd, h1, h2, h3, h4, hD]
              exact ⟨r0, hr0, hAll r0, hAll r0, Or.inr (fun r' _ => hAll r')⟩
            | none =>
              simp only [h1, h2, h3, h4, hD, hHold] at hNotMu
              by_cases hAny : e.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true
              · simp only [hAny, ↓reduceIte] at hNotMu
                have hEx : ∃ r ∈ e.readings, precedentAppliesAFortiori specs (applyReading e.baseCase r) q = false := by
                  have hF : e.readings.all (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = false := hNotMu
                  have hExists := List.all_eq_false.mp hF
                  rcases hExists with ⟨r, hr, hNeT⟩
                  exact ⟨r, hr, Bool.eq_false_iff.mpr hNeT⟩
                rcases hEx with ⟨r, hr, hF⟩
                have hNeq : classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r) ≠ .inl .applicant := by
                  unfold classifyPrecedent
                  have hm := applyReading_preserves_metadata e.baseCase r
                  have hd := findActiveDeparture_applyReading activeCases activeDeps e.baseCase r
                  simp [hm.2.1, hm.2.2.1, hm.2.2.2.2.2.2.2.2, hd, h1, h2, h3, h4, hD, hF]
                  split <;> simp
                exact ⟨r, hr, hNeq, hNeq, Or.inl hF⟩
              · have hNone : ∀ r' ∈ e.readings, precedentAppliesAFortiori specs (applyReading e.baseCase r') q = false := by
                  intro r' hr'
                  cases hv : precedentAppliesAFortiori specs (applyReading e.baseCase r') q with
                  | false => rfl
                  | true => exact absurd (List.any_eq_true.mpr ⟨r', hr', hv⟩) hAny
                have hNeq : ∀ r' ∈ e.readings, classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r') ≠ .inl .applicant := by
                  intro r' hr'
                  unfold classifyPrecedent
                  have hm := applyReading_preserves_metadata e.baseCase r'
                  have hd := findActiveDeparture_applyReading activeCases activeDeps e.baseCase r'
                  simp [hm.2.1, hm.2.2.1, hm.2.2.2.2.2.2.2.2, hd, h1, h2, h3, h4, hD, hNone r' hr']
                  split <;> simp
                exact ⟨r0, hr0, hNeq r0 hr0, hNeq r0 hr0, Or.inl (hNone r0 hr0)⟩
  · intro hNotMu hHold
    unfold classifyEntry at hNotMu
    simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte] at hNotMu
    by_cases h1 : (!e.baseCase.decisionDate.isValid) = true
    · have hAll : ∀ r', classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r') ≠ .inl .state := by
        intro r'; unfold classifyPrecedent; have hm := applyReading_preserves_metadata e.baseCase r'; simp [hm.2.2.1, h1]
      exact ⟨r0, hr0, hAll r0, Or.inr (fun r' _ => hAll r')⟩
    · by_cases h2 : (!e.baseCase.decisionDate.lt queryDate) = true
      · have hAll : ∀ r', classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r') ≠ .inl .state := by
          intro r'; unfold classifyPrecedent; have hm := applyReading_preserves_metadata e.baseCase r'; simp [hm.2.2.1, h1, h2]
        exact ⟨r0, hr0, hAll r0, Or.inr (fun r' _ => hAll r')⟩
      · by_cases h3 : (!isBindingPrimaryPrecedent e.baseCase) = true
        · have hAll : ∀ r', classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r') ≠ .inl .state := by
            intro r'; unfold classifyPrecedent; have hm := applyReading_preserves_metadata e.baseCase r'; simp [hm.2.2.1, hm.2.2.2.2.2.2.2.2, h1, h2, h3]
          exact ⟨r0, hr0, hAll r0, Or.inr (fun r' _ => hAll r')⟩
        · by_cases h4 : (e.baseCase.article != q.article) = true
          · have hAll : ∀ r', classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r') ≠ .inl .state := by
              intro r'; unfold classifyPrecedent; have hm := applyReading_preserves_metadata e.baseCase r'; simp [hm.2.1, hm.2.2.1, hm.2.2.2.2.2.2.2.2, h1, h2, h3, h4]
            exact ⟨r0, hr0, hAll r0, Or.inr (fun r' _ => hAll r')⟩
          · cases hD : findActiveDeparture activeCases activeDeps e.baseCase with
            | some d =>
              have hAll : ∀ r', classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r') ≠ .inl .state := by
                intro r'; unfold classifyPrecedent; have hm := applyReading_preserves_metadata e.baseCase r'; have hd := findActiveDeparture_applyReading activeCases activeDeps e.baseCase r'; simp [hm.2.1, hm.2.2.1, hm.2.2.2.2.2.2.2.2, hd, h1, h2, h3, h4, hD]
              exact ⟨r0, hr0, hAll r0, Or.inr (fun r' _ => hAll r')⟩
            | none =>
              simp only [h1, h2, h3, h4, hD, hHold] at hNotMu
              by_cases hAny : e.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true
              · simp only [hAny, ↓reduceIte] at hNotMu
                have hEx : ∃ r ∈ e.readings, precedentAppliesAFortiori specs (applyReading e.baseCase r) q = false := by
                  have hF : e.readings.all (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = false := hNotMu
                  have hExists := List.all_eq_false.mp hF
                  rcases hExists with ⟨r, hr, hNeT⟩
                  exact ⟨r, hr, Bool.eq_false_iff.mpr hNeT⟩
                rcases hEx with ⟨r, hr, hF⟩
                have hNeq : classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r) ≠ .inl .state := by
                  unfold classifyPrecedent
                  have hm := applyReading_preserves_metadata e.baseCase r
                  have hd := findActiveDeparture_applyReading activeCases activeDeps e.baseCase r
                  simp [hm.2.1, hm.2.2.1, hm.2.2.2.2.2.2.2.2, hd, h1, h2, h3, h4, hD, hF]
                  split <;> simp
                exact ⟨r, hr, hNeq, Or.inl hF⟩
              · have hNone : ∀ r' ∈ e.readings, precedentAppliesAFortiori specs (applyReading e.baseCase r') q = false := by
                  intro r' hr'
                  cases hv : precedentAppliesAFortiori specs (applyReading e.baseCase r') q with
                  | false => rfl
                  | true => exact absurd (List.any_eq_true.mpr ⟨r', hr', hv⟩) hAny
                have hNeq : ∀ r' ∈ e.readings, classifyPrecedent specs activeCases activeDeps queryDate q (applyReading e.baseCase r') ≠ .inl .state := by
                  intro r' hr'
                  unfold classifyPrecedent
                  have hm := applyReading_preserves_metadata e.baseCase r'
                  have hd := findActiveDeparture_applyReading activeCases activeDeps e.baseCase r'
                  simp [hm.2.1, hm.2.2.1, hm.2.2.2.2.2.2.2.2, hd, h1, h2, h3, h4, hD, hNone r' hr']
                  split <;> simp
                exact ⟨r0, hr0, hNeq r0 hr0, Or.inl (hNone r0 hr0)⟩

private theorem classifyPrecedent_inl_holding
    (specs : List DimensionSpec) (activeCases : List PrecedentCase)
    (activeDeps : List DepartureRecord) (queryDate : SimpleDate) (q : TargetCase)
    (c : PrecedentCase) (s : Side)
    (h : classifyPrecedent specs activeCases activeDeps queryDate q c = .inl s) :
    c.holding = s := by
  unfold classifyPrecedent at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · injection h with hs
            · split at h <;> cases h

/-- **Theorem 2 (Constructive Completeness / Separation):**
    Whenever `t.isValid = true`, every entry has a non-empty reading set, and
    `evalReadingInvariantAt` returns `.readingSensitive`, there EXIST two concrete valid
    global reading assignments `cs₁, cs₂ ∈ ∏ R(p)` whose `evalAt` results disagree (`≠`)! -/
theorem readingInvariant_sensitive_separates
    (rs : CaseReadingSpace) (t : SimpleDate) (q : TargetCase) (baseVerdict : Verdict)
    (hVal : t.isValid = true)
    (hNe : ∀ e ∈ rs.entries, e.readings ≠ [])
    (hSens : (evalReadingInvariantAt rs t q baseVerdict).invariantStatus = .readingSensitive) :
    ∃ cs₁ cs₂,
      IsGlobalReading rs.entries cs₁ ∧
      IsGlobalReading rs.entries cs₂ ∧
      (evalAt (rs.toCaseBaseWith cs₁) t q baseVerdict).precedentStatus ≠
      (evalAt (rs.toCaseBaseWith cs₂) t q baseVerdict).precedentStatus := by
  unfold evalReadingInvariantAt at hSens
  simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hSens
  have hR := evalReadingStep_nonempty rs.specs (rs.baseCaseBase.before t).cases
    (rs.baseCaseBase.before t).departures t q rs.entries [] [] [] [] [] []
  let resR := rs.entries.foldl
    (evalReadingStep rs.specs (rs.baseCaseBase.before t).cases (rs.baseCaseBase.before t).departures t q)
    ([], [], [], [], [], [])
  -- Extract which side has `must = []` AND `may ≠ []`
  have hSplit :
      (resR.1.isEmpty = true ∧ resR.2.1.isEmpty = false) ∨
      (resR.2.2.1.isEmpty = true ∧ resR.2.2.2.1.isEmpty = false) := by
    change resolveInvariantStatus resR.1 resR.2.1 resR.2.2.1 resR.2.2.2.1 = .readingSensitive at hSens
    unfold resolveInvariantStatus at hSens
    cases h1 : resR.1.isEmpty <;> cases h2 : resR.2.1.isEmpty <;>
    cases h3 : resR.2.2.1.isEmpty <;> cases h4 : resR.2.2.2.1.isEmpty <;>
    simp_all
  -- Helper: show `buildGlobalSelection rs.specs q true false` has applicant match when mayApp ≠ [],
  -- and `buildGlobalSelection rs.specs q false false` has NO applicant match when mustApp = [].
  let csMin := buildGlobalSelection rs.specs q false false rs.entries
  have hGMin : IsGlobalReading rs.entries csMin :=
    buildGlobalSelection_valid rs.specs q false false rs.entries hNe
  rcases hSplit with ⟨hMuAEmpty, hMaANonEmpty⟩ | ⟨hMuSEmpty, hMaSNonEmpty⟩
  · let csApp := buildGlobalSelection rs.specs q true false rs.entries
    have hGApp : IsGlobalReading rs.entries csApp :=
      buildGlobalSelection_valid rs.specs q true false rs.entries hNe
    refine ⟨csApp, csMin, hGApp, hGMin, ?_⟩
    -- Show csApp has non-empty supportingApplicant, while csMin has empty supportingApplicant!
    have hEApp := evalAtStep_append_nonempty rs.specs ((rs.toCaseBaseWith csApp).before t).cases
      ((rs.toCaseBaseWith csApp).before t).departures t q csApp [] [] [] []
    have hEMin := evalAtStep_append_nonempty rs.specs ((rs.toCaseBaseWith csMin).before t).cases
      ((rs.toCaseBaseWith csMin).before t).departures t q csMin [] [] [] []
    have hAppHas : (csApp.foldl (evalAtStep rs.specs ((rs.toCaseBaseWith csApp).before t).cases
        ((rs.toCaseBaseWith csApp).before t).departures t q) ([], [], [], [])).1.isEmpty = false := by
      rcases (hR.2.1.mp hMaANonEmpty) with hNil | ⟨e, he, hCe⟩
      · simp at hNil
      · rcases (classifyEntry_may_exists_reading _ _ _ _ _ e (hNe e he)).1 hCe with ⟨hHold, r0, hr0, hCl0, hApp0⟩
        rcases pickReadingFor_mem rs.specs q true e (hNe e he) with ⟨rPick, hPick, hrPick⟩
        have hAppPick := pickReadingFor_match_witness rs.specs q true e hr0 hApp0 hPick
        have hMemApp : applyReading e.baseCase rPick ∈ csApp := by
          dsimp only [csApp, buildGlobalSelection]
          refine List.mem_map.mpr ⟨e, he, ?_⟩
          simp [hHold, hPick]
        apply hEApp.1.mpr
        right
        refine ⟨applyReading e.baseCase rPick, hMemApp, ?_⟩
        rw [classifyPrecedent_eq_of_global_past rs hGApp t q]
        -- Since r0 gave `.inl .applicant` and rPick has `precedentAppliesAFortiori = true`, rPick also gives `.inl .applicant`
        unfold classifyPrecedent at hCl0 ⊢
        have hm0 := applyReading_preserves_metadata e.baseCase r0
        have hmP := applyReading_preserves_metadata e.baseCase rPick
        have hd0 := findActiveDeparture_applyReading (rs.baseCaseBase.before t).cases (rs.baseCaseBase.before t).departures e.baseCase r0
        have hdP := findActiveDeparture_applyReading (rs.baseCaseBase.before t).cases (rs.baseCaseBase.before t).departures e.baseCase rPick
        simp only [hm0.2.1, hm0.2.2.1, hm0.2.2.2.2.2.1, hm0.2.2.2.2.2.2.2.2, hd0, hApp0] at hCl0
        simp only [hmP.2.1, hmP.2.2.1, hmP.2.2.2.2.2.1, hmP.2.2.2.2.2.2.2.2, hdP, hAppPick]
        exact hCl0
    have hMinEmpty : (csMin.foldl (evalAtStep rs.specs ((rs.toCaseBaseWith csMin).before t).cases
        ((rs.toCaseBaseWith csMin).before t).departures t q) ([], [], [], [])).1.isEmpty = true := by
      cases hFalse : (csMin.foldl (evalAtStep rs.specs ((rs.toCaseBaseWith csMin).before t).cases
          ((rs.toCaseBaseWith csMin).before t).departures t q) ([], [], [], [])).1.isEmpty with
      | true => rfl
      | false =>
        exfalso
        rcases (hEMin.1.mp hFalse) with hNil | ⟨c, hc, hCl⟩
        · simp at hNil
        · dsimp only [csMin, buildGlobalSelection] at hc
          rcases List.mem_map.mp hc with ⟨e, he, rfl⟩
          rw [classifyPrecedent_eq_of_global_past rs hGMin t q] at hCl
          have hNotMuE : (classifyEntry rs.specs (rs.baseCaseBase.before t).cases
              (rs.baseCaseBase.before t).departures t q e).1 = false := by
            cases ht : (classifyEntry rs.specs (rs.baseCaseBase.before t).cases
                (rs.baseCaseBase.before t).departures t q e).1 with
            | false => rfl
            | true =>
              have hNE := hR.1.mpr (Or.inr ⟨e, he, ht⟩)
              rw [hMuAEmpty] at hNE; cases hNE
          rcases pickReadingFor_mem rs.specs q false e (hNe e he) with ⟨rPick, hPick, hrPick⟩
          have hHold : e.baseCase.holding = .applicant := by
            have hh := classifyPrecedent_inl_holding _ _ _ _ _ _ _ hCl
            simpa [applyReading] using hh
          rcases (classifyEntry_not_must_exists_nonmatch _ _ _ _ _ e (hNe e he)).1 hNotMuE hHold with
            ⟨rBad, hrBad, _, _, hBadOr⟩
          simp only [hHold, hPick, Option.getD_some] at hCl
          rcases hBadOr with hF | hAllFail
          · have hPickF := pickReadingFor_match_witness rs.specs q false e hrBad hF hPick
            unfold classifyPrecedent at hCl
            simp only [hPickF, Bool.false_eq_true, ↓reduceIte] at hCl
            split at hCl <;> try cases hCl
            split at hCl <;> try cases hCl
            split at hCl <;> try cases hCl
            split at hCl <;> try cases hCl
            split at hCl <;> try cases hCl
            split at hCl <;> cases hCl
          · exact hAllFail rPick hrPick hCl
    -- Different applicant emptiness implies distinct PrecedentStatus!
    unfold evalAt
    simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change
      (match (csApp.foldl (evalAtStep rs.specs ((rs.toCaseBaseWith csApp).before t).cases
          ((rs.toCaseBaseWith csApp).before t).departures t q) ([], [], [], [])).1.isEmpty,
        (csApp.foldl (evalAtStep rs.specs ((rs.toCaseBaseWith csApp).before t).cases
          ((rs.toCaseBaseWith csApp).before t).departures t q) ([], [], [], [])).2.1.isEmpty with
        | false, true => PrecedentStatus.constrainedApplicant | true, false => .constrainedState
        | false, false => .chapmanTension | true, true => .unconstrained) ≠
      (match (csMin.foldl (evalAtStep rs.specs ((rs.toCaseBaseWith csMin).before t).cases
          ((rs.toCaseBaseWith csMin).before t).departures t q) ([], [], [], [])).1.isEmpty,
        (csMin.foldl (evalAtStep rs.specs ((rs.toCaseBaseWith csMin).before t).cases
          ((rs.toCaseBaseWith csMin).before t).departures t q) ([], [], [], [])).2.1.isEmpty with
        | false, true => PrecedentStatus.constrainedApplicant | true, false => .constrainedState
        | false, false => .chapmanTension | true, true => .unconstrained)
    rw [hAppHas, hMinEmpty]
    cases (csApp.foldl (evalAtStep rs.specs ((rs.toCaseBaseWith csApp).before t).cases
        ((rs.toCaseBaseWith csApp).before t).departures t q) ([], [], [], [])).2.1.isEmpty <;>
    cases (csMin.foldl (evalAtStep rs.specs ((rs.toCaseBaseWith csMin).before t).cases
        ((rs.toCaseBaseWith csMin).before t).departures t q) ([], [], [], [])).2.1.isEmpty <;>
    simp
  · let csSt := buildGlobalSelection rs.specs q false true rs.entries
    have hGSt : IsGlobalReading rs.entries csSt :=
      buildGlobalSelection_valid rs.specs q false true rs.entries hNe
    refine ⟨csSt, csMin, hGSt, hGMin, ?_⟩
    have hESt := evalAtStep_append_nonempty rs.specs ((rs.toCaseBaseWith csSt).before t).cases
      ((rs.toCaseBaseWith csSt).before t).departures t q csSt [] [] [] []
    have hEMin := evalAtStep_append_nonempty rs.specs ((rs.toCaseBaseWith csMin).before t).cases
      ((rs.toCaseBaseWith csMin).before t).departures t q csMin [] [] [] []
    have hStHas : (csSt.foldl (evalAtStep rs.specs ((rs.toCaseBaseWith csSt).before t).cases
        ((rs.toCaseBaseWith csSt).before t).departures t q) ([], [], [], [])).2.1.isEmpty = false := by
      rcases (hR.2.2.2.mp hMaSNonEmpty) with hNil | ⟨e, he, hCe⟩
      · simp at hNil
      · rcases (classifyEntry_may_exists_reading _ _ _ _ _ e (hNe e he)).2 hCe with ⟨hHold, r0, hr0, hCl0, hApp0⟩
        rcases pickReadingFor_mem rs.specs q true e (hNe e he) with ⟨rPick, hPick, hrPick⟩
        have hAppPick := pickReadingFor_match_witness rs.specs q true e hr0 hApp0 hPick
        have hMemSt : applyReading e.baseCase rPick ∈ csSt := by
          dsimp only [csSt, buildGlobalSelection]
          refine List.mem_map.mpr ⟨e, he, ?_⟩
          simp [hHold, hPick]
        apply hESt.2.mpr
        right
        refine ⟨applyReading e.baseCase rPick, hMemSt, ?_⟩
        rw [classifyPrecedent_eq_of_global_past rs hGSt t q]
        unfold classifyPrecedent at hCl0 ⊢
        have hm0 := applyReading_preserves_metadata e.baseCase r0
        have hmP := applyReading_preserves_metadata e.baseCase rPick
        have hd0 := findActiveDeparture_applyReading (rs.baseCaseBase.before t).cases (rs.baseCaseBase.before t).departures e.baseCase r0
        have hdP := findActiveDeparture_applyReading (rs.baseCaseBase.before t).cases (rs.baseCaseBase.before t).departures e.baseCase rPick
        simp only [hm0.2.1, hm0.2.2.1, hm0.2.2.2.2.2.1, hm0.2.2.2.2.2.2.2.2, hd0, hApp0] at hCl0
        simp only [hmP.2.1, hmP.2.2.1, hmP.2.2.2.2.2.1, hmP.2.2.2.2.2.2.2.2, hdP, hAppPick]
        exact hCl0
    have hMinEmpty : (csMin.foldl (evalAtStep rs.specs ((rs.toCaseBaseWith csMin).before t).cases
        ((rs.toCaseBaseWith csMin).before t).departures t q) ([], [], [], [])).2.1.isEmpty = true := by
      cases hFalse : (csMin.foldl (evalAtStep rs.specs ((rs.toCaseBaseWith csMin).before t).cases
          ((rs.toCaseBaseWith csMin).before t).departures t q) ([], [], [], [])).2.1.isEmpty with
      | true => rfl
      | false =>
        exfalso
        rcases (hEMin.2.mp hFalse) with hNil | ⟨c, hc, hCl⟩
        · simp at hNil
        · dsimp only [csMin, buildGlobalSelection] at hc
          rcases List.mem_map.mp hc with ⟨e, he, rfl⟩
          rw [classifyPrecedent_eq_of_global_past rs hGMin t q] at hCl
          have hNotMuE : (classifyEntry rs.specs (rs.baseCaseBase.before t).cases
              (rs.baseCaseBase.before t).departures t q e).2.2.1 = false := by
            cases ht : (classifyEntry rs.specs (rs.baseCaseBase.before t).cases
                (rs.baseCaseBase.before t).departures t q e).2.2.1 with
            | false => rfl
            | true =>
              have hNE := hR.2.2.1.mpr (Or.inr ⟨e, he, ht⟩)
              rw [hMuSEmpty] at hNE; cases hNE
          rcases pickReadingFor_mem rs.specs q false e (hNe e he) with ⟨rPick, hPick, hrPick⟩
          have hHold : e.baseCase.holding = .state := by
            have hh := classifyPrecedent_inl_holding _ _ _ _ _ _ _ hCl
            simpa [applyReading] using hh
          rcases (classifyEntry_not_must_exists_nonmatch _ _ _ _ _ e (hNe e he)).2 hNotMuE hHold with
            ⟨rBad, hrBad, _, hBadOr⟩
          simp only [hHold, hPick, Option.getD_some] at hCl
          rcases hBadOr with hF | hAllFail
          · have hPickF := pickReadingFor_match_witness rs.specs q false e hrBad hF hPick
            unfold classifyPrecedent at hCl
            simp only [hPickF, Bool.false_eq_true, ↓reduceIte] at hCl
            split at hCl <;> try cases hCl
            split at hCl <;> try cases hCl
            split at hCl <;> try cases hCl
            split at hCl <;> try cases hCl
            split at hCl <;> try cases hCl
            split at hCl <;> cases hCl
          · exact hAllFail rPick hrPick hCl
    unfold evalAt
    simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change
      (match (csSt.foldl (evalAtStep rs.specs ((rs.toCaseBaseWith csSt).before t).cases
          ((rs.toCaseBaseWith csSt).before t).departures t q) ([], [], [], [])).1.isEmpty,
        (csSt.foldl (evalAtStep rs.specs ((rs.toCaseBaseWith csSt).before t).cases
          ((rs.toCaseBaseWith csSt).before t).departures t q) ([], [], [], [])).2.1.isEmpty with
        | false, true => PrecedentStatus.constrainedApplicant | true, false => .constrainedState
        | false, false => .chapmanTension | true, true => .unconstrained) ≠
      (match (csMin.foldl (evalAtStep rs.specs ((rs.toCaseBaseWith csMin).before t).cases
          ((rs.toCaseBaseWith csMin).before t).departures t q) ([], [], [], [])).1.isEmpty,
        (csMin.foldl (evalAtStep rs.specs ((rs.toCaseBaseWith csMin).before t).cases
          ((rs.toCaseBaseWith csMin).before t).departures t q) ([], [], [], [])).2.1.isEmpty with
        | false, true => PrecedentStatus.constrainedApplicant | true, false => .constrainedState
        | false, false => .chapmanTension | true, true => .unconstrained)
    rw [hStHas, hMinEmpty]
    cases (csSt.foldl (evalAtStep rs.specs ((rs.toCaseBaseWith csSt).before t).cases
        ((rs.toCaseBaseWith csSt).before t).departures t q) ([], [], [], [])).1.isEmpty <;>
    cases (csMin.foldl (evalAtStep rs.specs ((rs.toCaseBaseWith csMin).before t).cases
        ((rs.toCaseBaseWith csMin).before t).departures t q) ([], [], [], [])).1.isEmpty <;>
    simp

/-! ### 7. Refinement Monotonicity, Verdict Preservation, and No Future Leakage -/

private theorem refinesEntries_baseCases {es' es : List ReadingEntry}
    (hRef : RefinesEntries es' es) :
    es'.map (·.baseCase) = es.map (·.baseCase) := by
  induction hRef with
  | nil => rfl
  | cons hBase _ _ _ ih => simp [hBase, ih]

private theorem refinesEntries_monotone_classify
    (specs : List DimensionSpec) (activeCases : List PrecedentCase)
    (activeDeps : List DepartureRecord) (queryDate : SimpleDate) (q : TargetCase)
    {e' e : ReadingEntry} (hBase : e'.baseCase = e.baseCase)
    (hNe' : e'.readings ≠ []) (hSub : ∀ r, r ∈ e'.readings → r ∈ e.readings) :
    ((classifyEntry specs activeCases activeDeps queryDate q e).1 = true →
      (classifyEntry specs activeCases activeDeps queryDate q e').1 = true) ∧
    ((classifyEntry specs activeCases activeDeps queryDate q e').2.1 = true →
      (classifyEntry specs activeCases activeDeps queryDate q e).2.1 = true) ∧
    ((classifyEntry specs activeCases activeDeps queryDate q e).2.2.1 = true →
      (classifyEntry specs activeCases activeDeps queryDate q e').2.2.1 = true) ∧
    ((classifyEntry specs activeCases activeDeps queryDate q e').2.2.2.1 = true →
      (classifyEntry specs activeCases activeDeps queryDate q e).2.2.2.1 = true) := by
  have hNe : e.readings ≠ [] := by
    intro hEmp
    cases h : e'.readings with
    | nil => exact hNe' h
    | cons r0 _ =>
      have := hSub r0 (by simp [h])
      simp [hEmp] at this
  have hE1 : e'.readings.isEmpty = false := by
    cases h : e'.readings with | nil => exact absurd h hNe' | cons _ _ => rfl
  have hE2 : e.readings.isEmpty = false := by
    cases h : e.readings with | nil => exact absurd h hNe | cons _ _ => rfl
  have hWitness : ∃ r0, r0 ∈ e'.readings := by
    cases h : e'.readings with | nil => exact absurd h hNe' | cons x _ => exact ⟨x, List.mem_cons_self⟩
  unfold classifyEntry
  simp only [hBase, hE1, hE2, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : (!e.baseCase.decisionDate.isValid) = true
  · simp [h1]
  · simp only [h1]
    by_cases h2 : (!e.baseCase.decisionDate.lt queryDate) = true
    · simp [h2]
    · simp only [h2]
      by_cases h3 : (!isBindingPrimaryPrecedent e.baseCase) = true
      · simp [h3]
      · simp only [h3]
        by_cases h4 : (e.baseCase.article != q.article) = true
        · simp [h4]
        · simp only [h4]
          cases hD : findActiveDeparture activeCases activeDeps e.baseCase with
          | some _ => simp
          | none =>
            simp only
            have hAllImp : e.readings.all (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true →
                e'.readings.all (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true := by
              intro hAll
              exact List.all_eq_true.mpr (fun r hr => List.all_eq_true.mp hAll r (hSub r hr))
            have hAnyImp : e'.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true →
                e.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true := by
              intro hAny
              rcases List.any_eq_true.mp hAny with ⟨r, hr, hApp⟩
              exact List.any_eq_true.mpr ⟨r, hSub r hr, hApp⟩
            have hAllAny' : e'.readings.all (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true →
                e'.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true := by
              intro hAll'
              rcases hWitness with ⟨r0, hr0⟩
              exact List.any_eq_true.mpr ⟨r0, hr0, List.all_eq_true.mp hAll' r0 hr0⟩
            cases e.baseCase.holding with
            | applicant =>
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro hMu
                by_cases hAnyE : e.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true
                · simp only [hAnyE, ↓reduceIte] at hMu
                  have hAll' := hAllImp hMu
                  simp [hAllAny' hAll', hAll']
                · simp [hAnyE] at hMu
              · intro hMa'
                by_cases hAny' : e'.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true
                · simp [hAnyImp hAny']
                · simp [hAny'] at hMa'
              · intro hMuS
                by_cases hAnyE : e.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true <;>
                  simp [hAnyE] at hMuS
              · intro hMaS'
                by_cases hAny' : e'.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true <;>
                  simp [hAny'] at hMaS'
            | state =>
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro hMuA
                by_cases hAnyE : e.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true <;>
                  simp [hAnyE] at hMuA
              · intro hMaA'
                by_cases hAny' : e'.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true <;>
                  simp [hAny'] at hMaA'
              · intro hMuS
                by_cases hAnyE : e.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true
                · simp only [hAnyE, ↓reduceIte] at hMuS
                  have hAll' := hAllImp hMuS
                  simp [hAllAny' hAll', hAll']
                · simp [hAnyE] at hMuS
              · intro hMaS'
                by_cases hAny' : e'.readings.any (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) = true
                · simp [hAnyImp hAny']
                · simp [hAny'] at hMaS'

private theorem refinesEntries_mem_corr {es' es : List ReadingEntry}
    (hRef : RefinesEntries es' es) :
    (∀ e ∈ es, ∃ e' ∈ es', e'.baseCase = e.baseCase ∧ e'.readings ≠ [] ∧ ∀ r, r ∈ e'.readings → r ∈ e.readings) ∧
    (∀ e' ∈ es', ∃ e ∈ es, e'.baseCase = e.baseCase ∧ e'.readings ≠ [] ∧ ∀ r, r ∈ e'.readings → r ∈ e.readings) := by
  induction hRef with
  | nil => simp
  | @cons e' e es' es hBase hNe' hSub _ ih =>
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact ⟨e', List.mem_cons_self, hBase, hNe', hSub⟩
      · rcases ih.1 x hm with ⟨y, hy, h1, h2, h3⟩
        exact ⟨y, List.mem_cons_of_mem _ hy, h1, h2, h3⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact ⟨e, List.mem_cons_self, hBase, hNe', hSub⟩
      · rcases ih.2 x hm with ⟨y, hy, h1, h2, h3⟩
        exact ⟨y, List.mem_cons_of_mem _ hy, h1, h2, h3⟩

private theorem classifyEntry_must_implies_may
    (specs : List DimensionSpec) (activeCases : List PrecedentCase)
    (activeDeps : List DepartureRecord) (queryDate : SimpleDate) (q : TargetCase)
    (e : ReadingEntry) :
    ((classifyEntry specs activeCases activeDeps queryDate q e).1 = true →
      (classifyEntry specs activeCases activeDeps queryDate q e).2.1 = true) ∧
    ((classifyEntry specs activeCases activeDeps queryDate q e).2.2.1 = true →
      (classifyEntry specs activeCases activeDeps queryDate q e).2.2.2.1 = true) := by
  unfold classifyEntry
  by_cases h1 : (!e.baseCase.decisionDate.isValid) = true
  · simp [h1]
  · simp only [h1]
    by_cases h2 : (!e.baseCase.decisionDate.lt queryDate) = true
    · simp [h2]
    · simp only [h2]
      by_cases h3 : (!isBindingPrimaryPrecedent e.baseCase) = true
      · simp [h3]
      · simp only [h3]
        by_cases h4 : (e.baseCase.article != q.article) = true
        · simp [h4]
        · simp only [h4]
          cases findActiveDeparture activeCases activeDeps e.baseCase with
          | some _ => simp
          | none =>
            simp only
            cases e.baseCase.holding with
            | applicant =>
              cases (if e.readings.isEmpty then [originalReading e.baseCase] else e.readings).any
                  (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) <;> simp
            | state =>
              cases (if e.readings.isEmpty then [originalReading e.baseCase] else e.readings).any
                  (fun r => precedentAppliesAFortiori specs (applyReading e.baseCase r) q) <;> simp

private theorem verdict_and_status (v1 v2 : Verdict) :
    (Verdict.and v1 v2).status = StatusTag.and v1.status v2.status := rfl

/-- **Theorem 3 (Refinement Monotonicity):**
    Narrowing each precedent's admissible reading set to a non-empty subset preserves
    EVERY reading-invariant outcome verbatim! -/
theorem readingInvariant_monotone_under_refinement
    (rs' rs : CaseReadingSpace) (t : SimpleDate) (q : TargetCase) (baseVerdict : Verdict)
    (hSpecs : rs'.specs = rs.specs)
    (hDeps  : rs'.departures = rs.departures)
    (hRef   : RefinesEntries rs'.entries rs.entries)
    (hInv   : (evalReadingInvariantAt rs t q baseVerdict).invariantStatus ≠ .readingSensitive) :
    (evalReadingInvariantAt rs' t q baseVerdict).invariantStatus =
    (evalReadingInvariantAt rs t q baseVerdict).invariantStatus := by
  cases hVal : t.isValid with
  | false =>
    unfold evalReadingInvariantAt
    simp [hVal]
  | true =>
    unfold evalReadingInvariantAt at hInv ⊢
    simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hInv ⊢
    have hBaseEq : rs'.baseCaseBase = rs.baseCaseBase := by
      unfold CaseReadingSpace.baseCaseBase
      rw [hSpecs, hDeps, refinesEntries_baseCases hRef]
    rw [hBaseEq, hSpecs]
    let past := rs.baseCaseBase.before t
    have hR  := evalReadingStep_nonempty rs.specs past.cases past.departures t q rs.entries [] [] [] [] [] []
    have hR' := evalReadingStep_nonempty rs.specs past.cases past.departures t q rs'.entries [] [] [] [] [] []
    let resR  := rs.entries.foldl  (evalReadingStep rs.specs past.cases past.departures t q) ([], [], [], [], [], [])
    let resR' := rs'.entries.foldl (evalReadingStep rs.specs past.cases past.departures t q) ([], [], [], [], [], [])
    have hMuA : resR.1.isEmpty = false → resR'.1.isEmpty = false := by
      intro h
      rcases hR.1.mp h with hNil | ⟨e, he, hCe⟩
      · simp at hNil
      · rcases (refinesEntries_mem_corr hRef).1 e he with ⟨e', he', hB, hNe', hSub⟩
        exact hR'.1.mpr (Or.inr ⟨e', he', (refinesEntries_monotone_classify _ _ _ _ _ hB hNe' hSub).1 hCe⟩)
    have hMaA : resR'.2.1.isEmpty = false → resR.2.1.isEmpty = false := by
      intro h
      rcases hR'.2.1.mp h with hNil | ⟨e', he', hCe'⟩
      · simp at hNil
      · rcases (refinesEntries_mem_corr hRef).2 e' he' with ⟨e, he, hB, hNe', hSub⟩
        exact hR.2.1.mpr (Or.inr ⟨e, he, (refinesEntries_monotone_classify _ _ _ _ _ hB hNe' hSub).2.1 hCe'⟩)
    have hMuS : resR.2.2.1.isEmpty = false → resR'.2.2.1.isEmpty = false := by
      intro h
      rcases hR.2.2.1.mp h with hNil | ⟨e, he, hCe⟩
      · simp at hNil
      · rcases (refinesEntries_mem_corr hRef).1 e he with ⟨e', he', hB, hNe', hSub⟩
        exact hR'.2.2.1.mpr (Or.inr ⟨e', he', (refinesEntries_monotone_classify _ _ _ _ _ hB hNe' hSub).2.2.1 hCe⟩)
    have hMaS : resR'.2.2.2.1.isEmpty = false → resR.2.2.2.1.isEmpty = false := by
      intro h
      rcases hR'.2.2.2.mp h with hNil | ⟨e', he', hCe'⟩
      · simp at hNil
      · rcases (refinesEntries_mem_corr hRef).2 e' he' with ⟨e, he, hB, hNe', hSub⟩
        exact hR.2.2.2.mpr (Or.inr ⟨e, he, (refinesEntries_monotone_classify _ _ _ _ _ hB hNe' hSub).2.2.2 hCe'⟩)
    have hMuALeMaA : resR.1.isEmpty = false → resR.2.1.isEmpty = false := by
      intro h; rcases hR.1.mp h with hNil | ⟨e, he, hCe⟩
      · simp at hNil
      · exact hR.2.1.mpr (Or.inr ⟨e, he, (classifyEntry_must_implies_may _ _ _ _ _ e).1 hCe⟩)
    have hMuSLeMaS : resR.2.2.1.isEmpty = false → resR.2.2.2.1.isEmpty = false := by
      intro h; rcases hR.2.2.1.mp h with hNil | ⟨e, he, hCe⟩
      · simp at hNil
      · exact hR.2.2.2.mpr (Or.inr ⟨e, he, (classifyEntry_must_implies_may _ _ _ _ _ e).2 hCe⟩)
    have hMuALeMaA' : resR'.1.isEmpty = false → resR'.2.1.isEmpty = false := by
      intro h; rcases hR'.1.mp h with hNil | ⟨e', he', hCe'⟩
      · simp at hNil
      · exact hR'.2.1.mpr (Or.inr ⟨e', he', (classifyEntry_must_implies_may _ _ _ _ _ e').1 hCe'⟩)
    have hMuSLeMaS' : resR'.2.2.1.isEmpty = false → resR'.2.2.2.1.isEmpty = false := by
      intro h; rcases hR'.2.2.1.mp h with hNil | ⟨e', he', hCe'⟩
      · simp at hNil
      · exact hR'.2.2.2.mpr (Or.inr ⟨e', he', (classifyEntry_must_implies_may _ _ _ _ _ e').2 hCe'⟩)
    have hHelper : ∀ (b1 b2 b3 b4 b1' b2' b3' b4' : Bool),
        (b1 = false → b1' = false) → (b2' = false → b2 = false) →
        (b3 = false → b3' = false) → (b4' = false → b4 = false) →
        (b1 = false → b2 = false) → (b3 = false → b4 = false) →
        (b1' = false → b2' = false) → (b3' = false → b4' = false) →
        (match b1, b2, b3, b4 with
          | false, _, true, true => InvariantStatus.invariantApplicant
          | true, true, false, _ => .invariantState
          | false, _, false, _ => .invariantChapmanTension
          | true, true, true, true => .invariantUnconstrained
          | _, _, _, _ => .readingSensitive) ≠ .readingSensitive →
        (match b1', b2', b3', b4' with
          | false, _, true, true => InvariantStatus.invariantApplicant
          | true, true, false, _ => .invariantState
          | false, _, false, _ => .invariantChapmanTension
          | true, true, true, true => .invariantUnconstrained
          | _, _, _, _ => .readingSensitive) =
        (match b1, b2, b3, b4 with
          | false, _, true, true => InvariantStatus.invariantApplicant
          | true, true, false, _ => .invariantState
          | false, _, false, _ => .invariantChapmanTension
          | true, true, true, true => .invariantUnconstrained
          | _, _, _, _ => .readingSensitive) := by
      decide
    exact hHelper resR.1.isEmpty resR.2.1.isEmpty resR.2.2.1.isEmpty resR.2.2.2.1.isEmpty
      resR'.1.isEmpty resR'.2.1.isEmpty resR'.2.2.1.isEmpty resR'.2.2.2.1.isEmpty
      hMuA hMaA hMuS hMaS hMuALeMaA hMuSLeMaS hMuALeMaA' hMuSLeMaS' hInv

/-- **Theorem 4 (Hard Violation Preservation):**
    Reading-invariant precedent reasoning NEVER overrides a hard Convention `.viol` verdict. -/
theorem readingInvariant_preserves_hard_viol
    (rs : CaseReadingSpace) (t : SimpleDate) (q : TargetCase) (baseVerdict : Verdict)
    (hViol : baseVerdict.status = .viol) :
    (evalReadingInvariantAt rs t q baseVerdict).combinedVerdict.status = .viol := by
  unfold evalReadingInvariantAt
  cases hVal : t.isValid with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    rw [verdict_and_status, hViol]; rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [verdict_and_status, hViol]
    cases resolveInvariantStatus _ _ _ _ <;> rfl

/-- **Theorem 5 (Open-Texture & Reading-Sensitivity Non-Collapse):**
    Whenever `baseVerdict` is `.undet` OR the precedent evaluation is `.readingSensitive`
    OR `.invariantChapmanTension`, `combinedVerdict.status` is NEVER `.sat`. -/
theorem readingInvariant_preserves_open_texture
    (rs : CaseReadingSpace) (t : SimpleDate) (q : TargetCase) (baseVerdict : Verdict)
    (hCond : baseVerdict.status = .undet ∨
             (evalReadingInvariantAt rs t q baseVerdict).invariantStatus = .readingSensitive ∨
             (evalReadingInvariantAt rs t q baseVerdict).invariantStatus = .invariantChapmanTension) :
    (evalReadingInvariantAt rs t q baseVerdict).combinedVerdict.status ≠ .sat := by
  cases hVal : t.isValid with
  | false =>
    unfold evalReadingInvariantAt
    simp only [hVal, Bool.not_false, ↓reduceIte]
    rw [verdict_and_status]
    cases baseVerdict.status <;> decide
  | true =>
    unfold evalReadingInvariantAt at hCond ⊢
    simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCond ⊢
    rw [verdict_and_status]
    rcases hCond with hUndet | hSens | hChap
    · rw [hUndet]
      cases resolveInvariantStatus _ _ _ _ <;> decide
    · simp only [hSens]
      cases baseVerdict.status <;> decide
    · simp only [hChap]
      cases baseVerdict.status <;> decide

/-- **Theorem 6 (Strict `< t` No-Future-Leakage):**
    Appending any future, same-day, or invalid-dated precedent entry `e` does NOT alter
    `invariantStatus`, `mustSupport*`, `maySupport*`, `readingSensitiveIds`, or `combinedVerdict`. -/
theorem readingInvariant_no_future_leakage
    (rs : CaseReadingSpace) (t : SimpleDate) (q : TargetCase) (baseVerdict : Verdict)
    (e : ReadingEntry)
    (hNotPast : ¬ (e.baseCase.decisionDate.isValid && e.baseCase.decisionDate.lt t) = true) :
    let rs' : CaseReadingSpace := { rs with entries := rs.entries ++ [e] }
    (evalReadingInvariantAt rs' t q baseVerdict).invariantStatus =
      (evalReadingInvariantAt rs t q baseVerdict).invariantStatus ∧
    (evalReadingInvariantAt rs' t q baseVerdict).mustSupportApplicant =
      (evalReadingInvariantAt rs t q baseVerdict).mustSupportApplicant ∧
    (evalReadingInvariantAt rs' t q baseVerdict).maySupportApplicant =
      (evalReadingInvariantAt rs t q baseVerdict).maySupportApplicant ∧
    (evalReadingInvariantAt rs' t q baseVerdict).mustSupportState =
      (evalReadingInvariantAt rs t q baseVerdict).mustSupportState ∧
    (evalReadingInvariantAt rs' t q baseVerdict).maySupportState =
      (evalReadingInvariantAt rs t q baseVerdict).maySupportState ∧
    (evalReadingInvariantAt rs' t q baseVerdict).combinedVerdict =
      (evalReadingInvariantAt rs t q baseVerdict).combinedVerdict := by
  dsimp only
  unfold evalReadingInvariantAt
  cases hVal : t.isValid with
  | false => simp [Bool.not_false]
  | true =>
    have hBeforeEq : ({ rs with entries := rs.entries ++ [e] }.baseCaseBase.before t) =
        (rs.baseCaseBase.before t) := by
      unfold CaseReadingSpace.baseCaseBase
      simp only [List.map_append, List.map_cons, List.map_nil]
      have hC := CaseBase.before_add_nonpast_case rs.baseCaseBase t e.baseCase hNotPast
      unfold CaseBase.before at hC ⊢
      congr 1
    have hEntryF :
        let past := rs.baseCaseBase.before t
        let c := classifyEntry rs.specs past.cases past.departures t q e
        c.1 = false ∧ c.2.1 = false ∧ c.2.2.1 = false ∧ c.2.2.2.1 = false ∧ c.2.2.2.2.1 = false := by
      dsimp only [classifyEntry]
      cases hv : e.baseCase.decisionDate.isValid with
      | false => simp
      | true =>
        cases hlt : e.baseCase.decisionDate.lt t with
        | false => simp
        | true => simp [hv, hlt] at hNotPast
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hBeforeEq,
      List.foldl_append, List.foldl_cons, List.foldl_nil, evalReadingStep]
    rcases hEntryF with ⟨h1, h2, h3, h4, _⟩
    simp [h1, h2, h3, h4]

/-! ### 8. Maximal Applicable Ratio, Distinguishing Factors, & Counterfactual Flips -/

/-- Exact predicate for whether a single factor `a` of `p` is `.known _` and satisfied
    *a fortiori* by `q` under `specs`. -/
def factorAppliesToTarget (specs : List DimensionSpec) (p : PrecedentCase)
    (q : TargetCase) (a : DimAssignment) : Bool :=
  (match a.val with | .known _ => true | _ => false) &&
  (match lookupSpec specs a.dimId with
   | none => false
   | some sp =>
     sp.article == p.article &&
     valAtLeastAsStrongFor p.holding sp.polarity a.val (lookupDim q.dims a.dimId))

/-- Maximal applicable ratio of `p` for `q`: the largest subset of `p.allCaseFacts`
    under which `p` applies *a fortiori* to `q` (with `counterFactors = []`). -/
def maximalApplicableRatio (specs : List DimensionSpec) (p : PrecedentCase)
    (q : TargetCase) : List DimAssignment :=
  p.allCaseFacts.filter (factorAppliesToTarget specs p q)

/-- **Theorem 7 (Maximal Applicable Ratio Soundness):**
    Whenever `maximalApplicableRatio specs p q` is non-empty, `p` applies *a fortiori* to `q`
    under that reading! -/
theorem maximalApplicableRatio_applies (specs : List DimensionSpec) (p : PrecedentCase)
    (q : TargetCase) (hNe : (maximalApplicableRatio specs p q).isEmpty = false) :
    precedentAppliesAFortiori specs
      (applyReading p { readingId := "maximal_applicable", ratioFactors := maximalApplicableRatio specs p q, counterFactors := [] })
      q = true := by
  unfold precedentAppliesAFortiori applyReading factorsSatisfied
  simp only [hNe, Bool.not_false, List.all_nil, Bool.and_true, Bool.true_and]
  have hAll : ∀ a ∈ maximalApplicableRatio specs p q, factorAppliesToTarget specs p q a = true := by
    intro a ha
    exact (List.mem_filter.mp ha).2
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro a ha
    have hf := hAll a ha
    unfold factorAppliesToTarget at hf
    exact (Bool.and_eq_true_iff.mp hf).1
  · apply List.all_eq_true.mpr
    intro a ha
    have hf := hAll a ha
    unfold factorAppliesToTarget at hf
    exact (Bool.and_eq_true_iff.mp hf).2

/-- **Theorem 8 (Maximal Applicable Ratio Maximality):**
    Adding ANY factor `a ∈ p.allCaseFacts` not already in `maximalApplicableRatio specs p q`
    causes `precedentAppliesAFortiori` to return `false`! -/
theorem maximalApplicableRatio_maximal (specs : List DimensionSpec) (p : PrecedentCase)
    (q : TargetCase) (a : DimAssignment)
    (hMem : a ∈ p.allCaseFacts)
    (hNotIn : a ∉ maximalApplicableRatio specs p q) :
    precedentAppliesAFortiori specs
      (applyReading p { readingId := "extended", ratioFactors := a :: maximalApplicableRatio specs p q, counterFactors := [] })
      q = false := by
  have hFail : factorAppliesToTarget specs p q a = false := by
    cases hv : factorAppliesToTarget specs p q a with
    | false => rfl
    | true => exact absurd (List.mem_filter.mpr ⟨hMem, hv⟩) hNotIn
  unfold factorAppliesToTarget at hFail
  unfold precedentAppliesAFortiori applyReading factorsSatisfied
  simp only [List.isEmpty_cons, Bool.not_false, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and]
  cases hV : a.val with
  | unknown => simp
  | notApplicable => simp
  | known n =>
    simp only [hV, Bool.true_and] at hFail ⊢
    cases hSp : lookupSpec specs a.dimId with
    | none => simp
    | some sp =>
      simp only [hSp] at hFail
      simp [hFail]

/-- Exact distinguishing factors in `p.ratioFactors ++ p.counterFactors` on which `q`
    fails to satisfy `p` *a fortiori*. -/
def distinguishingFactors (specs : List DimensionSpec) (p : PrecedentCase)
    (q : TargetCase) : List DimAssignment :=
  (p.ratioFactors ++ p.counterFactors).filter fun a =>
    !(match lookupSpec specs a.dimId with
      | none => false
      | some sp =>
        sp.article == p.article &&
        valAtLeastAsStrongFor p.holding sp.polarity a.val (lookupDim q.dims a.dimId))

/-- **Theorem 9 (Distinguishing Factors Exact `↔` Characterization):**
    For any precedent `p` with non-empty `.known` `ratioFactors`, `distinguishingFactors = []`
    IF AND ONLY IF `precedentAppliesAFortiori specs p q = true`! -/
theorem distinguishingFactors_empty_iff_applies (specs : List DimensionSpec) (p : PrecedentCase)
    (q : TargetCase)
    (hNonEmpty : p.ratioFactors.isEmpty = false)
    (hAllKnown : ∀ a ∈ p.ratioFactors, ∃ n, a.val = .known n) :
    distinguishingFactors specs p q = [] ↔ precedentAppliesAFortiori specs p q = true := by
  unfold distinguishingFactors precedentAppliesAFortiori factorsSatisfied
  simp only [hNonEmpty, Bool.not_false, Bool.true_and, List.filter_eq_nil_iff, Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro hNil
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a ha
      rcases hAllKnown a ha with ⟨n, hn⟩
      simp [hn]
    · intro a ha
      have h := hNil a (List.mem_append_left _ ha)
      cases hSp : lookupSpec specs a.dimId with
      | none => simp [hSp] at h
      | some sp => simp [hSp] at h ⊢; exact h
    · intro a ha
      have h := hNil a (List.mem_append_right _ ha)
      cases hSp : lookupSpec specs a.dimId with
      | none => simp [hSp] at h
      | some sp => simp [hSp] at h ⊢; exact h
  · intro ⟨⟨_, hR⟩, hC⟩ a ha
    rcases List.mem_append.mp ha with hr | hc
    · have h := hR a hr
      cases hSp : lookupSpec specs a.dimId with
      | none => simp [hSp] at h
      | some sp => simp [hSp] at h ⊢; exact h
    · have h := hC a hc
      cases hSp : lookupSpec specs a.dimId with
      | none => simp [hSp] at h
      | some sp => simp [hSp] at h ⊢; exact h

/-! ### 9. Single-Dimension Counterfactual Flip Witnesses -/

/-- Replace or insert a single dimension's value in a `TargetCase`. -/
def updateTargetDim (q : TargetCase) (dimId : String) (newVal : DimensionVal) : TargetCase :=
  let filtered := q.dims.filter (fun a => a.dimId != dimId)
  { q with dims := filtered ++ [{ dimId := dimId, val := newVal }] }

/-- Certified single-dimension counterfactual flip witness. -/
structure CounterfactualFlip where
  dimId        : String
  fromVal      : DimensionVal
  toLevel      : Nat
  stepDistance : Nat
  fromStatus   : InvariantStatus
  toStatus     : InvariantStatus
  deriving DecidableEq, Repr

private def absDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

private def rawCounterfactualFlips (rs : CaseReadingSpace) (t : SimpleDate) (q : TargetCase)
    (baseVerdict : Verdict) : List CounterfactualFlip :=
  let baseRes := evalReadingInvariantAt rs t q baseVerdict
  let artSpecs := rs.specs.filter (fun sp => sp.article == q.article)
  artSpecs.flatMap fun sp =>
    let curVal := lookupDim q.dims sp.id
    (List.range (sp.maxLevel + 1)).filterMap fun lvl =>
      let newVal := DimensionVal.known lvl
      if curVal == newVal then none
      else
        let q' := updateTargetDim q sp.id newVal
        let res' := evalReadingInvariantAt rs t q' baseVerdict
        if res'.invariantStatus != baseRes.invariantStatus then
          let dist := match curVal with
            | .known c => absDiff c lvl
            | _        => 1
          some {
            dimId        := sp.id
            fromVal      := curVal
            toLevel      := lvl
            stepDistance := dist
            fromStatus   := baseRes.invariantStatus
            toStatus     := res'.invariantStatus
          }
        else none

/-- Search all schema-valid single-dimension perturbations `0..sp.maxLevel` for `q.article`
    and return those that flip `evalReadingInvariantAt` to a distinct `InvariantStatus`,
    filtered to minimum step distance. -/
def findCounterfactualFlips (rs : CaseReadingSpace) (t : SimpleDate) (q : TargetCase)
    (baseVerdict : Verdict) : List CounterfactualFlip :=
  let raw := rawCounterfactualFlips rs t q baseVerdict
  match raw.foldl (fun acc cf => match acc with | none => some cf.stepDistance | some m => some (min m cf.stepDistance)) none with
  | none => []
  | some minD => raw.filter (fun cf => cf.stepDistance == minD)

/-- **Theorem 10 (Counterfactual Flip Witness Soundness):**
    Every counterfactual flip `cf` returned by `findCounterfactualFlips` genuinely changes
    `invariantStatus` when applied to `q` AND respects the schema's `0 ≤ toLevel ≤ maxLevel`! -/
theorem counterfactualFlip_witness_sound
    (rs : CaseReadingSpace) (t : SimpleDate) (q : TargetCase) (baseVerdict : Verdict)
    {cf : CounterfactualFlip}
    (hMem : cf ∈ findCounterfactualFlips rs t q baseVerdict) :
    (evalReadingInvariantAt rs t (updateTargetDim q cf.dimId (.known cf.toLevel)) baseVerdict).invariantStatus ≠
      (evalReadingInvariantAt rs t q baseVerdict).invariantStatus ∧
    ∃ sp ∈ rs.specs, sp.id = cf.dimId ∧ sp.article = q.article ∧ cf.toLevel ≤ sp.maxLevel := by
  unfold findCounterfactualFlips at hMem
  have hInRaw : cf ∈ rawCounterfactualFlips rs t q baseVerdict := by
    cases hFold : (rawCounterfactualFlips rs t q baseVerdict).foldl
        (fun acc cf => match acc with | none => some cf.stepDistance | some m => some (min m cf.stepDistance)) none with
    | none => simp [hFold] at hMem
    | some minD =>
      simp only [hFold] at hMem
      exact (List.mem_filter.mp hMem).1
  unfold rawCounterfactualFlips at hInRaw
  rcases List.mem_flatMap.mp hInRaw with ⟨sp, hSp, hInMap⟩
  rcases List.mem_filterMap.mp hInMap with ⟨lvl, hLvl, hEqSome⟩
  have hSpMem : sp ∈ rs.specs := (List.mem_filter.mp hSp).1
  have hSpArt : sp.article = q.article := by
    have := (List.mem_filter.mp hSp).2
    simpa using this
  have hLvlLe : lvl ≤ sp.maxLevel := by
    have := List.mem_range.mp hLvl
    omega
  cases hSame : (lookupDim q.dims sp.id == DimensionVal.known lvl) with
  | true => simp [hSame] at hEqSome
  | false =>
    simp only [hSame, Bool.false_eq_true, ↓reduceIte] at hEqSome
    cases hDiff : ((evalReadingInvariantAt rs t (updateTargetDim q sp.id (.known lvl)) baseVerdict).invariantStatus != (evalReadingInvariantAt rs t q baseVerdict).invariantStatus) with
    | false => simp [hDiff] at hEqSome
    | true =>
      simp only [hDiff, ↓reduceIte, Option.some.injEq] at hEqSome
      subst hEqSome
      refine ⟨?_, sp, hSpMem, rfl, hSpArt, hLvlLe⟩
      simpa using hDiff

/-! ### 10. Canonical Reading-Space Generator for Strasbourg Precedents -/

/-- Generate a doctrinally principled, non-empty list of admissible readings for `p`:
    1. `full_facts`: all `.known` facts in `p.allCaseFacts` as `ratioFactors` (narrowest reading);
    2. `canonical`: original `(p.ratioFactors, p.counterFactors)` if admissible and distinct;
    3. `drop_one_<dimId>`: if `knownFacts.length ≥ 3`, each single-factor-dropped reading
       (modeling reasonable judicial disagreement on whether any single peripheral fact
       was *obiter dictum* rather than essential *ratio*). -/
def canonicalReadingSpaceForCase (p : PrecedentCase) : ReadingEntry :=
  let knownFacts := p.allCaseFacts.filter (fun a => match a.val with | .known _ => true | _ => false)
  let baseR : AdmissibleReading :=
    if !knownFacts.isEmpty then
      { readingId := "narrow_all_facts", ratioFactors := knownFacts, counterFactors := [] }
    else originalReading p
  let dropOnes : List AdmissibleReading :=
    if knownFacts.length ≥ 3 then
      knownFacts.map fun dropped =>
        {
          readingId      := "broad_drop_" ++ dropped.dimId
          ratioFactors   := knownFacts.filter (fun a => a.dimId != dropped.dimId)
          counterFactors := []
        }
    else []
  let orig := originalReading p
  let withOrig :=
    if isAdmissibleReadingFor p orig && orig.ratioFactors != baseR.ratioFactors then
      [baseR, orig] ++ dropOnes
    else
      [baseR] ++ dropOnes
  { baseCase := p, readings := withOrig }

/-- Default 22-seed Strasbourg `CaseReadingSpace` (using canonical reading expansion). -/
def defaultStrasbourgReadingSpace : CaseReadingSpace := {
  specs      := defaultStrasbourgCaseBase.specs
  entries    := defaultStrasbourgCaseBase.cases.map canonicalReadingSpaceForCase
  departures := defaultStrasbourgCaseBase.departures
}

/-! ### 11. JSON CLI Interface (`lake exe echr reading-invariance --stdin`) -/

private def parseIsoDate (s : String) : Option SimpleDate :=
  match s.trimAscii.toString.splitOn "-" with
  | [ys, ms, ds] =>
    match ys.toNat?, ms.toNat?, ds.toNat? with
    | some y, some m, some d =>
      let dt : SimpleDate := ⟨y, m, d⟩
      if dt.isValid then some dt else none
    | _, _, _ => none
  | _ => none

private def normArticle (s : String) : Except String String :=
  match s.trimAscii.toString.toLower with
  | "art.10" | "art 10" | "art10" | "article 10" | "10" => .ok "Art.10"
  | "art.5§3-promptness" | "art5_3_promptness" | "art.5_3_promptness" | "5-3-promptness" | "art5_3_limb1" | "art.5§3_promptness" | "art.5§3_limb1" =>
    .ok "Art.5§3-promptness"
  | "art.5§3-remand" | "art5_3_remand" | "art.5_3_remand" | "5-3-remand" | "art5_3_limb2" | "art.5§3_remand" | "art.5§3_limb2" | "5§3_remand" =>
    .ok "Art.5§3-remand"
  | "art.5§3" | "art 5 § 3" | "art5_3" | "art.5_3" | "article 5 § 3" | "5-3" | "5§3" =>
    .error "ambiguous 'Art.5§3': specify distinct limb 'Art.5§3-promptness' or 'Art.5§3-remand'"
  | other => .error s!"unsupported article '{other}'"

private def parseDimVal (specs : List DimensionSpec) (article dimId : String) (v : Json) :
    Except String DimAssignment := do
  let sp ←
    match lookupSpec specs dimId with
    | some s =>
      if s.article == article then .ok s
      else .error s!"dimension '{dimId}' belongs to '{s.article}', not '{article}'"
    | none => .error s!"unknown dimension '{dimId}'"
  match v with
  | Json.num n =>
    if n.exponent == 0 && n.mantissa ≥ 0 then
      let lvl := n.mantissa.toNat
      if lvl ≤ sp.maxLevel then .ok { dimId := dimId, val := .known lvl }
      else .error s!"dimension '{dimId}' value {lvl} exceeds maxLevel {sp.maxLevel}"
    else .error s!"dimension '{dimId}' must be non-negative integer"
  | Json.str s =>
    match s.trimAscii.toString.toLower with
    | "unknown" => .ok { dimId := dimId, val := .unknown }
    | "not_applicable" | "na" | "n/a" => .ok { dimId := dimId, val := .notApplicable }
    | other => .error s!"dimension '{dimId}' invalid string '{other}'"
  | Json.null => .ok { dimId := dimId, val := .unknown }
  | _ => .error s!"dimension '{dimId}' must be integer, 'unknown', or 'not_applicable'"

private def parseDimsObj (specs : List DimensionSpec) (article : String) (j : Json) :
    Except String (List DimAssignment) :=
  match j with
  | Json.obj kvs => kvs.toList.mapM fun (k, v) => parseDimVal specs article k v
  | _ => .error "dimensions/factors must be a JSON object"

private def parseFormation (s : String) : Except String FormationTier :=
  match s.trimAscii.toString.toUpper with
  | "GC" | "GRAND_CHAMBER" => .ok .grandChamber
  | "PL_COURT" | "PLENARY_COURT" => .ok .plenaryCourt
  | "CH" | "CHAMBER" => .ok .chamber
  | "CM" | "COMMITTEE" => .ok .committee
  | "AO" | "ADVISORY_OPINION" => .ok .advisoryOpinion
  | "COMM" | "COMMISSION" => .ok .commission
  | other => .error s!"unknown formation '{other}'"

private def parseReading (specs : List DimensionSpec) (article : String) (j : Json) :
    Except String AdmissibleReading := do
  let rid := match j.getObjValAs? String "readingId" with | .ok s => s | .error _ => "custom"
  let ratio ←
    match j.getObjVal? "ratioFactors" with
    | .ok rv => parseDimsObj specs article rv
    | .error _ => .error "reading missing ratioFactors"
  let counter ←
    match j.getObjVal? "counterFactors" with
    | .ok cv => parseDimsObj specs article cv
    | .error _ => .ok []
  return { readingId := rid, ratioFactors := ratio, counterFactors := counter }

private def parseExtraEntry (specs : List DimensionSpec) (j : Json) : Except String ReadingEntry := do
  let cid ← j.getObjValAs? String "caseId"
  let hudoc := match j.getObjValAs? String "hudocItemId" with | .ok s => s | .error _ => ""
  let cname := match j.getObjValAs? String "caseName" with | .ok s => s | .error _ => cid
  let artRaw ← j.getObjValAs? String "article"
  let art ← normArticle artRaw
  let dateStr ← j.getObjValAs? String "decisionDate"
  let decDate ← match parseIsoDate dateStr with | some d => .ok d | none => .error s!"invalid decisionDate '{dateStr}'"
  let formStr ← j.getObjValAs? String "formation"
  let form ← parseFormation formStr
  let holdStr ← j.getObjValAs? String "holding"
  let hold : Side ←
    match holdStr.trimAscii.toString.toLower with
    | "applicant" | "violation" => .ok .applicant
    | "state" | "no_violation" => .ok .state
    | other => .error s!"invalid holding '{other}'"
  let ratio ←
    match j.getObjVal? "ratioFactors" with
    | .ok rv => parseDimsObj specs art rv
    | .error _ => .error s!"extraCase '{cid}' missing ratioFactors"
  let counter ←
    match j.getObjVal? "counterFactors" with
    | .ok cv => parseDimsObj specs art cv
    | .error _ => .ok []
  let p : PrecedentCase := {
    caseId         := cid
    hudocItemId    := hudoc
    caseName       := cname
    article        := art
    decisionDate   := decDate
    formation      := form
    docKind        := .judgment
    holding        := hold
    margin         := .moderate
    ratioFactors   := ratio
    counterFactors := counter
    allCaseFacts   := ratio ++ counter
    paragraphRefs  := []
  }
  match j.getObjVal? "readings" with
  | .ok (Json.arr arr) =>
    if arr.isEmpty then .error s!"extraCase '{cid}': readings array must be non-empty"
    else
      let rs ← arr.toList.mapM (parseReading specs art)
      for r in rs do
        if !isAdmissibleReadingFor p r then
          .error s!"extraCase '{cid}': reading '{r.readingId}' is not admissible for allCaseFacts"
      return { baseCase := p, readings := rs }
  | .ok _ => .error s!"extraCase '{cid}': readings must be a JSON array"
  | .error _ =>
    let expand := match j.getObjValAs? Bool "canonicalExpansion" with | .ok b => b | .error _ => true
    if expand then return canonicalReadingSpaceForCase p
    else return { baseCase := p, readings := [originalReading p] }

private def dimValToJson : DimensionVal → Json
  | .unknown       => Json.str "unknown"
  | .notApplicable => Json.str "not_applicable"
  | .known n       => Json.num n

private def flipToJson (cf : CounterfactualFlip) : Json :=
  Json.mkObj [
    ("dimId", Json.str cf.dimId),
    ("fromVal", dimValToJson cf.fromVal),
    ("toLevel", Json.num cf.toLevel),
    ("stepDistance", Json.num cf.stepDistance),
    ("fromStatus", Json.str cf.fromStatus.toCode),
    ("toStatus", Json.str cf.toStatus.toCode)
  ]

private def checkOptionalKind (j : Json) : Except String Unit := do
  match j.getObjVal? "kind" with
  | .error _ => .ok ()
  | .ok (Json.str s) =>
    if s == "reading_invariant_precedent" then .ok ()
    else .error s!"invalid kind '{s}' for reading-invariance (expected 'reading_invariant_precedent')"
  | .ok _ => .error "field 'kind' must be a string"

private def readingCountsByArticleJson (entries : List ReadingEntry) : Json :=
  let arts := ["Art.10", "Art.5§3-promptness", "Art.5§3-remand"]
  Json.mkObj (arts.map fun a =>
    let counts := (entries.filter (fun e => e.baseCase.article == a)).map (fun e => Json.num e.readings.length)
    (a, Json.arr counts.toArray))

private def evalSingleQueryJson (j : Json) : Except String Json := do
  checkOptionalKind j
  let qid := match j.getObjValAs? String "queryId" with | .ok s => s | .error _ => "q"
  let artRaw ← j.getObjValAs? String "article"
  let art ← normArticle artRaw
  let dateStr ← j.getObjValAs? String "queryDate"
  let qDate ← match parseIsoDate dateStr with | some d => .ok d | none => .error s!"invalid queryDate '{dateStr}'"
  let specs := defaultStrasbourgCaseBase.specs
  let dims ←
    match j.getObjVal? "dimensions" with
    | .ok dv => parseDimsObj specs art dv
    | .error _ => .ok []
  let includeSeeds := match j.getObjValAs? Bool "includeSeeds" with | .ok b => b | .error _ => true
  let expandSeeds := match j.getObjValAs? Bool "expandSeeds" with | .ok b => b | .error _ => true
  let computeFlips := match j.getObjValAs? Bool "computeCounterfactuals" with | .ok b => b | .error _ => true
  let seedEntries :=
    if !includeSeeds then []
    else if expandSeeds then defaultStrasbourgReadingSpace.entries
    else defaultStrasbourgCaseBase.cases.map (fun p => { baseCase := p, readings := [originalReading p] })
  let extraEntries ←
    match j.getObjVal? "extraCases" with
    | .ok (Json.arr arr) => arr.toList.mapM (parseExtraEntry specs)
    | .ok _ => .error "extraCases must be a JSON array"
    | .error _ => .ok []
  let rs : CaseReadingSpace := {
    specs      := specs
    entries    := seedEntries ++ extraEntries
    departures := defaultStrasbourgCaseBase.departures
  }
  let target : TargetCase := { article := art, dims := dims }
  let res := evalReadingInvariantAt rs qDate target Verdict.mkSat
  let flips := if computeFlips then findCounterfactualFlips rs qDate target Verdict.mkSat else []
  return Json.mkObj [
    ("queryId", Json.str qid),
    ("article", Json.str art),
    ("queryDate", Json.str dateStr),
    ("invariantStatus", Json.str res.invariantStatus.toCode),
    ("combinedStatus", Json.str (match res.combinedVerdict.status with | .sat => "sat" | .viol => "viol" | .undet => "undet" | .conf => "conf")),
    ("mustSupportApplicant", Json.arr (res.mustSupportApplicant.map Json.str).toArray),
    ("maySupportApplicant", Json.arr (res.maySupportApplicant.map Json.str).toArray),
    ("mustSupportState", Json.arr (res.mustSupportState.map Json.str).toArray),
    ("maySupportState", Json.arr (res.maySupportState.map Json.str).toArray),
    ("readingSensitiveIds", Json.arr (res.readingSensitiveIds.map Json.str).toArray),
    ("counterfactualFlips", Json.arr (flips.map flipToJson).toArray)
  ]

/-- CLI entrypoint for `lake exe echr reading-invariance --stdin`.
    Supports single query object or `{ "batch": [...] }` or `{ "sharedExtraCases": [...], "batch": [...] }`. -/
def runReadingInvarianceJson (raw : String) : Except String (UInt32 × String) := do
  let j ← Json.parse raw
  match j.getObjVal? "batch" with
  | .ok (Json.arr arr) =>
    -- Optional shared pool for fast batch evaluation across 918 cases!
    let specs := defaultStrasbourgCaseBase.specs
    let sharedExtras ←
      match j.getObjVal? "sharedExtraCases" with
      | .ok (Json.arr sArr) => sArr.toList.mapM (parseExtraEntry specs)
      | .ok _ => .error "sharedExtraCases must be a JSON array"
      | .error _ => .ok []
    let topIncludeSeeds := match j.getObjValAs? Bool "includeSeeds" with | .ok b => b | .error _ => true
    let topExpandSeeds := match j.getObjValAs? Bool "expandSeeds" with | .ok b => b | .error _ => true
    let topSeedEntries :=
      if !topIncludeSeeds then []
      else if topExpandSeeds then defaultStrasbourgReadingSpace.entries
      else defaultStrasbourgCaseBase.cases.map (fun p => { baseCase := p, readings := [originalReading p] })
    let baseEntries := topSeedEntries ++ sharedExtras
    let results ← arr.toList.mapM fun item => do
      if sharedExtras.isEmpty then
        evalSingleQueryJson item
      else
        checkOptionalKind item
        let qid := match item.getObjValAs? String "queryId" with | .ok s => s | .error _ => "q"
        let artRaw ← item.getObjValAs? String "article"
        let art ← normArticle artRaw
        let dateStr ← item.getObjValAs? String "queryDate"
        let qDate ← match parseIsoDate dateStr with | some d => .ok d | none => .error s!"invalid queryDate '{dateStr}'"
        let dims ←
          match item.getObjVal? "dimensions" with
          | .ok dv => parseDimsObj specs art dv
          | .error _ => .ok []
        let excludeId := match item.getObjValAs? String "excludeCaseId" with | .ok s => some s | .error _ => none
        let computeFlips := match item.getObjValAs? Bool "computeCounterfactuals" with | .ok b => b | .error _ => true
        let itemIncludeSeeds := match item.getObjValAs? Bool "includeSeeds" with | .ok b => b | .error _ => topIncludeSeeds
        let itemExpandSeeds := match item.getObjValAs? Bool "expandSeeds" with | .ok b => b | .error _ => topExpandSeeds
        let itemSeedEntries :=
          if !itemIncludeSeeds then []
          else if itemExpandSeeds then defaultStrasbourgReadingSpace.entries
          else defaultStrasbourgCaseBase.cases.map (fun p => { baseCase := p, readings := [originalReading p] })
        let itemExtras ←
          match item.getObjVal? "extraCases" with
          | .ok (Json.arr iArr) => iArr.toList.mapM (parseExtraEntry specs)
          | .ok _ => .error "extraCases must be a JSON array"
          | .error _ => .ok []
        let combined := itemSeedEntries ++ sharedExtras ++ itemExtras
        let entries := match excludeId with
          | some eid => combined.filter (fun e => e.baseCase.caseId != eid)
          | none => combined
        let rs : CaseReadingSpace := {
          specs      := specs
          entries    := entries
          departures := defaultStrasbourgCaseBase.departures
        }
        let target : TargetCase := { article := art, dims := dims }
        let res := evalReadingInvariantAt rs qDate target Verdict.mkSat
        let flips := if computeFlips then findCounterfactualFlips rs qDate target Verdict.mkSat else []
        return Json.mkObj [
          ("queryId", Json.str qid),
          ("article", Json.str art),
          ("queryDate", Json.str dateStr),
          ("invariantStatus", Json.str res.invariantStatus.toCode),
          ("combinedStatus", Json.str (match res.combinedVerdict.status with | .sat => "sat" | .viol => "viol" | .undet => "undet" | .conf => "conf")),
          ("mustSupportApplicant", Json.arr (res.mustSupportApplicant.map Json.str).toArray),
          ("maySupportApplicant", Json.arr (res.maySupportApplicant.map Json.str).toArray),
          ("mustSupportState", Json.arr (res.mustSupportState.map Json.str).toArray),
          ("maySupportState", Json.arr (res.maySupportState.map Json.str).toArray),
          ("readingSensitiveIds", Json.arr (res.readingSensitiveIds.map Json.str).toArray),
          ("counterfactualFlips", Json.arr (flips.map flipToJson).toArray)
        ]
    let out := Json.mkObj [
      ("count", Json.num results.length),
      ("poolReadingCountsByArticle", readingCountsByArticleJson baseEntries),
      ("results", Json.arr results.toArray)
    ]
    return (0, out.compress)
  | .ok _ => .error "batch must be a JSON array"
  | .error _ =>
    let r ← evalSingleQueryJson j
    return (0, r.compress)

/-! ### 9. Non-Vacuous vs Vacuous Invariance Diagnosis & Same-Day Boundary -/

/-- Explicit vacuity diagnostic separating genuinely supported reading-invariant constraints
    from vacuous zero-prior outcomes, invalid query dates, reading-sensitive targets, and
    invariant *Chapman* § 70 tensions. -/
inductive InvarianceVacuityKind where
  | invalidQueryDate
  | vacuousZeroPriorEligible
  | nonVacuousConstrained (mustSupportCount priorEligibleCount : Nat)
  | nonVacuousChapmanTension (mustSupportCount priorEligibleCount : Nat)
  | nonVacuousReadingSensitive (sensitiveCount priorEligibleCount : Nat)
  | nonVacuousUnconstrained (priorEligibleCount : Nat)
  deriving DecidableEq, Repr

/-- Count of prior eligible base entries strictly before `queryDate` in reading space `rs`. -/
def readingSpacePriorEligibleCount (rs : CaseReadingSpace) (queryDate : SimpleDate)
    (q : TargetCase) : Nat :=
  evalAtPriorEligibleCount rs.baseCaseBase queryDate q

/-- Diagnose whether a reading-invariance evaluation is invalid-date, vacuous due to zero
    prior eligible entries, genuinely constrained across all readings (`invariantApplicant` /
    `invariantState`), reading-sensitive, in invariant *Chapman* tension, or unconstrained.
    Dispatches directly on `res.invariantStatus` so `readingSensitive` and
    `invariantChapmanTension` are NEVER misclassified as `nonVacuousConstrained`. -/
def diagnoseInvarianceVacuity (rs : CaseReadingSpace) (queryDate : SimpleDate)
    (q : TargetCase) : InvarianceVacuityKind :=
  if !queryDate.isValid then
    .invalidQueryDate
  else
    let priorCount := readingSpacePriorEligibleCount rs queryDate q
    if priorCount == 0 then
      .vacuousZeroPriorEligible
    else
      let res := evalReadingInvariantAt rs queryDate q Verdict.mkSat
      match res.invariantStatus with
      | .invariantApplicant =>
        .nonVacuousConstrained res.mustSupportApplicant.length priorCount
      | .invariantState =>
        .nonVacuousConstrained res.mustSupportState.length priorCount
      | .invariantChapmanTension =>
        .nonVacuousChapmanTension
          (res.mustSupportApplicant.length + res.mustSupportState.length) priorCount
      | .readingSensitive =>
        .nonVacuousReadingSensitive res.readingSensitiveIds.length priorCount
      | .invariantUnconstrained =>
        .nonVacuousUnconstrained priorCount

/-- **Universal Diagnostic Fidelity Theorem (`readingSensitive` Never Misclassified as Constrained)**:
    Whenever `queryDate` is valid, at least one prior eligible entry exists, and
    `evalReadingInvariantAt` yields `.readingSensitive`, `diagnoseInvarianceVacuity` ALWAYS
    returns `.nonVacuousReadingSensitive` (never `.nonVacuousConstrained`). -/
theorem diagnoseInvarianceVacuity_readingSensitive_exact
    (rs : CaseReadingSpace) (queryDate : SimpleDate) (q : TargetCase)
    (hVal : queryDate.isValid = true)
    (hPrior : readingSpacePriorEligibleCount rs queryDate q ≠ 0)
    (hSens : (evalReadingInvariantAt rs queryDate q Verdict.mkSat).invariantStatus = .readingSensitive) :
    diagnoseInvarianceVacuity rs queryDate q =
      .nonVacuousReadingSensitive
        (evalReadingInvariantAt rs queryDate q Verdict.mkSat).readingSensitiveIds.length
        (readingSpacePriorEligibleCount rs queryDate q) := by
  unfold diagnoseInvarianceVacuity
  simp [hVal, hPrior, hSens]

/-- **Universal Diagnostic Fidelity Theorem (`invariantChapmanTension` Never Misclassified as Constrained)**:
    Whenever `queryDate` is valid, at least one prior eligible entry exists, and
    `evalReadingInvariantAt` yields `.invariantChapmanTension`, `diagnoseInvarianceVacuity`
    ALWAYS returns `.nonVacuousChapmanTension` (never `.nonVacuousConstrained`). -/
theorem diagnoseInvarianceVacuity_chapmanTension_exact
    (rs : CaseReadingSpace) (queryDate : SimpleDate) (q : TargetCase)
    (hVal : queryDate.isValid = true)
    (hPrior : readingSpacePriorEligibleCount rs queryDate q ≠ 0)
    (hChap : (evalReadingInvariantAt rs queryDate q Verdict.mkSat).invariantStatus = .invariantChapmanTension) :
    diagnoseInvarianceVacuity rs queryDate q =
      .nonVacuousChapmanTension
        ((evalReadingInvariantAt rs queryDate q Verdict.mkSat).mustSupportApplicant.length +
         (evalReadingInvariantAt rs queryDate q Verdict.mkSat).mustSupportState.length)
        (readingSpacePriorEligibleCount rs queryDate q) := by
  unfold diagnoseInvarianceVacuity
  simp [hVal, hPrior, hChap]

/-- **Universal Non-Vacuous Invariance Theorem (`invariantApplicant`)**:
    Whenever `evalReadingInvariantAt` yields `.invariantApplicant` (on a valid `queryDate`),
    `mustSupportApplicant` is strictly non-empty (`≥ 1`), proving the constraint is never vacuous. -/
theorem invariantApplicant_has_nonempty_must_support
    (rs : CaseReadingSpace) (queryDate : SimpleDate) (q : TargetCase) (v : Verdict)
    (hInv : (evalReadingInvariantAt rs queryDate q v).invariantStatus = .invariantApplicant) :
    (evalReadingInvariantAt rs queryDate q v).mustSupportApplicant.length ≥ 1 := by
  unfold evalReadingInvariantAt at hInv ⊢
  by_cases hVal : queryDate.isValid = true
  · simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hInv ⊢
    rcases hFold : rs.entries.foldl
        (evalReadingStep rs.specs (rs.baseCaseBase.before queryDate).cases
          (rs.baseCaseBase.before queryDate).departures queryDate q)
        ([], [], [], [], [], []) with ⟨muA, maA, muS, maS, sens, excl⟩
    rw [hFold] at hInv
    dsimp only at hInv ⊢
    cases muA with
    | nil =>
      cases maA <;> cases muS <;> cases maS <;> simp [resolveInvariantStatus] at hInv
    | cons _ _ =>
      simp
  · simp [hVal] at hInv

/-- **Universal Non-Vacuous Invariance Theorem (`invariantState`)**:
    Whenever `evalReadingInvariantAt` yields `.invariantState`, `mustSupportState` is strictly
    non-empty (`≥ 1`), proving the state constraint is never vacuous. -/
theorem invariantState_has_nonempty_must_support
    (rs : CaseReadingSpace) (queryDate : SimpleDate) (q : TargetCase) (v : Verdict)
    (hInv : (evalReadingInvariantAt rs queryDate q v).invariantStatus = .invariantState) :
    (evalReadingInvariantAt rs queryDate q v).mustSupportState.length ≥ 1 := by
  unfold evalReadingInvariantAt at hInv ⊢
  by_cases hVal : queryDate.isValid = true
  · simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hInv ⊢
    rcases hFold : rs.entries.foldl
        (evalReadingStep rs.specs (rs.baseCaseBase.before queryDate).cases
          (rs.baseCaseBase.before queryDate).departures queryDate q)
        ([], [], [], [], [], []) with ⟨muA, maA, muS, maS, sens, excl⟩
    rw [hFold] at hInv
    dsimp only at hInv ⊢
    cases muS with
    | nil =>
      cases muA <;> cases maA <;> cases maS <;> simp [resolveInvariantStatus] at hInv
    | cons _ _ =>
      simp
  · simp [hVal] at hInv

/-- **Same-Day Vacuity vs 1-Day Prior Support Witness**:
    When a reading space contains only a single same-day entry (`2020-05-10`), querying at
    `2020-05-10` yields `readingSpacePriorEligibleCount = 0` and `.vacuousZeroPriorEligible`;
    moving the same precedent 1 day earlier (`2020-05-09`) increases prior count to `1` and
    yields `.nonVacuousConstrained 1 1`. -/
theorem witness_same_day_vacuous_vs_prior_day_nonvacuous :
    let baseP (d : SimpleDate) : PrecedentCase := {
      caseId := "P_BOUNDARY", hudocItemId := "SYNTH-BOUNDARY-1", caseName := "Boundary Case",
      article := "Art.10", decisionDate := d, formation := .chamber,
      docKind := .judgment, holding := .applicant, margin := .narrow,
      ratioFactors := [{ dimId := "art10_speech_public_interest", val := .known 2 }],
      counterFactors := [], allCaseFacts := [], paragraphRefs := []
    }
    let rsSame : CaseReadingSpace := {
      specs := defaultStrasbourgCaseBase.specs,
      entries := [{ baseCase := baseP ⟨2020, 5, 10⟩, readings := [originalReading (baseP ⟨2020, 5, 10⟩)] }],
      departures := []
    }
    let rsPrior : CaseReadingSpace := {
      specs := defaultStrasbourgCaseBase.specs,
      entries := [{ baseCase := baseP ⟨2020, 5, 9⟩, readings := [originalReading (baseP ⟨2020, 5, 9⟩)] }],
      departures := []
    }
    let q : TargetCase := {
      article := "Art.10",
      dims := [{ dimId := "art10_speech_public_interest", val := .known 2 }]
    }
    readingSpacePriorEligibleCount rsSame ⟨2020, 5, 10⟩ q = 0 ∧
    diagnoseInvarianceVacuity rsSame ⟨2020, 5, 10⟩ q = .vacuousZeroPriorEligible ∧
    readingSpacePriorEligibleCount rsPrior ⟨2020, 5, 10⟩ q = 1 ∧
    diagnoseInvarianceVacuity rsPrior ⟨2020, 5, 10⟩ q = .nonVacuousConstrained 1 1 := by
  decide

end Echr.Core.ReadingInvariance

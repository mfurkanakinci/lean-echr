/-
  Echr/Core/Defeasible.lean
  Deontic, Hohfeldian, and defeasible legal reasoning kernel specialized for
  the European Convention on Human Rights (Lean 4).

  Design principles:
    - Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
    - Hohfeldian 8-position calculus with proven correlative/opposite involutions.
    - Polynomial memoized Dung grounded-extension fixpoint (`computeGroundedTable` /
      `computeGrounded`) with early fixpoint termination (B4), strict valid-endpoint
      edge filtering (B7), and a universal mathematical fixpoint theorem
      `stepGrounded_computeGrounded_fixpoint` for ALL finite argumentation graphs.
    - Strongly-typed ECHR Three-Stage Interference Test (`evalTypedThreeStageInterference`)
      restricted at the type level to closed-list qualified clauses (`QualifiedClause`),
      computing closed-list membership per article directly from treaty text (B2) and
      modelling *Merabishvili v. Georgia* [GC] §§ 303–305, 318 Art. 18 purpose
      plurality and predominance with safe `.ulteriorPurposeFactUnknown` default (B1).
    - Low-level combinator `evalThreeStageInterference` retained for per-article
      modules (M8/M9) that perform their own article-specific scope, closed-list,
      and Art. 18 predominance dispatch before delegating.
-/

import Echr.Core.Verdict

namespace Echr.Core.Defeasible

open Echr.Core.Verdict

/-! ### 1. Hohfeldian Normative Positions -/

inductive HohfeldianOrder where
  | firstOrder
  | secondOrder
  deriving DecidableEq, Repr

inductive HohfeldianPosition where
  | claimRight
  | duty
  | privilege
  | noRight
  | power
  | liability
  | immunity
  | disability
  deriving DecidableEq, Repr

def HohfeldianPosition.order : HohfeldianPosition → HohfeldianOrder
  | .claimRight | .duty | .privilege | .noRight => .firstOrder
  | .power | .liability | .immunity | .disability => .secondOrder

def HohfeldianPosition.correlative : HohfeldianPosition → HohfeldianPosition
  | .claimRight => .duty
  | .duty       => .claimRight
  | .privilege  => .noRight
  | .noRight    => .privilege
  | .power      => .liability
  | .liability  => .power
  | .immunity   => .disability
  | .disability => .immunity

def HohfeldianPosition.opposite : HohfeldianPosition → HohfeldianPosition
  | .claimRight => .noRight
  | .noRight    => .claimRight
  | .duty       => .privilege
  | .privilege  => .duty
  | .power      => .disability
  | .disability => .power
  | .liability  => .immunity
  | .immunity   => .liability

theorem hohfeld_correlative_involutive (p : HohfeldianPosition) :
    p.correlative.correlative = p := by
  cases p <;> rfl

theorem hohfeld_opposite_involutive (p : HohfeldianPosition) :
    p.opposite.opposite = p := by
  cases p <;> rfl

theorem hohfeld_correlative_preserves_order (p : HohfeldianPosition) :
    p.correlative.order = p.order := by
  cases p <;> rfl

theorem hohfeld_opposite_preserves_order (p : HohfeldianPosition) :
    p.opposite.order = p.order := by
  cases p <;> rfl

/-! ### 2. Normative Hierarchy & Polynomial Memoized Dung Grounded Semantics (B4 & B7) -/

/-- Normative strength tiers in ECHR architecture. -/
inductive RuleStrength where
  | absoluteNonDerogable   -- Art. 3, Art. 4 § 1, Art. 7, Art. 15 § 2 core
  | conventionRight        -- Primary Convention / Protocol right
  | explicitException      -- Explicit treaty exception (e.g., Art. 2 § 2, Art. 4 § 3, Art. 5 § 1(a)-(f))
  | qualifiedLimitation    -- Art. 8 § 2 – 11 § 2 qualified interference clause
  | derogationMeasure      -- Art. 15 § 1 emergency derogation
  | proceduralGate         -- Art. 34–35 admissibility / Rules of Court
  deriving DecidableEq, Repr

/-- Numerical priority weight (higher overrides lower where defeat is permitted). -/
def RuleStrength.rank : RuleStrength → Nat
  | .absoluteNonDerogable => 100
  | .explicitException    => 80
  | .derogationMeasure    => 70
  | .qualifiedLimitation  => 60
  | .conventionRight      => 50
  | .proceduralGate       => 40

/-- Margin of appreciation coordinate for interpretive sensitivity analyses. -/
inductive MarginOfAppreciation where
  | narrow
  | moderate
  | wide
  deriving DecidableEq, Repr

/-- Finite Dung grounded-extension labelling for argumentation/defeat graphs. -/
inductive GroundedLabel where
  | accepted
  | defeated
  | undecided
  deriving DecidableEq, Repr

/-- Information ordering on Dung grounded labels (`.undecided ≤ .accepted`, `.undecided ≤ .defeated`). -/
def GroundedLabel.le : GroundedLabel → GroundedLabel → Bool
  | .undecided, _ => true
  | .accepted, .accepted => true
  | .defeated, .defeated => true
  | _, _ => false

/-- Directed attack edge (`attacker` defeats `target`). -/
structure AttackEdge where
  attacker : String
  target   : String
  deriving DecidableEq, Repr

/-- Filter attack edges strictly to pairs whose attacker AND target belong to `nodes` (B7).
    Unregistered external attackers can NEVER silently block a registered argument. -/
def validAttackEdges (nodes : List String) (edges : List AttackEdge) : List AttackEdge :=
  edges.filter (fun e => nodes.contains e.attacker && nodes.contains e.target)

/-- One step of the characteristic Dung grounded-extension operator (with B7 endpoint filtering). -/
def stepGrounded (nodes : List String) (edges : List AttackEdge)
    (cur : String → GroundedLabel) : String → GroundedLabel :=
  let vEdges := validAttackEdges nodes edges
  fun n =>
    if !nodes.contains n then .undecided
    else
      let attackers := (vEdges.filter (fun e => e.target == n)).map (·.attacker)
      if attackers.any (fun a => cur a == .accepted) then
        .defeated
      else if attackers.all (fun a => cur a == .defeated) then
        .accepted
      else
        .undecided

/-- Reference mathematical iteration of `stepGrounded` from all-`.undecided` (used in proofs). -/
def iterateGrounded (nodes : List String) (edges : List AttackEdge) :
    Nat → (String → GroundedLabel)
  | 0 => fun _ => .undecided
  | k + 1 => stepGrounded nodes edges (iterateGrounded nodes edges k)

/-- Lookup a node's label in a memoized association table (default `.undecided`). -/
def lookupGroundedTable (tbl : List (String × GroundedLabel)) (n : String) : GroundedLabel :=
  match tbl.find? (fun p => p.1 == n) with
  | some (_, lbl) => lbl
  | none => .undecided

/-- One memoized table step: evaluates each unique node ONCE per round using the
    previous round's table (eliminating exponential recomputation, B4). -/
def stepGroundedTable (uniqNodes : List String) (vEdges : List AttackEdge)
    (tbl : List (String × GroundedLabel)) : List (String × GroundedLabel) :=
  uniqNodes.map fun n =>
    let attackers := (vEdges.filter (fun e => e.target == n)).map (·.attacker)
    let lbl :=
      if attackers.any (fun a => lookupGroundedTable tbl a == .accepted) then
        .defeated
      else if attackers.all (fun a => lookupGroundedTable tbl a == .defeated) then
        .accepted
      else
        .undecided
    (n, lbl)

/-- Iterate the memoized table operator up to `fuel` rounds, stopping IMMEDIATELY
    once a fixpoint (`next == tbl`) is reached (B4). -/
def iterateGroundedTable (uniqNodes : List String) (vEdges : List AttackEdge) :
    Nat → List (String × GroundedLabel) → List (String × GroundedLabel)
  | 0, tbl => tbl
  | k + 1, tbl =>
    let next := stepGroundedTable uniqNodes vEdges tbl
    if next == tbl then tbl
    else iterateGroundedTable uniqNodes vEdges k next

/-- Polynomial-time memoized Dung grounded-extension table (`O(|V|² · (|V| + |E|))`
    worst-case with association-list lookup and per-node edge scan; early fixpoint exit, B4 & B7). -/
def computeGroundedTable (nodes : List String) (edges : List AttackEdge) :
    List (String × GroundedLabel) :=
  let uniq := nodes.eraseDups
  let vEdges := validAttackEdges nodes edges
  let init := uniq.map (fun n => (n, GroundedLabel.undecided))
  iterateGroundedTable uniq vEdges (uniq.length + 1) init

/-- Compute the finite Dung grounded extension via the memoized polynomial table (B4 & B7). -/
def computeGrounded (nodes : List String) (edges : List AttackEdge) : String → GroundedLabel :=
  let tbl := computeGroundedTable nodes edges
  fun n => lookupGroundedTable tbl n

/-! ### Universal Mathematical Proofs for Dung Grounded Fixpoint & Memoized Equivalence (B4 & B7) -/

private theorem groundedLabel_le_refl (x : GroundedLabel) : x.le x = true := by
  cases x <;> rfl

private theorem groundedLabel_le_accepted {x y : GroundedLabel}
    (hle : x.le y = true) (hx : x = .accepted) : y = .accepted := by
  subst hx; cases y <;> simp [GroundedLabel.le] at hle ⊢

private theorem groundedLabel_le_defeated {x y : GroundedLabel}
    (hle : x.le y = true) (hx : x = .defeated) : y = .defeated := by
  subst hx; cases y <;> simp [GroundedLabel.le] at hle ⊢

private theorem groundedLabel_ne_undecided_eq {x y : GroundedLabel}
    (hle : x.le y = true) (hne : x ≠ .undecided) : x = y := by
  cases x <;> cases y <;> simp [GroundedLabel.le] at hle hne ⊢

private theorem stepGrounded_mono (nodes : List String) (edges : List AttackEdge)
    (f g : String → GroundedLabel)
    (hle : ∀ x, (f x).le (g x) = true) :
    ∀ n, (stepGrounded nodes edges f n).le (stepGrounded nodes edges g n) = true := by
  intro n
  unfold stepGrounded
  cases hmem : nodes.contains n with
  | false => simp [GroundedLabel.le]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let attackers := ((validAttackEdges nodes edges).filter (fun e => e.target == n)).map (·.attacker)
    change GroundedLabel.le
           (if attackers.any (fun a => f a == GroundedLabel.accepted) then GroundedLabel.defeated
            else if attackers.all (fun a => f a == GroundedLabel.defeated) then GroundedLabel.accepted
            else GroundedLabel.undecided)
           (if attackers.any (fun a => g a == GroundedLabel.accepted) then GroundedLabel.defeated
            else if attackers.all (fun a => g a == GroundedLabel.defeated) then GroundedLabel.accepted
            else GroundedLabel.undecided) = true
    by_cases hanyF : attackers.any (fun a => f a == .accepted) = true
    · have hanyG : attackers.any (fun a => g a == .accepted) = true := by
        rw [List.any_eq_true] at hanyF ⊢
        rcases hanyF with ⟨a, ha, hfa⟩
        refine ⟨a, ha, ?_⟩
        simp only [beq_iff_eq] at hfa ⊢
        exact groundedLabel_le_accepted (hle a) hfa
      simp [hanyF, hanyG, GroundedLabel.le]
    · simp only [hanyF, Bool.false_eq_true, ↓reduceIte]
      by_cases hallF : attackers.all (fun a => f a == .defeated) = true
      · have hallG : attackers.all (fun a => g a == .defeated) = true := by
          rw [List.all_eq_true] at hallF ⊢
          intro a ha
          have hfa := hallF a ha
          simp only [beq_iff_eq] at hfa ⊢
          exact groundedLabel_le_defeated (hle a) hfa
        have hnoAccG : attackers.any (fun a => g a == .accepted) = false := by
          rw [List.any_eq_false]
          intro a ha
          have hga := (List.all_eq_true.mp hallG) a ha
          simp only [beq_iff_eq] at hga
          simp [hga]
        simp [hallF, hallG, hnoAccG, GroundedLabel.le]
      · simp [hallF, GroundedLabel.le]

private theorem iterateGrounded_mono (nodes : List String) (edges : List AttackEdge) :
    ∀ k x, (iterateGrounded nodes edges k x).le (iterateGrounded nodes edges (k + 1) x) = true
  | 0, _ => rfl
  | k + 1, x => stepGrounded_mono nodes edges _ _ (iterateGrounded_mono nodes edges k) x

private theorem iterateGrounded_outside (nodes : List String) (edges : List AttackEdge) :
    ∀ k n, nodes.contains n = false → iterateGrounded nodes edges k n = .undecided
  | 0, _, _ => rfl
  | _ + 1, n, h => by simp only [iterateGrounded, stepGrounded, h, Bool.not_false, ↓reduceIte]

private theorem stepGrounded_ext (nodes : List String) (edges : List AttackEdge)
    (f g : String → GroundedLabel)
    (heq : ∀ x, f x = g x) :
    ∀ n, stepGrounded nodes edges f n = stepGrounded nodes edges g n := by
  intro n
  have hfun : f = g := funext heq
  rw [hfun]

private theorem iterateGrounded_fixpoint_persists (nodes : List String) (edges : List AttackEdge)
    {k : Nat} (hfix : ∀ x, iterateGrounded nodes edges (k + 1) x = iterateGrounded nodes edges k x) :
    ∀ d x, iterateGrounded nodes edges (k + d) x = iterateGrounded nodes edges k x
  | 0, _ => rfl
  | d + 1, x => by
    change stepGrounded nodes edges (iterateGrounded nodes edges (k + d)) x =
      iterateGrounded nodes edges k x
    rw [stepGrounded_ext nodes edges _ (iterateGrounded nodes edges k)
      (iterateGrounded_fixpoint_persists nodes edges hfix d)]
    exact hfix x

private theorem filter_length_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.filter_cons]
    cases hp : p a with
    | false =>
      cases hq : q a <;> simp <;> omega
    | true =>
      have hq : q a = true := h a List.mem_cons_self hp
      simp [hq]
      omega

private theorem filter_length_lt_of_imp_strict {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true)
    (x0 : α) (hx0 : x0 ∈ l) (hp0 : p x0 = false) (hq0 : q x0 = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => cases hx0
  | cons a t ih =>
    simp only [List.filter_cons]
    cases List.mem_cons.mp hx0 with
    | inl heq =>
      subst heq
      simp only [hp0, hq0, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hle := filter_length_le_of_imp t p q (fun y hy => h y (List.mem_cons_of_mem _ hy))
      omega
    | inr hmem =>
      have hlt := ih (fun y hy => h y (List.mem_cons_of_mem a hy)) hmem
      cases hp : p a with
      | false =>
        cases hq : q a <;> simp <;> omega
      | true =>
        have hq : q a = true := h a List.mem_cons_self hp
        simp [hq]
        omega

private theorem grounded_reaches_fixpoint_within (nodes : List String) (edges : List AttackEdge) :
    ∀ k, (∀ j < k, ¬ (∀ x, iterateGrounded nodes edges (j + 1) x = iterateGrounded nodes edges j x)) →
      (nodes.eraseDups.filter (fun x => iterateGrounded nodes edges k x == .undecided)).length + k ≤
        nodes.eraseDups.length := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.add_zero]
    exact List.length_filter_le _ _
  | succ m ih =>
    intro hno
    have ihm := ih (fun j hj => hno j (Nat.lt_succ_of_lt hj))
    have hnotFixM := hno m (Nat.lt_succ_self m)
    have hlt :
        (nodes.eraseDups.filter (fun x => iterateGrounded nodes edges (m + 1) x == .undecided)).length <
        (nodes.eraseDups.filter (fun x => iterateGrounded nodes edges m x == .undecided)).length := by
      have himp : ∀ x ∈ nodes.eraseDups,
          (iterateGrounded nodes edges (m + 1) x == .undecided) = true →
          (iterateGrounded nodes edges m x == .undecided) = true := by
        intro x _ h1
        simp only [beq_iff_eq] at h1 ⊢
        have hle := iterateGrounded_mono nodes edges m x
        rw [h1] at hle
        cases h0 : iterateGrounded nodes edges m x <;> simp [h0, GroundedLabel.le] at hle ⊢
      by_cases hex : ∃ x ∈ nodes.eraseDups,
          iterateGrounded nodes edges (m + 1) x ≠ iterateGrounded nodes edges m x
      · rcases hex with ⟨x0, hx0, hne⟩
        have hle0 := iterateGrounded_mono nodes edges m x0
        have h0u : iterateGrounded nodes edges m x0 = .undecided := by
          cases hcur : iterateGrounded nodes edges m x0 with
          | undecided => rfl
          | accepted =>
            rw [hcur] at hle0
            have h1 := groundedLabel_le_accepted hle0 rfl
            exact absurd (h1.trans hcur.symm) hne
          | defeated =>
            rw [hcur] at hle0
            have h1 := groundedLabel_le_defeated hle0 rfl
            exact absurd (h1.trans hcur.symm) hne
        have h1nu : (iterateGrounded nodes edges (m + 1) x0 == .undecided) = false := by
          cases h1 : iterateGrounded nodes edges (m + 1) x0 with
          | undecided => exact absurd (h1.trans h0u.symm) hne
          | accepted => rfl
          | defeated => rfl
        have h0t : (iterateGrounded nodes edges m x0 == .undecided) = true := by simp [h0u]
        exact filter_length_lt_of_imp_strict nodes.eraseDups _ _ himp x0 hx0 h1nu h0t
      · exfalso
        apply hnotFixM
        intro x
        by_cases hmem : nodes.contains x = true
        · have hxIn : x ∈ nodes.eraseDups := by
            have hxN : x ∈ nodes := List.contains_iff_mem.mp hmem
            exact List.mem_eraseDups.mpr hxN
          exact Classical.byContradiction (fun hne => hex ⟨x, hxIn, hne⟩)
        · have hfalse : nodes.contains x = false := by
            cases h : nodes.contains x <;> simp_all
          rw [iterateGrounded_outside nodes edges (m + 1) x hfalse,
              iterateGrounded_outside nodes edges m x hfalse]
    omega

private theorem iterateGrounded_fixpoint_at_uniqLength (nodes : List String) (edges : List AttackEdge) :
    ∀ x, stepGrounded nodes edges (iterateGrounded nodes edges (nodes.eraseDups.length + 1)) x =
      iterateGrounded nodes edges (nodes.eraseDups.length + 1) x := by
  have hex : ∃ k ≤ nodes.eraseDups.length,
      ∀ x, iterateGrounded nodes edges (k + 1) x = iterateGrounded nodes edges k x := by
    apply Classical.byContradiction
    intro hnone
    have hno : ∀ j < nodes.eraseDups.length + 1,
        ¬ (∀ x, iterateGrounded nodes edges (j + 1) x = iterateGrounded nodes edges j x) := by
      intro j hj hfix
      exact hnone ⟨j, Nat.lt_succ_iff.mp hj, hfix⟩
    have hbound := grounded_reaches_fixpoint_within nodes edges (nodes.eraseDups.length + 1) hno
    omega
  rcases hex with ⟨k, hk, hfix⟩
  intro x
  have h1 := iterateGrounded_fixpoint_persists nodes edges hfix (nodes.eraseDups.length + 1 - k) x
  have h2 := iterateGrounded_fixpoint_persists nodes edges hfix (nodes.eraseDups.length + 2 - k) x
  have he1 : k + (nodes.eraseDups.length + 1 - k) = nodes.eraseDups.length + 1 := by omega
  have he2 : k + (nodes.eraseDups.length + 2 - k) = nodes.eraseDups.length + 2 := by omega
  rw [he1] at h1
  rw [he2] at h2
  change iterateGrounded nodes edges (nodes.eraseDups.length + 2) x =
    iterateGrounded nodes edges (nodes.eraseDups.length + 1) x
  rw [h2, h1]

private theorem lookupGroundedTable_map {l : List String} (f : String → GroundedLabel) (n : String) :
    lookupGroundedTable (l.map (fun x => (x, f x))) n =
      if l.contains n then f n else .undecided := by
  induction l with
  | nil => simp [lookupGroundedTable]
  | cons a t ih =>
    unfold lookupGroundedTable at ih ⊢
    simp only [List.map_cons, List.find?_cons, List.contains_cons]
    by_cases h : (a == n) = true
    · have ha : a = n := beq_iff_eq.mp h
      subst ha
      simp
    · have hf : (a == n) = false := by cases hc : (a == n) <;> simp_all
      have hnb : (n == a) = false := by
        cases hna : (n == a) with
        | false => rfl
        | true =>
          have hEq := beq_iff_eq.mp hna
          subst hEq
          simp at hf
      simp only [hf, hnb, Bool.false_or]
      exact ih

private theorem stepGroundedTable_lookup_eq (nodes : List String) (edges : List AttackEdge)
    (tbl : List (String × GroundedLabel)) (n : String) :
    lookupGroundedTable (stepGroundedTable nodes.eraseDups (validAttackEdges nodes edges) tbl) n =
      stepGrounded nodes edges (lookupGroundedTable tbl) n := by
  unfold stepGroundedTable
  rw [lookupGroundedTable_map]
  unfold stepGrounded
  have hmem : nodes.eraseDups.contains n = nodes.contains n := by
    cases h : nodes.contains n with
    | true =>
      have hn : n ∈ nodes := List.contains_iff_mem.mp h
      exact List.contains_iff_mem.mpr (List.mem_eraseDups.mpr hn)
    | false =>
      cases h2 : nodes.eraseDups.contains n with
      | false => rfl
      | true =>
        have hn : n ∈ nodes := List.mem_eraseDups.mp (List.contains_iff_mem.mp h2)
        have ht : nodes.contains n = true := List.contains_iff_mem.mpr hn
        rw [h] at ht
        cases ht
  rw [hmem]
  cases nodes.contains n <;> simp

private theorem iterateGroundedTable_eq_iterate (nodes : List String) (edges : List AttackEdge) :
    ∀ k j tbl,
      (∀ x, lookupGroundedTable tbl x = iterateGrounded nodes edges j x) →
      ∀ x, lookupGroundedTable
          (iterateGroundedTable nodes.eraseDups (validAttackEdges nodes edges) k tbl) x =
        iterateGrounded nodes edges (j + k) x
  | 0, j, tbl, htbl, x => by
    simp [iterateGroundedTable, htbl x]
  | k + 1, j, tbl, htbl, x => by
    unfold iterateGroundedTable
    let next := stepGroundedTable nodes.eraseDups (validAttackEdges nodes edges) tbl
    change lookupGroundedTable (if next == tbl then tbl else iterateGroundedTable nodes.eraseDups (validAttackEdges nodes edges) k next) x =
      iterateGrounded nodes edges (j + (k + 1)) x
    have hnext : ∀ y, lookupGroundedTable next y = iterateGrounded nodes edges (j + 1) y := by
      intro y
      rw [stepGroundedTable_lookup_eq]
      exact stepGrounded_ext nodes edges _ _ htbl y
    by_cases heq : (next == tbl) = true
    · simp only [heq, ↓reduceIte]
      have htblEq : next = tbl := beq_iff_eq.mp heq
      have hfix : ∀ y, iterateGrounded nodes edges (j + 1) y = iterateGrounded nodes edges j y := by
        intro y
        rw [← hnext y, htblEq, htbl y]
      rw [htbl x, iterateGrounded_fixpoint_persists nodes edges hfix (k + 1) x]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      have hrec := iterateGroundedTable_eq_iterate nodes edges k (j + 1) next hnext x
      have hadd : j + 1 + k = j + (k + 1) := by omega
      rw [← hadd]
      exact hrec

/-- Exact semantic equivalence between the fast memoized polynomial engine
    `computeGrounded` and mathematical fixed-point iteration `iterateGrounded` (B4). -/
theorem computeGrounded_eq_iterateGrounded (nodes : List String) (edges : List AttackEdge)
    (n : String) :
    computeGrounded nodes edges n = iterateGrounded nodes edges (nodes.eraseDups.length + 1) n := by
  unfold computeGrounded computeGroundedTable
  have hinit : ∀ x, lookupGroundedTable (nodes.eraseDups.map (fun y => (y, GroundedLabel.undecided))) x =
      iterateGrounded nodes edges 0 x := by
    intro x
    rw [lookupGroundedTable_map]
    simp [iterateGrounded]
  have h := iterateGroundedTable_eq_iterate nodes edges (nodes.eraseDups.length + 1) 0 _ hinit n
  simpa using h

/-- **B4 Universal Fixpoint Theorem**: For ANY finite argumentation graph `(nodes, edges)`,
    `computeGrounded nodes edges` is an exact fixpoint of `stepGrounded nodes edges`! -/
theorem stepGrounded_computeGrounded_fixpoint (nodes : List String) (edges : List AttackEdge)
    (n : String) :
    stepGrounded nodes edges (computeGrounded nodes edges) n = computeGrounded nodes edges n := by
  rw [stepGrounded_ext nodes edges _ _ (computeGrounded_eq_iterateGrounded nodes edges)]
  rw [computeGrounded_eq_iterateGrounded]
  exact iterateGrounded_fixpoint_at_uniqLength nodes edges n

theorem grounded_reinstatement_chain :
    let nodes := ["A", "B", "C"]
    let edges := [⟨"A", "B"⟩, ⟨"B", "C"⟩]
    let g := computeGrounded nodes edges
    g "A" = .accepted ∧ g "B" = .defeated ∧ g "C" = .accepted := by
  decide

theorem grounded_even_cycle_stays_undecided :
    let nodes := ["A", "B"]
    let edges := [⟨"A", "B"⟩, ⟨"B", "A"⟩]
    let g := computeGrounded nodes edges
    g "A" = .undecided ∧ g "B" = .undecided := by
  decide

theorem grounded_odd_cycle_stays_undecided :
    let nodes := ["A", "B", "C"]
    let edges := [⟨"A", "B"⟩, ⟨"B", "C"⟩, ⟨"C", "A"⟩]
    let g := computeGrounded nodes edges
    g "A" = .undecided ∧ g "B" = .undecided ∧ g "C" = .undecided := by
  decide

/-- **B7 Regression**: Unregistered attackers outside `nodes` are ignored by
    `validAttackEdges` and NEVER block acceptance of registered arguments! -/
theorem b7_unregistered_attacker_ignored :
    let g := computeGrounded ["A"] [⟨"B", "A"⟩]
    g "A" = .accepted ∧ g "B" = .undecided := by
  decide

/-- **B4 Performance & Scale Regression**: 50-node chain and 20-node directed cycle
    resolve deterministically via the memoized table engine. -/
def makeChainNodes (n : Nat) : List String :=
  (List.range n).map (fun i => s!"N{i}")

def makeChainEdges (n : Nat) : List AttackEdge :=
  (List.range (n - 1)).map (fun i => ⟨s!"N{i}", s!"N{i + 1}"⟩)

def makeCycleEdges (n : Nat) : List AttackEdge :=
  (List.range n).map (fun i => ⟨s!"N{i}", s!"N{(i + 1) % n}"⟩)

theorem b4_fifty_node_chain_and_twenty_node_cycle_grounded :
    let gChain := computeGrounded (makeChainNodes 50) (makeChainEdges 50)
    let gCycle := computeGrounded (makeChainNodes 20) (makeCycleEdges 20)
    gChain "N0" = .accepted ∧
    gChain "N1" = .defeated ∧
    gChain "N48" = .accepted ∧
    gChain "N49" = .defeated ∧
    gCycle "N0" = .undecided ∧
    gCycle "N19" = .undecided := by
  decide

/-! ### 3. Strongly-Typed ECHR Three-Stage Interference Test & *Merabishvili* Art. 18 (B1 & B2) -/

/-- Exact set of ECHR / Protocol limitation clauses governed by the closed-list
    three-stage interference test ("prescribed by law" + closed legitimate aims +
    "necessary in a democratic society") (B2).
    Absolute rights (Art. 3), empty article codes, Art. 9 § 1 *forum internum*,
    P1 Art. 1 (general interest / fair balance), and P4 Art. 2 § 4 (particular-area
    public interest) are structurally excluded at the type level! -/
inductive QualifiedClause where
  | art8_2
  | art9_2_forumExternum
  | art10_2
  | art11_2
  | p4Art2_3
  deriving DecidableEq, Repr

def QualifiedClause.code : QualifiedClause → String
  | .art8_2              => "Art.8§2"
  | .art9_2_forumExternum => "Art.9§2(forum_externum)"
  | .art10_2             => "Art.10§2"
  | .art11_2             => "Art.11§2"
  | .p4Art2_3            => "P4-Art.2§3"

/-- Verbatim union of closed-list legitimate aims across Arts. 8 § 2, 9 § 2,
    10 § 2, 11 § 2, and P4 Art. 2 § 3 (`convention_eng.txt`) (B2). -/
inductive CoreLegitimateAim where
  | nationalSecurity
  | territorialIntegrity
  | publicSafety
  | economicWellBeingOfTheCountry
  | preventionOfDisorderOrCrime
  | preventionOfCrime
  | maintenanceOfOrdrePublic
  | protectionOfHealthOrMorals
  | protectionOfPublicOrder
  | protectionOfReputationOrRightsOfOthers
  | preventingDisclosureOfConfidentialInformation
  | maintainingAuthorityAndImpartialityOfJudiciary
  | protectionOfRightsAndFreedomsOfOthers
  | otherUnlistedAim
  deriving DecidableEq, Repr

/-- Exact closed-list membership computed from the treaty text of each `QualifiedClause` (B2).
    Notably:
    - Art. 9 § 2 EXCLUDES `nationalSecurity` (*Nolan and K. v. Russia* § 73).
    - `economicWellBeingOfTheCountry` appears ONLY in Art. 8 § 2.
    - `territorialIntegrity`, `preventingDisclosureOfConfidentialInformation`, and
      `maintainingAuthorityAndImpartialityOfJudiciary` appear ONLY in Art. 10 § 2.
    - P4 Art. 2 § 3 lists `maintenanceOfOrdrePublic` and `preventionOfCrime` separately
      (NOT `preventionOfDisorderOrCrime`). -/
def CoreLegitimateAim.allowedFor (clause : QualifiedClause) (aim : CoreLegitimateAim) : Bool :=
  match clause, aim with
  | .art8_2, .nationalSecurity
  | .art8_2, .publicSafety
  | .art8_2, .economicWellBeingOfTheCountry
  | .art8_2, .preventionOfDisorderOrCrime
  | .art8_2, .preventionOfCrime
  | .art8_2, .protectionOfHealthOrMorals
  | .art8_2, .protectionOfRightsAndFreedomsOfOthers => true
  | .art9_2_forumExternum, .publicSafety
  | .art9_2_forumExternum, .protectionOfPublicOrder
  | .art9_2_forumExternum, .protectionOfHealthOrMorals
  | .art9_2_forumExternum, .protectionOfRightsAndFreedomsOfOthers => true
  | .art10_2, .nationalSecurity
  | .art10_2, .territorialIntegrity
  | .art10_2, .publicSafety
  | .art10_2, .preventionOfDisorderOrCrime
  | .art10_2, .preventionOfCrime
  | .art10_2, .protectionOfHealthOrMorals
  | .art10_2, .protectionOfReputationOrRightsOfOthers
  | .art10_2, .preventingDisclosureOfConfidentialInformation
  | .art10_2, .maintainingAuthorityAndImpartialityOfJudiciary => true
  | .art11_2, .nationalSecurity
  | .art11_2, .publicSafety
  | .art11_2, .preventionOfDisorderOrCrime
  | .art11_2, .preventionOfCrime
  | .art11_2, .protectionOfHealthOrMorals
  | .art11_2, .protectionOfRightsAndFreedomsOfOthers => true
  | .p4Art2_3, .nationalSecurity
  | .p4Art2_3, .publicSafety
  | .p4Art2_3, .maintenanceOfOrdrePublic
  | .p4Art2_3, .preventionOfCrime
  | .p4Art2_3, .protectionOfHealthOrMorals
  | .p4Art2_3, .protectionOfRightsAndFreedomsOfOthers => true
  | _, _ => false

/-- Invoked aim distinguishing a specified aim from an unrecorded/unknown aim (B2). -/
inductive CoreInvokedAim where
  | specified (aim : CoreLegitimateAim)
  | unknownAim
  deriving DecidableEq, Repr

/-- *Merabishvili v. Georgia* [GC] §§ 303–305, 318 Art. 18 purpose profile (B1):
    explicitly separates single-purpose ulterior restriction, plurality of purposes
    with prescribed aim predominant (NO Art. 18 violation), plurality with ulterior
    purpose predominant (Art. 18 violation), contested predominance (open texture),
    and missing factual record (safe default!). -/
inductive CoreArt18Profile where
  | noUlteriorPurpose
  | solelyUlteriorPurpose
  | pluralityLegitimatePredominant
  | pluralityUlteriorPredominant
  | pluralityPredominanceContested
  | ulteriorPurposeFactUnknown
  deriving DecidableEq, Repr

/-- True if the Art. 18 profile asserts that a restriction was applied with at least
    some ulterior purpose present (used to detect contradiction with `interference = .no`). -/
def CoreArt18Profile.assertsRestrictionWithUlteriorPurpose : CoreArt18Profile → Bool
  | .solelyUlteriorPurpose
  | .pluralityLegitimatePredominant
  | .pluralityUlteriorPredominant
  | .pluralityPredominanceContested => true
  | .noUlteriorPurpose | .ulteriorPurposeFactUnknown => false

/-- Evaluate Art. 18 *Merabishvili* purpose predominance for a qualified-right restriction (B1). -/
def evalCoreArt18 (clause : QualifiedClause) (prof : CoreArt18Profile) : Verdict :=
  match prof with
  | .noUlteriorPurpose => Verdict.mkSat
  | .pluralityLegitimatePredominant =>
    -- *Merabishvili* [GC] §§ 305, 318: when a legitimate aim coexists with an ulterior
    -- purpose and the legitimate aim is predominant, Art. 18 is NOT violated.
    Verdict.mkSat
  | .solelyUlteriorPurpose =>
    Verdict.mkViol s!"{clause.code}+Art18:solely_ulterior_purpose_restriction"
  | .pluralityUlteriorPredominant =>
    Verdict.mkViol s!"{clause.code}+Art18:predominant_ulterior_purpose_restriction"
  | .pluralityPredominanceContested =>
    Verdict.mkOpenTexture .ulteriorPurposeProofArt18
  | .ulteriorPurposeFactUnknown =>
    Verdict.mkMissing s!"{clause.code}+Art18:ulterior_purpose_fact"

/-- Canonical, strongly-typed three-stage interference input (B1 & B2).
    Defaults `art18Profile` safely to `.ulteriorPurposeFactUnknown` so an unexamined
    Art. 18 question is NEVER silently treated as negative. -/
structure TypedThreeStageInput where
  clause                      : QualifiedClause
  interference                : TriBool
  domesticLegalBasis          : TriBool
  lawAccessibleAndForeseeable : TriBool
  invokedAim                  : CoreInvokedAim
  aimFactuallyGenuine         : TriBool
  pressingSocialNeed          : TriBool
  proportionateMeasure        : TriBool
  art18Profile                : CoreArt18Profile := .ulteriorPurposeFactUnknown
  deriving DecidableEq, Repr

/-- Canonical strongly-typed Strasbourg three-stage evaluator (B1 & B2):
    - Enforces clause scope at the type level (`QualifiedClause`).
    - Rejects contradictory `interference = .no` combined with an asserted Art. 18
      ulterior-purpose restriction as `.undet (.missingFact ...)`.
    - Computes closed-list membership strictly via `CoreLegitimateAim.allowedFor`.
    - Evaluates Art. 18 using *Merabishvili* single vs plurality predominance. -/
def evalTypedThreeStageInterference (inp : TypedThreeStageInput) : Verdict :=
  let code := inp.clause.code
  match inp.interference with
  | .no =>
    if inp.art18Profile.assertsRestrictionWithUlteriorPurpose then
      Verdict.mkMissing s!"{code}:inconsistent_art18_ulterior_purpose_without_interference"
    else
      Verdict.mkSat
  | .unknown =>
    Verdict.mkMissing s!"{code}:interference_fact"
  | .yes =>
    let vLawBasis :=
      Verdict.requireFact inp.domesticLegalBasis
        s!"{code}:no_domestic_legal_basis"
        s!"{code}:domestic_legal_basis_fact"
    let vLawQuality :=
      Verdict.requireEvaluative inp.lawAccessibleAndForeseeable
        s!"{code}:law_lacks_quality_foreseeability"
        .qualityOfLawForeseeability
    let vAimClosedList :=
      match inp.invokedAim with
      | .unknownAim => Verdict.mkMissing s!"{code}:invoked_aim_fact"
      | .specified aim =>
        if aim.allowedFor inp.clause then Verdict.mkSat
        else Verdict.mkViol s!"{code}:aim_outside_exhaustive_list"
    let vAimGenuine :=
      Verdict.requireFact inp.aimFactuallyGenuine
        s!"{code}:aim_not_genuine"
        s!"{code}:aim_genuineness_fact"
    let vNeed :=
      Verdict.requireEvaluative inp.pressingSocialNeed
        s!"{code}:no_pressing_social_need"
        .necessaryInDemocraticSociety
    let vProp :=
      Verdict.requireEvaluative inp.proportionateMeasure
        s!"{code}:disproportionate_interference"
        .proportionalityStrictoSensu
    let vArt18 := evalCoreArt18 inp.clause inp.art18Profile
    Verdict.allOf [vLawBasis, vLawQuality, vAimClosedList, vAimGenuine, vNeed, vProp, vArt18]

/-! ### 4. Low-Level Internal Three-Stage Combinator (Called by Pre-Validated Per-Article Modules M8/M9) -/

/-- Low-level combinator input used internally by per-article reasoning modules (M8, M9)
    that perform their own article-scope validation, closed-list computation, and
    *Merabishvili* Art. 18 predominance evaluation before delegating here.
    External callers MUST prefer `TypedThreeStageInput` / `evalTypedThreeStageInterference`. -/
structure ThreeStageInput where
  articleCode                 : String
  interference                : TriBool
  domesticLegalBasis          : TriBool
  lawAccessibleAndForeseeable : TriBool
  aimInArticleClosedList      : Bool
  aimFactuallyGenuine         : TriBool
  pressingSocialNeed          : TriBool
  proportionateMeasure        : TriBool
  /-- Pre-evaluated *Merabishvili* predominant ulterior-purpose result (default `.unknown`
      so unexamined Art. 18 questions are never silently assumed negative, B1). -/
  ulteriorPurposeArt18        : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Low-level internal three-stage combinator called by pre-validated per-article
    evaluators (M8/M9). For self-validating public evaluation, use
    `evalTypedThreeStageInterference`. -/
def evalThreeStageInterference (inp : ThreeStageInput) : Verdict :=
  match inp.interference with
  | .no => Verdict.mkSat
  | .unknown => Verdict.mkMissing s!"{inp.articleCode}:interference_fact"
  | .yes =>
    let vLawBasis :=
      Verdict.requireFact inp.domesticLegalBasis
        s!"{inp.articleCode}:no_domestic_legal_basis"
        s!"{inp.articleCode}:domestic_legal_basis_fact"
    let vLawQuality :=
      Verdict.requireEvaluative inp.lawAccessibleAndForeseeable
        s!"{inp.articleCode}:law_lacks_quality_foreseeability"
        .qualityOfLawForeseeability
    let vAimClosedList :=
      if inp.aimInArticleClosedList then Verdict.mkSat
      else Verdict.mkViol s!"{inp.articleCode}:aim_outside_exhaustive_list"
    let vAimGenuine :=
      Verdict.requireFact inp.aimFactuallyGenuine
        s!"{inp.articleCode}:aim_not_genuine"
        s!"{inp.articleCode}:aim_genuineness_fact"
    let vNeed :=
      Verdict.requireEvaluative inp.pressingSocialNeed
        s!"{inp.articleCode}:no_pressing_social_need"
        .necessaryInDemocraticSociety
    let vProp :=
      Verdict.requireEvaluative inp.proportionateMeasure
        s!"{inp.articleCode}:disproportionate_interference"
        .proportionalityStrictoSensu
    let vArt18 :=
      match inp.ulteriorPurposeArt18 with
      | .no => Verdict.mkSat
      | .yes => Verdict.mkViol s!"{inp.articleCode}+Art18:predominant_ulterior_purpose_restriction"
      | .unknown => Verdict.mkOpenTexture .ulteriorPurposeProofArt18
    Verdict.allOf [vLawBasis, vLawQuality, vAimClosedList, vAimGenuine, vNeed, vProp, vArt18]

/-! ### Verified Three-Stage & *Merabishvili* Art. 18 Theorems (B1 & B2) -/

/-- B1 (*Merabishvili* [GC] §§ 305, 318): A non-predominant ulterior purpose
    alongside a predominant prescribed legitimate aim does NOT violate Art. 18! -/
theorem typedThreeStage_merabishvili_legitimate_predominant_sat (inp : TypedThreeStageInput)
    (hi : inp.interference = .yes)
    (hl1 : inp.domesticLegalBasis = .yes)
    (hl2 : inp.lawAccessibleAndForeseeable = .yes)
    (aim : CoreLegitimateAim)
    (haim : inp.invokedAim = .specified aim)
    (hallow : aim.allowedFor inp.clause = true)
    (hgen : inp.aimFactuallyGenuine = .yes)
    (hneed : inp.pressingSocialNeed = .yes)
    (hprop : inp.proportionateMeasure = .yes)
    (h18 : inp.art18Profile = .pluralityLegitimatePredominant) :
    (evalTypedThreeStageInterference inp).status = .sat := by
  simp [evalTypedThreeStageInterference, evalCoreArt18, hi, hl1, hl2, haim, hallow,
        hgen, hneed, hprop, h18, Verdict.requireFact, Verdict.requireEvaluative,
        Verdict.allOf, Verdict.and, Verdict.mkSat, StatusTag.and]

private theorem statusTag_and_viol_right_core {a : StatusTag} (ha : a ≠ .conf) :
    StatusTag.and a .viol = .viol := by
  cases a <;> simp [StatusTag.and] at ha ⊢

private theorem requireFact_ne_conf_core (tb : TriBool) (vc ml : String) :
    (Verdict.requireFact tb vc ml).status ≠ .conf := by
  cases tb <;> simp [Verdict.requireFact, Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]

private theorem requireEvaluative_ne_conf_core (tb : TriBool) (vc : String) (r : OpenTextureReason) :
    (Verdict.requireEvaluative tb vc r).status ≠ .conf := by
  cases tb <;> simp [Verdict.requireEvaluative, Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]

private theorem statusTag_and_ne_conf_core {a b : StatusTag} (ha : a ≠ .conf) (hb : b ≠ .conf) :
    StatusTag.and a b ≠ .conf := by
  cases a <;> cases b <;> simp [StatusTag.and] at ha hb ⊢

/-- B1 (*Merabishvili* [GC] §§ 303–305): Both a solely ulterior purpose and a
    predominant ulterior purpose in a plurality always violate Art. 18. -/
theorem typedThreeStage_predominant_or_sole_ulterior_violates (inp : TypedThreeStageInput)
    (hi : inp.interference = .yes)
    (h18 : inp.art18Profile = .solelyUlteriorPurpose ∨
           inp.art18Profile = .pluralityUlteriorPredominant) :
    (evalTypedThreeStageInterference inp).status = .viol := by
  have hv18 : (evalCoreArt18 inp.clause inp.art18Profile).status = .viol := by
    rcases h18 with h18 | h18 <;> simp [evalCoreArt18, h18, Verdict.mkViol]
  have hncAim : (match inp.invokedAim with
      | .unknownAim => Verdict.mkMissing s!"{inp.clause.code}:invoked_aim_fact"
      | .specified aim =>
        if aim.allowedFor inp.clause then Verdict.mkSat
        else Verdict.mkViol s!"{inp.clause.code}:aim_outside_exhaustive_list").status ≠ .conf := by
    cases inp.invokedAim with
    | unknownAim => simp [Verdict.mkMissing, Verdict.mkUndet]
    | specified aim =>
      dsimp only
      cases aim.allowedFor inp.clause <;> simp [Verdict.mkSat, Verdict.mkViol]
  unfold evalTypedThreeStageInterference
  simp only [hi, Verdict.allOf, verdict_and_status, hv18]
  rw [statusTag_and_viol_right_core (requireEvaluative_ne_conf_core _ _ _)]
  rw [statusTag_and_viol_right_core (requireEvaluative_ne_conf_core _ _ _)]
  rw [statusTag_and_viol_right_core (requireFact_ne_conf_core _ _ _)]
  rw [statusTag_and_viol_right_core hncAim]
  rw [statusTag_and_viol_right_core (requireEvaluative_ne_conf_core _ _ _)]
  exact statusTag_and_viol_right_core (requireFact_ne_conf_core _ _ _)

/-- B1 & B2 Regression:
    1. Art. 9 § 2 rejects `nationalSecurity` (*Nolan and K.* § 73), whereas Art. 8 § 2 accepts it.
    2. Unknown aim yields `.undet` (`missingFact`).
    3. Contradictory `interference = .no` with an asserted Art. 18 ulterior purpose yields `.undet` (NOT `.sat`).
    4. Default `art18Profile` is `.ulteriorPurposeFactUnknown` (yields `.undet`, NOT `.sat`).
    5. Contested predominance yields `.undet` (`openTexture`). -/
theorem b1_b2_typed_threeStage_doctrinal_guards :
    let validArt8 : TypedThreeStageInput := {
      clause := .art8_2
      interference := .yes
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .specified .nationalSecurity
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateMeasure := .yes
      art18Profile := .noUlteriorPurpose
    }
    (evalTypedThreeStageInterference validArt8).status = .sat ∧
    (evalTypedThreeStageInterference { validArt8 with clause := .art9_2_forumExternum }).status = .viol ∧
    (evalTypedThreeStageInterference { validArt8 with invokedAim := .unknownAim }).status = .undet ∧
    (evalTypedThreeStageInterference { validArt8 with
      interference := .no, art18Profile := .pluralityUlteriorPredominant }).status = .undet ∧
    (evalTypedThreeStageInterference { validArt8 with
      art18Profile := .pluralityLegitimatePredominant }).status = .sat ∧
    (evalTypedThreeStageInterference { validArt8 with
      art18Profile := .pluralityPredominanceContested }).hasOpenTexture = true ∧
    (evalTypedThreeStageInterference { validArt8 with
      clause := .p4Art2_3, invokedAim := .specified .preventionOfDisorderOrCrime }).status = .viol ∧
    (evalTypedThreeStageInterference { validArt8 with
      clause := .p4Art2_3, invokedAim := .specified .preventionOfCrime }).status = .sat ∧
    (evalTypedThreeStageInterference { validArt8 with
      clause := .art8_2, invokedAim := .specified .preventionOfCrime }).status = .sat ∧
    (evalTypedThreeStageInterference { validArt8 with
      clause := .art10_2, invokedAim := .specified .preventionOfCrime }).status = .sat ∧
    (evalTypedThreeStageInterference { validArt8 with
      clause := .art11_2, invokedAim := .specified .preventionOfCrime }).status = .sat ∧
    (evalTypedThreeStageInterference { validArt8 with
      clause := .art9_2_forumExternum, invokedAim := .specified .preventionOfCrime }).status = .viol ∧
    (evalTypedThreeStageInterference {
      clause := .art8_2, interference := .yes, domesticLegalBasis := .yes,
      lawAccessibleAndForeseeable := .yes, invokedAim := .specified .nationalSecurity,
      aimFactuallyGenuine := .yes, pressingSocialNeed := .yes, proportionateMeasure := .yes
    }).status = .undet := by
  decide

theorem threeStage_no_interference_is_sat (inp : ThreeStageInput)
    (h : inp.interference = .no) :
    (evalThreeStageInterference inp).status = .sat := by
  simp [evalThreeStageInterference, h, Verdict.mkSat]

theorem threeStage_unknown_interference_is_missingFact (inp : ThreeStageInput)
    (h : inp.interference = .unknown) :
    (evalThreeStageInterference inp).status = .undet ∧
    (evalThreeStageInterference inp).hasMissingFact = true := by
  simp [evalThreeStageInterference, h, Verdict.mkMissing, Verdict.mkUndet, Verdict.hasMissingFact]

theorem threeStage_no_legal_basis_always_violates (inp : ThreeStageInput)
    (hi : inp.interference = .yes) (hl : inp.domesticLegalBasis = .no) :
    (evalThreeStageInterference inp).status = .viol := by
  simp only [evalThreeStageInterference, hi, hl]
  cases inp.lawAccessibleAndForeseeable <;>
  cases inp.aimInArticleClosedList <;>
  cases inp.aimFactuallyGenuine <;>
  cases inp.pressingSocialNeed <;>
  cases inp.proportionateMeasure <;>
  cases inp.ulteriorPurposeArt18 <;>
  rfl

theorem threeStage_aim_outside_closed_list_always_violates (inp : ThreeStageInput)
    (hi : inp.interference = .yes) (ha : inp.aimInArticleClosedList = false) :
    (evalThreeStageInterference inp).status = .viol := by
  simp only [evalThreeStageInterference, hi, ha]
  cases inp.domesticLegalBasis <;>
  cases inp.lawAccessibleAndForeseeable <;>
  cases inp.aimFactuallyGenuine <;>
  cases inp.pressingSocialNeed <;>
  cases inp.proportionateMeasure <;>
  cases inp.ulteriorPurposeArt18 <;>
  rfl

theorem threeStage_predominant_ulterior_purpose_art18_violates (inp : ThreeStageInput)
    (hi : inp.interference = .yes) (h18 : inp.ulteriorPurposeArt18 = .yes) :
    (evalThreeStageInterference inp).status = .viol := by
  simp only [evalThreeStageInterference, hi, h18]
  cases inp.domesticLegalBasis <;>
  cases inp.lawAccessibleAndForeseeable <;>
  cases inp.aimInArticleClosedList <;>
  cases inp.aimFactuallyGenuine <;>
  cases inp.pressingSocialNeed <;>
  cases inp.proportionateMeasure <;>
  rfl

theorem threeStage_unknown_proportionality_yields_openTexture (inp : ThreeStageInput)
    (hi : inp.interference = .yes)
    (hl1 : inp.domesticLegalBasis = .yes)
    (hl2 : inp.lawAccessibleAndForeseeable = .yes)
    (ha1 : inp.aimInArticleClosedList = true)
    (ha2 : inp.aimFactuallyGenuine = .yes)
    (hn : inp.pressingSocialNeed = .yes)
    (hp : inp.proportionateMeasure = .unknown)
    (h18 : inp.ulteriorPurposeArt18 = .no) :
    (evalThreeStageInterference inp).status = .undet ∧
    (evalThreeStageInterference inp).hasOpenTexture = true := by
  simp [evalThreeStageInterference, hi, hl1, hl2, ha1, ha2, hn, hp, h18,
    Verdict.requireFact, Verdict.requireEvaluative, Verdict.allOf, Verdict.and,
    Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.hasOpenTexture,
    StatusTag.and]

end Echr.Core.Defeasible

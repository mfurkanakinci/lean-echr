/-
  Echr/Core/AxisDecisiveness.lean
  Exact per-axis single-flip decisiveness quantification over 4-axis (`2^4 = 16`)
  doctrinal reading cubes (Lean 4, zero Mathlib, zero sorry, zero custom axioms).

  Given any evaluator `f : Reading4 → α` over a 4-axis binary reading space,
  `axisDecisiveCount f ax` counts how many of the 16 reading coordinates change
  outcome when ONLY axis `ax` is flipped (`0..16`, always even because decisive
  coordinates come in exact involution pairs `{r, flipAxis4 ax r}`).
-/

namespace Echr.Core.AxisDecisiveness

/-- Canonical 4-axis binary reading coordinate `(a0, a1, a2, a3)`. -/
abbrev Reading4 := Bool × Bool × Bool × Bool

/-- Identifier for one of the four binary interpretive axes in a 16-reading cube. -/
inductive Axis4 where
  | a0
  | a1
  | a2
  | a3
  deriving DecidableEq, Repr

/-- Lexicographically ordered list of all 16 coordinates (`0000` .. `1111`),
    matching `atlas_16.json` point indices `0..15`. -/
def allReadings4 : List Reading4 :=
  [false, true].flatMap fun b0 =>
    [false, true].flatMap fun b1 =>
      [false, true].flatMap fun b2 =>
        [false, true].map fun b3 =>
          (b0, b1, b2, b3)

/-- Flip exactly one axis coordinate of `r`, holding the other three fixed. -/
def flipAxis4 (ax : Axis4) (r : Reading4) : Reading4 :=
  let (b0, b1, b2, b3) := r
  match ax with
  | .a0 => (!b0, b1, b2, b3)
  | .a1 => (b0, !b1, b2, b3)
  | .a2 => (b0, b1, !b2, b3)
  | .a3 => (b0, b1, b2, !b3)

/-- Whether flipping axis `ax` at coordinate `r` strictly changes the output of `f`. -/
def isAxisDecisiveAt [DecidableEq α] (f : Reading4 → α) (ax : Axis4) (r : Reading4) : Bool :=
  decide (f (flipAxis4 ax r) ≠ f r)

/-- Exact count of coordinates in `allReadings4` (`0..16`) at which flipping `ax`
    changes `f`. -/
def axisDecisiveCount [DecidableEq α] (f : Reading4 → α) (ax : Axis4) : Nat :=
  (allReadings4.filter (isAxisDecisiveAt f ax)).length

/-- Exact count of coordinates in an arbitrary reading subset at which flipping `ax`
    changes `f`. -/
def axisDecisiveCountOn [DecidableEq α] (subset : List Reading4)
    (f : Reading4 → α) (ax : Axis4) : Nat :=
  (subset.filter (isAxisDecisiveAt f ax)).length

/-- The 8 base coordinates where axis `ax` is set to `false` (one representative per
    involution pair `{r, flipAxis4 ax r}`). -/
def axisBaseCoords (ax : Axis4) : List Reading4 :=
  allReadings4.filter fun (b0, b1, b2, b3) =>
    match ax with
    | .a0 => !b0
    | .a1 => !b1
    | .a2 => !b2
    | .a3 => !b3

/-- Number of unordered involution pairs `{r, flipAxis4 ax r}` (`0..8`) on which
    flipping axis `ax` changes `f`. -/
def axisDecisivePairCount [DecidableEq α] (f : Reading4 → α) (ax : Axis4) : Nat :=
  ((axisBaseCoords ax).filter (isAxisDecisiveAt f ax)).length

/-- Summary decisiveness profile across all 4 axes. -/
def axisDecisiveProfile [DecidableEq α] (f : Reading4 → α) : List (Axis4 × Nat) :=
  [ (.a0, axisDecisiveCount f .a0)
  , (.a1, axisDecisiveCount f .a1)
  , (.a2, axisDecisiveCount f .a2)
  , (.a3, axisDecisiveCount f .a3)
  ]

/-! ### Universal Theorems -/

private def boolToNat (b : Bool) : Nat := if b then 1 else 0

private theorem length_filter_eq_sum_boolToNat (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map (fun x => boolToNat (p x))).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hpx : p x <;> simp [hpx, boolToNat, ih, Nat.add_comm]

theorem allReadings4_length : allReadings4.length = 16 := by
  decide

theorem axisBaseCoords_length (ax : Axis4) : (axisBaseCoords ax).length = 8 := by
  cases ax <;> decide

theorem mem_allReadings4 (r : Reading4) : r ∈ allReadings4 := by
  rcases r with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem flipAxis4_involutive (ax : Axis4) (r : Reading4) :
    flipAxis4 ax (flipAxis4 ax r) = r := by
  rcases r with ⟨b0, b1, b2, b3⟩
  cases ax <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem flipAxis4_ne_self (ax : Axis4) (r : Reading4) :
    flipAxis4 ax r ≠ r := by
  rcases r with ⟨b0, b1, b2, b3⟩
  cases ax <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem isAxisDecisiveAt_flip [DecidableEq α] (f : Reading4 → α) (ax : Axis4) (r : Reading4) :
    isAxisDecisiveAt f ax (flipAxis4 ax r) = isAxisDecisiveAt f ax r := by
  unfold isAxisDecisiveAt
  rw [flipAxis4_involutive]
  by_cases h : f r = f (flipAxis4 ax r)
  · have h1 : ¬ (f r ≠ f (flipAxis4 ax r)) := fun hne => hne h
    have h2 : ¬ (f (flipAxis4 ax r) ≠ f r) := fun hne => hne h.symm
    rw [decide_eq_false h1, decide_eq_false h2]
  · have h1 : f r ≠ f (flipAxis4 ax r) := h
    have h2 : f (flipAxis4 ax r) ≠ f r := fun heq => h heq.symm
    rw [decide_eq_true h1, decide_eq_true h2]

theorem axisDecisiveCount_le_16 [DecidableEq α] (f : Reading4 → α) (ax : Axis4) :
    axisDecisiveCount f ax ≤ 16 := by
  unfold axisDecisiveCount
  calc
    (allReadings4.filter (isAxisDecisiveAt f ax)).length ≤ allReadings4.length :=
      List.length_filter_le _ _
    _ = 16 := allReadings4_length

theorem axisDecisiveCount_zero_iff_invariant [DecidableEq α] (f : Reading4 → α) (ax : Axis4) :
    axisDecisiveCount f ax = 0 ↔ ∀ r : Reading4, f (flipAxis4 ax r) = f r := by
  unfold axisDecisiveCount
  constructor
  · intro hZero r
    have hNil : allReadings4.filter (isAxisDecisiveAt f ax) = [] :=
      List.eq_nil_of_length_eq_zero hZero
    have hFalse : isAxisDecisiveAt f ax r = false := by
      cases hVal : isAxisDecisiveAt f ax r with
      | false => rfl
      | true =>
        have hMem : r ∈ allReadings4.filter (isAxisDecisiveAt f ax) :=
          List.mem_filter.mpr ⟨mem_allReadings4 r, hVal⟩
        rw [hNil] at hMem
        cases hMem
    unfold isAxisDecisiveAt at hFalse
    have hNotNe : ¬ (f (flipAxis4 ax r) ≠ f r) := of_decide_eq_false hFalse
    exact Classical.byContradiction hNotNe
  · intro hInv
    have hNil : allReadings4.filter (isAxisDecisiveAt f ax) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r _
      unfold isAxisDecisiveAt
      intro hTrue
      exact (of_decide_eq_true hTrue) (hInv r)
    simp [hNil]

theorem axisDecisiveCount_eq_16_iff_always_flips [DecidableEq α] (f : Reading4 → α) (ax : Axis4) :
    axisDecisiveCount f ax = 16 ↔ ∀ r : Reading4, f (flipAxis4 ax r) ≠ f r := by
  unfold axisDecisiveCount
  constructor
  · intro hFull r
    have hLenEq : (allReadings4.filter (isAxisDecisiveAt f ax)).length = allReadings4.length := by
      rw [hFull, allReadings4_length]
    have hAll : ∀ x ∈ allReadings4, isAxisDecisiveAt f ax x = true :=
      List.length_filter_eq_length_iff.mp hLenEq
    have hTrue : isAxisDecisiveAt f ax r = true := hAll r (mem_allReadings4 r)
    unfold isAxisDecisiveAt at hTrue
    exact of_decide_eq_true hTrue
  · intro hNe
    have hAll : ∀ x ∈ allReadings4, isAxisDecisiveAt f ax x = true := by
      intro x _
      unfold isAxisDecisiveAt
      exact decide_eq_true (hNe x)
    rw [List.length_filter_eq_length_iff.mpr hAll, allReadings4_length]

private theorem allReadings4_eq :
    allReadings4 =
      [ (false, false, false, false), (false, false, false, true)
      , (false, false, true,  false), (false, false, true,  true)
      , (false, true,  false, false), (false, true,  false, true)
      , (false, true,  true,  false), (false, true,  true,  true)
      , (true,  false, false, false), (true,  false, false, true)
      , (true,  false, true,  false), (true,  false, true,  true)
      , (true,  true,  false, false), (true,  true,  false, true)
      , (true,  true,  true,  false), (true,  true,  true,  true) ] := rfl

private theorem axisBaseCoords_a0 :
    axisBaseCoords .a0 =
      [ (false, false, false, false), (false, false, false, true)
      , (false, false, true,  false), (false, false, true,  true)
      , (false, true,  false, false), (false, true,  false, true)
      , (false, true,  true,  false), (false, true,  true,  true) ] := rfl

private theorem axisBaseCoords_a1 :
    axisBaseCoords .a1 =
      [ (false, false, false, false), (false, false, false, true)
      , (false, false, true,  false), (false, false, true,  true)
      , (true,  false, false, false), (true,  false, false, true)
      , (true,  false, true,  false), (true,  false, true,  true) ] := rfl

private theorem axisBaseCoords_a2 :
    axisBaseCoords .a2 =
      [ (false, false, false, false), (false, false, false, true)
      , (false, true,  false, false), (false, true,  false, true)
      , (true,  false, false, false), (true,  false, false, true)
      , (true,  true,  false, false), (true,  true,  false, true) ] := rfl

private theorem axisBaseCoords_a3 :
    axisBaseCoords .a3 =
      [ (false, false, false, false), (false, false, true,  false)
      , (false, true,  false, false), (false, true,  true,  false)
      , (true,  false, false, false), (true,  false, true,  false)
      , (true,  true,  false, false), (true,  true,  true,  false) ] := rfl

private theorem axis_sum_pair (p : Reading4 → Nat) (ax : Axis4)
    (hSym : ∀ r : Reading4, p (flipAxis4 ax r) = p r) :
    (allReadings4.map p).sum = 2 * ((axisBaseCoords ax).map p).sum := by
  rw [allReadings4_eq]
  cases ax
  · rw [axisBaseCoords_a0]
    have h0 := hSym (false, false, false, false)
    have h1 := hSym (false, false, false, true)
    have h2 := hSym (false, false, true, false)
    have h3 := hSym (false, false, true, true)
    have h4 := hSym (false, true, false, false)
    have h5 := hSym (false, true, false, true)
    have h6 := hSym (false, true, true, false)
    have h7 := hSym (false, true, true, true)
    dsimp only [flipAxis4, Bool.not] at h0 h1 h2 h3 h4 h5 h6 h7
    dsimp only [List.map, List.sum, List.foldr]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, Nat.two_mul]
    simp only [Nat.add_zero]
    ac_rfl
  · rw [axisBaseCoords_a1]
    have h0 := hSym (false, false, false, false)
    have h1 := hSym (false, false, false, true)
    have h2 := hSym (false, false, true, false)
    have h3 := hSym (false, false, true, true)
    have h4 := hSym (true, false, false, false)
    have h5 := hSym (true, false, false, true)
    have h6 := hSym (true, false, true, false)
    have h7 := hSym (true, false, true, true)
    dsimp only [flipAxis4, Bool.not] at h0 h1 h2 h3 h4 h5 h6 h7
    dsimp only [List.map, List.sum, List.foldr]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, Nat.two_mul]
    simp only [Nat.add_zero]
    ac_rfl
  · rw [axisBaseCoords_a2]
    have h0 := hSym (false, false, false, false)
    have h1 := hSym (false, false, false, true)
    have h2 := hSym (false, true, false, false)
    have h3 := hSym (false, true, false, true)
    have h4 := hSym (true, false, false, false)
    have h5 := hSym (true, false, false, true)
    have h6 := hSym (true, true, false, false)
    have h7 := hSym (true, true, false, true)
    dsimp only [flipAxis4, Bool.not] at h0 h1 h2 h3 h4 h5 h6 h7
    dsimp only [List.map, List.sum, List.foldr]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, Nat.two_mul]
    simp only [Nat.add_zero]
    ac_rfl
  · rw [axisBaseCoords_a3]
    have h0 := hSym (false, false, false, false)
    have h1 := hSym (false, false, true, false)
    have h2 := hSym (false, true, false, false)
    have h3 := hSym (false, true, true, false)
    have h4 := hSym (true, false, false, false)
    have h5 := hSym (true, false, true, false)
    have h6 := hSym (true, true, false, false)
    have h7 := hSym (true, true, true, false)
    dsimp only [flipAxis4, Bool.not] at h0 h1 h2 h3 h4 h5 h6 h7
    dsimp only [List.map, List.sum, List.foldr]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, Nat.two_mul]
    simp only [Nat.add_zero]
    ac_rfl

/-- Every decisive coordinate pairs bijectively with its single-axis flip, so the
    decisive count over all 16 readings is always exactly `2 * axisDecisivePairCount`. -/
theorem axisDecisiveCount_eq_two_mul_pairCount [DecidableEq α] (f : Reading4 → α) (ax : Axis4) :
    axisDecisiveCount f ax = 2 * axisDecisivePairCount f ax := by
  unfold axisDecisiveCount axisDecisivePairCount
  rw [length_filter_eq_sum_boolToNat, length_filter_eq_sum_boolToNat]
  exact axis_sum_pair (fun r => boolToNat (isAxisDecisiveAt f ax r)) ax (fun r =>
    congrArg boolToNat (isAxisDecisiveAt_flip f ax r))

theorem axisDecisiveCount_even [DecidableEq α] (f : Reading4 → α) (ax : Axis4) :
    axisDecisiveCount f ax % 2 = 0 := by
  rw [axisDecisiveCount_eq_two_mul_pairCount]
  omega

theorem axisDecisiveCount_const [DecidableEq α] (c : α) (ax : Axis4) :
    axisDecisiveCount (fun _ => c) ax = 0 := by
  exact (axisDecisiveCount_zero_iff_invariant (fun _ => c) ax).mpr (fun _ => rfl)

end Echr.Core.AxisDecisiveness

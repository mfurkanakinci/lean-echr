/-
  Echr/Core/Date.lean
  Exact Gregorian calendar dates and statutory deadline arithmetic for the
  European Convention on Human Rights and its Protocols (Lean 4).

  Design principles:
    - Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
    - Exact leap-year and end-of-month clamping for Art. 35 § 1 (4-month / 6-month)
      and Art. 43 § 1 (3-month Grand Chamber referral) calculations.
    - Checked arithmetic (`addMonthsChecked`, `nextDayChecked`, `addDaysChecked`)
      and proof-carrying `ValidDate` ensure invalid calendar dates are NEVER
      silently coerced into valid deadlines (B5).
    - Encodes verified treaty entry-into-force milestones:
        * Convention entry into force: 1953-09-03
        * Protocol No. 11 entry into force: 1998-11-01
        * Protocol No. 14 entry into force: 2010-06-01
        * Protocol No. 15 entry into force: 2021-08-01
        * Protocol No. 15 Art. 8 § 3 transitional cutoff (4-month rule): 2022-02-01
        * ECtHR COVID-19 Presidential extension periods:
            2020-03-16 .. 2020-04-15 (1 month) and 2020-04-16 .. 2020-06-15 (2 months)
-/

namespace Echr.Core.Date

/-- Calendar date (`year`, `month`, `day`). -/
structure SimpleDate where
  year  : Nat
  month : Nat
  day   : Nat
  deriving DecidableEq, Repr, Ord

/-- Gregorian leap-year predicate. -/
def isLeapYear (y : Nat) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || (y % 400 == 0)

/-- Number of days in a Gregorian month (`1..12`), returning `0` for invalid months. -/
def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear y then 29 else 28
  | _ => 0

/-- Validity predicate for a Gregorian date. -/
def SimpleDate.isValid (d : SimpleDate) : Bool :=
  d.year >= 1 && d.month >= 1 && d.month <= 12 && d.day >= 1 && d.day <= daysInMonth d.year d.month

/-- Lexicographical date comparison (`d1 <= d2`). -/
def SimpleDate.le (d1 d2 : SimpleDate) : Bool :=
  if d1.year != d2.year then d1.year < d2.year
  else if d1.month != d2.month then d1.month < d2.month
  else d1.day <= d2.day

/-- Strict chronological order (`d1 < d2`). -/
def SimpleDate.lt (d1 d2 : SimpleDate) : Bool :=
  d1.le d2 && d1 != d2

/-- Inclusive date-range membership (`lo <= d <= hi`). -/
def SimpleDate.inRange (d lo hi : SimpleDate) : Bool :=
  lo.le d && d.le hi

/-- Low-level calendar-month addition with end-of-month clamping (matching ECtHR
    *Sabri Gunes v. Turkey* [GC] and *Otto v. Germany* corresponding-date rule).
    Assumes `d.isValid = true`; external callers MUST use `addMonthsChecked` or
    `ValidDate.addMonths` so invalid dates are rejected (B5). -/
def SimpleDate.addMonths (d : SimpleDate) (months : Nat) : SimpleDate :=
  let zeroMonth := (d.month - 1) + months
  let newYear := d.year + zeroMonth / 12
  let newMonth := (zeroMonth % 12) + 1
  let maxDay := daysInMonth newYear newMonth
  let newDay := if d.day > maxDay then maxDay else d.day
  ⟨newYear, newMonth, newDay⟩

/-- Low-level next calendar day (assumes `d.isValid = true`; see `nextDayChecked`). -/
def SimpleDate.nextDay (d : SimpleDate) : SimpleDate :=
  let dim := daysInMonth d.year d.month
  if d.day < dim then
    ⟨d.year, d.month, d.day + 1⟩
  else if d.month < 12 then
    ⟨d.year, d.month + 1, 1⟩
  else
    ⟨d.year + 1, 1, 1⟩

/-- Low-level addition of `n` calendar days (assumes `d.isValid = true`; see `addDaysChecked`). -/
def SimpleDate.addDays (d : SimpleDate) : Nat → SimpleDate
  | 0 => d
  | n + 1 => SimpleDate.addDays d.nextDay n

/-- Checked calendar-month addition returning `none` if the input date is invalid (B5). -/
def SimpleDate.addMonthsChecked (d : SimpleDate) (months : Nat) : Option SimpleDate :=
  if d.isValid then some (d.addMonths months) else none

/-- Checked next-day computation returning `none` if the input date is invalid (B5). -/
def SimpleDate.nextDayChecked (d : SimpleDate) : Option SimpleDate :=
  if d.isValid then some d.nextDay else none

/-- Checked day addition returning `none` if the input date is invalid (B5). -/
def SimpleDate.addDaysChecked (d : SimpleDate) (days : Nat) : Option SimpleDate :=
  if d.isValid then some (d.addDays days) else none

/-! ### Key ECHR Treaty & Procedural Milestones -/

def conventionEntryIntoForce : SimpleDate := ⟨1953, 9, 3⟩
def protocol11EntryIntoForce : SimpleDate := ⟨1998, 11, 1⟩
def protocol14EntryIntoForce : SimpleDate := ⟨2010, 6, 1⟩
def protocol15EntryIntoForce : SimpleDate := ⟨2021, 8, 1⟩
def protocol15FourMonthCutoff : SimpleDate := ⟨2022, 2, 1⟩
def covidExt1Start : SimpleDate := ⟨2020, 3, 16⟩
def covidExt1End : SimpleDate := ⟨2020, 4, 15⟩
def covidExt2Start : SimpleDate := ⟨2020, 4, 16⟩
def covidExt2End : SimpleDate := ⟨2020, 6, 15⟩

/-! ### Verified Calendar, Validity-Preservation & Milestone Theorems -/

theorem daysInMonth_pos (y m : Nat) (hm1 : 1 ≤ m) (hm12 : m ≤ 12) :
    1 ≤ daysInMonth y m := by
  have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
                m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [daysInMonth]
  cases isLeapYear y <;> decide

theorem addMonths_preserves_valid (d : SimpleDate) (months : Nat)
    (hv : d.isValid = true) :
    (d.addMonths months).isValid = true := by
  cases d with
  | mk y m day =>
    simp only [SimpleDate.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨hy, _⟩, _⟩, hday1⟩, _⟩ := hv
    unfold SimpleDate.addMonths
    simp only [SimpleDate.isValid, Bool.and_eq_true, decide_eq_true_eq]
    have hzm : ((m - 1) + months) % 12 < 12 := Nat.mod_lt _ (by decide)
    have hdim : 1 ≤ daysInMonth (y + ((m - 1) + months) / 12) (((m - 1) + months) % 12 + 1) :=
      daysInMonth_pos _ _ (by omega) (by omega)
    refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩, ?_⟩
    · split <;> omega
    · split <;> omega

theorem nextDay_preserves_valid (d : SimpleDate) (hv : d.isValid = true) :
    d.nextDay.isValid = true := by
  cases d with
  | mk y m day =>
    simp only [SimpleDate.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨hy, hm1⟩, hm12⟩, hday1⟩, _⟩ := hv
    unfold SimpleDate.nextDay
    by_cases hlt : day < daysInMonth y m
    · simp only [hlt, ↓reduceIte, SimpleDate.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨by omega, hm1⟩, hm12⟩, by omega⟩, by omega⟩
    · simp only [hlt, ↓reduceIte]
      by_cases hm : m < 12
      · simp only [hm, ↓reduceIte, SimpleDate.isValid, Bool.and_eq_true, decide_eq_true_eq]
        have hdim := daysInMonth_pos y (m + 1) (by omega) (by omega)
        exact ⟨⟨⟨⟨hy, by omega⟩, by omega⟩, by omega⟩, hdim⟩
      · simp only [hm, ↓reduceIte, SimpleDate.isValid, Bool.and_eq_true, decide_eq_true_eq]
        have hdim := daysInMonth_pos (y + 1) 1 (by omega) (by omega)
        exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, hdim⟩

theorem addDays_preserves_valid (d : SimpleDate) (n : Nat) (hv : d.isValid = true) :
    (d.addDays n).isValid = true := by
  induction n generalizing d with
  | zero => exact hv
  | succ k ih => exact ih d.nextDay (nextDay_preserves_valid d hv)

/-- Proof-carrying valid Gregorian date (B5): invalid dates cannot be constructed. -/
structure ValidDate where
  date  : SimpleDate
  valid : date.isValid = true
  deriving DecidableEq, Repr

/-- Checked constructor from raw `SimpleDate` into `ValidDate`. -/
def ValidDate.ofSimpleDate (d : SimpleDate) : Option ValidDate :=
  if h : d.isValid = true then some ⟨d, h⟩ else none

/-- Validated calendar-month addition preserving validity by proof (B5). -/
def ValidDate.addMonths (vd : ValidDate) (months : Nat) : ValidDate :=
  ⟨vd.date.addMonths months, addMonths_preserves_valid vd.date months vd.valid⟩

/-- Validated day addition preserving validity by proof (B5). -/
def ValidDate.addDays (vd : ValidDate) (days : Nat) : ValidDate :=
  ⟨vd.date.addDays days, addDays_preserves_valid vd.date days vd.valid⟩

theorem addMonthsChecked_invalid_none (d : SimpleDate) (months : Nat)
    (hinv : d.isValid = false) :
    d.addMonthsChecked months = none := by
  simp [SimpleDate.addMonthsChecked, hinv]

theorem addMonthsChecked_some_isValid (d d' : SimpleDate) (months : Nat)
    (h : d.addMonthsChecked months = some d') :
    d'.isValid = true := by
  unfold SimpleDate.addMonthsChecked at h
  cases hv : d.isValid with
  | false => simp [hv] at h
  | true =>
    simp only [hv, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact addMonths_preserves_valid d months hv

theorem addDaysChecked_invalid_none (d : SimpleDate) (days : Nat)
    (hinv : d.isValid = false) :
    d.addDaysChecked days = none := by
  simp [SimpleDate.addDaysChecked, hinv]

theorem addDaysChecked_some_isValid (d d' : SimpleDate) (days : Nat)
    (h : d.addDaysChecked days = some d') :
    d'.isValid = true := by
  unfold SimpleDate.addDaysChecked at h
  cases hv : d.isValid with
  | false => simp [hv] at h
  | true =>
    simp only [hv, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact addDays_preserves_valid d days hv

/-- B5 Regression: invalid dates (including month 0, month 13, Feb 31, day 0)
    are rejected as `none` by checked arithmetic and `ValidDate.ofSimpleDate`. -/
theorem b5_invalid_dates_rejected_by_checked_arithmetic :
    (SimpleDate.mk 2022 0 31).addMonthsChecked 4 = none ∧
    (SimpleDate.mk 2022 13 15).addMonthsChecked 4 = none ∧
    (SimpleDate.mk 2023 2 31).addMonthsChecked 4 = none ∧
    (SimpleDate.mk 2024 1 0).addMonthsChecked 4 = none ∧
    (SimpleDate.mk 2022 0 31).addDaysChecked 30 = none ∧
    ValidDate.ofSimpleDate (SimpleDate.mk 2023 2 31) = none := by
  decide

theorem simpleDate_le_refl (d : SimpleDate) : d.le d = true := by
  simp [SimpleDate.le]

theorem simpleDate_le_antisymm (d1 d2 : SimpleDate)
    (h1 : d1.le d2 = true) (h2 : d2.le d1 = true) : d1 = d2 := by
  cases d1 with
  | mk y1 m1 day1 =>
    cases d2 with
    | mk y2 m2 day2 =>
      unfold SimpleDate.le at h1 h2
      by_cases hy : y1 = y2
      · subst hy
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1 h2
        by_cases hm : m1 = m2
        · subst hm
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1 h2
          have hd : day1 = day2 := Nat.le_antisymm h1 h2
          subst hd
          rfl
        · have h1' : (m1 != m2) = true := by simp [hm]
          have h2' : (m2 != m1) = true := by simp [Ne.symm hm]
          simp only [h1', h2', ↓reduceIte, decide_eq_true_eq] at h1 h2
          omega
      · have h1' : (y1 != y2) = true := by simp [hy]
        have h2' : (y2 != y1) = true := by simp [Ne.symm hy]
        simp only [h1', h2', ↓reduceIte, decide_eq_true_eq] at h1 h2
        omega

theorem simpleDate_le_trans (d1 d2 d3 : SimpleDate)
    (h12 : d1.le d2 = true) (h23 : d2.le d3 = true) : d1.le d3 = true := by
  cases d1 with
  | mk y1 m1 day1 =>
    cases d2 with
    | mk y2 m2 day2 =>
      cases d3 with
      | mk y3 m3 day3 =>
        unfold SimpleDate.le at h12 h23 ⊢
        by_cases hy12 : y1 = y2
        · subst hy12
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h12
          by_cases hy23 : y1 = y3
          · subst hy23
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h23 ⊢
            by_cases hm12 : m1 = m2
            · subst hm12
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h12
              by_cases hm23 : m1 = m3
              · subst hm23
                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h12 h23 ⊢
                omega
              · have hm : (m1 != m3) = true := by simp [hm23]
                simp only [hm, ↓reduceIte] at h23 ⊢
                exact h23
            · by_cases hm23 : m2 = m3
              · subst hm23
                have hm : (m1 != m2) = true := by simp [hm12]
                simp only [hm, ↓reduceIte] at h12 ⊢
                exact h12
              · have hm1 : (m1 != m2) = true := by simp [hm12]
                have hm2 : (m2 != m3) = true := by simp [hm23]
                simp only [hm1, ↓reduceIte, decide_eq_true_eq] at h12
                simp only [hm2, ↓reduceIte, decide_eq_true_eq] at h23
                have hm3 : (m1 != m3) = true := by simp; omega
                simp only [hm3, ↓reduceIte, decide_eq_true_eq]
                omega
          · have hy : (y1 != y3) = true := by simp [hy23]
            simp only [hy, ↓reduceIte] at h23 ⊢
            exact h23
        · by_cases hy23 : y2 = y3
          · subst hy23
            have hy : (y1 != y2) = true := by simp [hy12]
            simp only [hy, ↓reduceIte] at h12 ⊢
            exact h12
          · have hy1 : (y1 != y2) = true := by simp [hy12]
            have hy2 : (y2 != y3) = true := by simp [hy23]
            simp only [hy1, ↓reduceIte, decide_eq_true_eq] at h12
            simp only [hy2, ↓reduceIte, decide_eq_true_eq] at h23
            have hy3 : (y1 != y3) = true := by simp; omega
            simp only [hy3, ↓reduceIte, decide_eq_true_eq]
            omega

theorem simpleDate_lt_irrefl (d : SimpleDate) : d.lt d = false := by
  simp [SimpleDate.lt]

theorem milestones_valid_and_ordered :
    conventionEntryIntoForce.isValid = true ∧
    protocol11EntryIntoForce.isValid = true ∧
    protocol14EntryIntoForce.isValid = true ∧
    protocol15EntryIntoForce.isValid = true ∧
    protocol15FourMonthCutoff.isValid = true ∧
    conventionEntryIntoForce.lt protocol11EntryIntoForce = true ∧
    protocol11EntryIntoForce.lt protocol14EntryIntoForce = true ∧
    protocol14EntryIntoForce.lt protocol15EntryIntoForce = true ∧
    protocol15EntryIntoForce.lt protocol15FourMonthCutoff = true := by
  decide

theorem protocol15_cutoff_is_six_months_after_eif :
    protocol15EntryIntoForce.addMonths 6 = protocol15FourMonthCutoff := by
  decide

theorem addMonths_clamps_oct31_plus_4_to_feb28_nonleap :
    (SimpleDate.mk 2022 10 31).addMonths 4 = SimpleDate.mk 2023 2 28 := by
  decide

theorem addMonths_clamps_oct31_plus_4_to_feb29_leap :
    (SimpleDate.mk 2023 10 31).addMonths 4 = SimpleDate.mk 2024 2 29 := by
  decide

theorem addMonths_zero_valid (d : SimpleDate) (hv : d.isValid = true) :
    d.addMonths 0 = d := by
  cases d with
  | mk y m day =>
    simp only [SimpleDate.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨_, hm1⟩, hm12⟩, _⟩, hday⟩ := hv
    have hmod : (m - 1) % 12 = m - 1 := Nat.mod_eq_of_lt (by omega)
    have hdiv : (m - 1) / 12 = 0 := Nat.div_eq_of_lt (by omega)
    have hnotgt : ¬ (day > daysInMonth y m) := by omega
    simp [SimpleDate.addMonths, hdiv, hmod, Nat.sub_add_cancel hm1, hnotgt]

end Echr.Core.Date

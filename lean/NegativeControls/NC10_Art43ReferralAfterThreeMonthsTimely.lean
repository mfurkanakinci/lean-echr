/-
  NEGATIVE CONTROL 10 (ECHR Art. 43 § 1 + Rule 73 § 1):
  Deliberately FALSE legal claim: a Grand Chamber referral request lodged on 2024-04-16
  against a Chamber judgment delivered on 2024-01-15 (one day after the exact three-month
  statutory deadline of 2024-04-15) is timely (`.sat`).
  The Lean 4 kernel MUST reject this proof.
-/
import Echr.Reasoning.RemediesExecutionDefeasible

open Echr.Reasoning.RemediesExecutionDefeasible

theorem nc10_false_art43_referral_after_three_months_timely :
    (evalArt43Timeliness ⟨2024, 1, 15⟩ ⟨2024, 4, 16⟩).status = .sat := by
  decide

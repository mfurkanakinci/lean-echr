/-
  NEGATIVE CONTROL 03 (ECHR Art. 35 § 1 & Protocol No. 15 Art. 8 § 3):
  Deliberately FALSE legal claim: a final domestic decision taken on 2022-02-01
  (on or after the Protocol No. 15 Art. 8 § 3 cutoff) still enjoys a 6-month
  time limit, making an individual application lodged 5 months later on 2022-07-01
  admissible. The Lean 4 kernel MUST reject this proof.
-/
import Echr.Reasoning.AdmissibilityDefeasible

open Echr.Core.Date
open Echr.Core.Verdict
open Echr.Reasoning.AdmissibilityDefeasible

theorem nc03_false_p15_allows_six_months_post_2022 :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2022, 2, 1⟩
      timeLimitStartDate := some ⟨2022, 2, 1⟩
      applicationDate := ⟨2022, 7, 1⟩
      examinationDate := ⟨2022, 11, 1⟩
    }
    (evalAdmissibility canonicalReading c).status = .sat := by
  decide

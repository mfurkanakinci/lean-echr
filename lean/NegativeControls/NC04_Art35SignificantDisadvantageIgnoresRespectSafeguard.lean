/-
  NEGATIVE CONTROL 04 (ECHR Art. 35 § 3(b)):
  Deliberately FALSE legal claim: an individual application where the applicant
  suffered no significant disadvantage is declared inadmissible under Art. 35 § 3(b)
  even though respect for human rights requires an examination of the application
  on the merits. The Lean 4 kernel MUST reject this proof.
-/
import Echr.Reasoning.AdmissibilityDefeasible

open Echr.Core.Date
open Echr.Core.Verdict
open Echr.Reasoning.AdmissibilityDefeasible

theorem nc04_false_significant_disadvantage_ignores_respect_safeguard :
    let c : AdmissibilityCase := {
      finalDecisionTakenDate := some ⟨2023, 2, 1⟩
      timeLimitStartDate := some ⟨2023, 2, 1⟩
      applicationDate := ⟨2023, 5, 1⟩
      examinationDate := ⟨2023, 9, 1⟩
      sufferedSignificantDisadvantage := .no
      respectForHumanRightsRequiresMerits := .yes
      dulyConsideredByDomesticTribunal := .yes
    }
    (evalArt35_3b c).status = .viol := by
  decide

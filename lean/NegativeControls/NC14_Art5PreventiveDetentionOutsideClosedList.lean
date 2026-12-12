/-
  NEGATIVE CONTROL 14 (ECHR Art. 5 § 1 Exhaustive Closed List):
  Deliberately FALSE legal claim: executive preventive detention outside the
  exhaustive Art. 5 § 1(a)-(f) closed list (without any Art. 15 derogation)
  complies with Article 5 § 1 (`.sat`).
  The Lean 4 kernel MUST reject this proof.
-/
import Echr.Reasoning.Article5Defeasible

open Echr.Core.Verdict
open Echr.Reasoning.Article5Defeasible

theorem nc14_false_preventive_detention_outside_closed_list_compliant :
    (evalArt5_1 defaultReading preventiveDetentionOutsideClosedListCase).status = .sat := by
  decide

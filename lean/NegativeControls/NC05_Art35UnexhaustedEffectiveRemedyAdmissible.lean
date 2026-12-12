/-
  NEGATIVE CONTROL 05 (ECHR Art. 35 § 1):
  Deliberately FALSE legal claim: an individual application is admissible even
  though an effective, accessible, and sufficient domestic remedy existed, no
  dispensation exception applied, and the applicant failed to exhaust it in
  substance. The Lean 4 kernel MUST reject this proof.
-/
import Echr.Reasoning.AdmissibilityDefeasible

open Echr.Core.Date
open Echr.Core.Verdict
open Echr.Reasoning.AdmissibilityDefeasible

theorem nc05_false_unexhausted_effective_remedy_admissible :
    let c : AdmissibilityCase := {
      effectiveRemedyExists := .yes
      structurallyIneffective := .no
      adminPracticeRepeatedActs := .no
      adminPracticeOfficialTolerance := .no
      adminPracticeRendersRemediesFutile := .no
      specialCircumstancesDispensation := .no
      exhaustedInSubstance := .no
      finalDecisionTakenDate := some ⟨2023, 2, 1⟩
      timeLimitStartDate := some ⟨2023, 2, 1⟩
      applicationDate := ⟨2023, 5, 1⟩
      examinationDate := ⟨2023, 9, 1⟩
    }
    (evalAdmissibility canonicalReading c).status = .sat := by
  decide

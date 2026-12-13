import Echr.Core.Precedent

/-!
# Negative Control NC34: Art. 5 § 3 Limb-1 Promptness Cannot Constrain Limb-2 Remand

Verifies that the Lean 4 kernel REJECTS any claim that the first-limb promptness
precedent `BROGAN_1988` (`Art.5§3-promptness`) constrains a second-limb prolonged
pre-trial detention case (`Art.5§3-remand`).
-/

open Echr.Core.Verdict Echr.Core.Precedent

theorem nc34_brogan_limb1_cannot_constrain_remand_limb2 :
    let qRemand : TargetCase := {
      article := "Art.5§3-remand",
      dims := [
        { dimId := "art5_3_remand_duration_band", val := .known 3 },
        { dimId := "art5_3_individualised_reasons", val := .known 0 },
        { dimId := "art5_3_alternatives_considered", val := .known 0 },
        { dimId := "art5_3_special_diligence", val := .known 0 }
      ]
    }
    "BROGAN_1988" ∈ (evalAt defaultStrasbourgCaseBase ⟨2015, 1, 1⟩ qRemand Verdict.mkSat).supportingApplicant := by
  decide

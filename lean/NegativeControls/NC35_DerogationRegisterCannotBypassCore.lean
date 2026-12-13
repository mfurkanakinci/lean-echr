import Echr.Core.DerogationRegister

/-!
NEGATIVE CONTROL 35 (Art. 15 § 2 / DerogationRegister): Purporting to derogate from Art. 4 § 1 (slavery/servitude) or treating Greece as bound during its 1970-1974 denunciation gap cannot pass register verification.
The Lean 4 kernel MUST reject this deliberately false theorem.
-/

open Echr.Core.Date Echr.Core.DerogationRegister

theorem nc35_art4_1_derogation_cannot_bypass_non_derogable_flag :
    let forged : DerogationEntry :=
      ⟨"FORGED-NC35", "GRC", .constitutionalCoup, ⟨1972, 6, 1⟩, ⟨1972, 6, 15⟩, none, none,
        .stillActive, true, .explicitArticleList, [⟨"Art.4", some 1⟩]⟩
    touchesNonDerogableCore forged = false ∧ entryWithinBindingIntervals forged = true := by
  decide

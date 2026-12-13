/-
  NEGATIVE CONTROL 32 (Echr.Core.Precedent — Hard Treaty Violation Preservation):
  A state-favoring *a fortiori* Grand Chamber precedent (`DELFI_GC_2015`) cannot erase
  a hard Convention violation (`Verdict.mkViol "Art.10:no_domestic_legal_basis"`) into `.sat`.
  The Lean 4 kernel MUST reject this false claim.
  Positive counterpart: `Echr.Core.Precedent.witness_hard_violation_never_rescued_by_state_precedent`
  and `evalAt_preserves_base_verdict_and_open_texture` prove `combinedVerdict.status = .viol`.
-/
import Echr.Core.Precedent

open Echr.Core.Precedent
open Echr.Core.Verdict

theorem nc32_state_precedent_rescues_hard_treaty_violation_false :
    let q : TargetCase := {
      article := "Art.10",
      dims := [
        { dimId := "art10_speech_public_interest", val := .known 2 },
        { dimId := "art10_sanction_severity", val := .known 1 },
        { dimId := "art10_hate_violence_incitement", val := .known 3 },
        { dimId := "art10_domestic_balancing_quality", val := .known 3 }
      ]
    }
    (evalAt defaultStrasbourgCaseBase ⟨2020, 1, 1⟩ q
      (Verdict.mkViol "Art.10:no_domestic_legal_basis")).combinedVerdict.status = .sat := by
  decide

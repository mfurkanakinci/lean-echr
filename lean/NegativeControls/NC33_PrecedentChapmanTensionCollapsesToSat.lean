/-
  NEGATIVE CONTROL 33 (Echr.Core.Precedent — Chapman v. UK [GC] § 70 Tension):
  Competing live *a fortiori* precedents on both sides (`chapmanTension`) MUST yield
  `.undet` (`.openTexture`), NEVER `.sat` and NEVER a hard `.viol`.
  The Lean 4 kernel MUST reject this false claim.
  Positive counterpart: `Echr.Core.Precedent.witness_cumpana_art43_temporal_evolution`
  and `evalAt_preserves_base_verdict_and_open_texture` prove `combinedVerdict.status = .undet`.
-/
import Echr.Core.Precedent

open Echr.Core.Precedent
open Echr.Core.Verdict

theorem nc33_chapman_tension_collapses_to_sat_or_viol_false :
    let q : TargetCase := {
      article := "Art.10",
      dims := [
        { dimId := "art10_speech_public_interest", val := .known 3 },
        { dimId := "art10_sanction_severity", val := .known 4 },
        { dimId := "art10_factual_basis_good_faith", val := .known 3 },
        { dimId := "art10_hate_violence_incitement", val := .known 0 },
        { dimId := "art10_domestic_balancing_quality", val := .known 2 }
      ]
    }
    let res := evalAt defaultStrasbourgCaseBase ⟨2004, 6, 1⟩ q Verdict.mkSat
    res.combinedVerdict.status = .sat ∨ res.combinedVerdict.status = .viol := by
  decide

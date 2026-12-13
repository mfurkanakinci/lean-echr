/-
  NEGATIVE CONTROL 30 (Echr.Core.Precedent — Strict Temporal Cutoff < t):
  A same-day or future Grand Chamber judgment (Morice v. France [GC], 2015-04-23) cannot leak
  into an assessment evaluated ON 2015-04-23 (`evalAt` filters strictly `< t`).
  The Lean 4 kernel MUST reject this false claim.
  Positive counterpart: `Echr.Core.Precedent.witness_morice_art43_strict_lt_flip`
  proves that on 2015-04-23 the status is still `.constrainedState` (`MORICE_CH_2013`)
  and flips to `.constrainedApplicant` (`MORICE_GC_2015`) only strictly after 2015-04-23.
-/
import Echr.Core.Precedent

open Echr.Core.Precedent
open Echr.Core.Verdict

theorem nc30_same_day_future_precedent_leaks_backward_false :
    let q : TargetCase := {
      article := "Art.10",
      dims := [
        { dimId := "art10_speech_public_interest", val := .known 3 },
        { dimId := "art10_sanction_severity", val := .known 3 },
        { dimId := "art10_factual_basis_good_faith", val := .known 2 },
        { dimId := "art10_hate_violence_incitement", val := .known 0 },
        { dimId := "art10_domestic_balancing_quality", val := .known 2 }
      ]
    }
    (evalAt defaultStrasbourgCaseBase ⟨2015, 4, 23⟩ q Verdict.mkSat).precedentStatus =
      .constrainedApplicant := by
  decide

/-
  NEGATIVE CONTROL 01 (ECHR Art. 1 — Extraterritorial Jurisdiction):
  Falsely claims that a State exercising effective control over an area abroad
  lies outside Art. 1 jurisdiction under the canonical Al-Skeini reading.
  The Lean 4 kernel MUST reject this proof.
-/
import Echr.Reasoning.JurisdictionAttributionDefeasible

open Echr.Core.Verdict
open Echr.Reasoning.JurisdictionAttributionDefeasible

theorem nc01_false_art1_effective_control_outside_jurisdiction :
    (evalArt1Jurisdiction r_strasbourg loizidouArt1Scenario).status = .viol := by
  decide

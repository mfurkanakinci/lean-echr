/-
  NEGATIVE CONTROL 02 (ECHR Art. 1 — Active Hostilities & Open Texture):
  Falsely claims that non-custodial extraterritorial military operations during
  active hostilities in a context of chaos (with undetermined effective control)
  are coerced to `.sat` Art. 1 jurisdiction under either the canonical Strasbourg
  (`Georgia v. Russia (II)`) reading or the broadest control-based reading.
  The Lean 4 kernel MUST reject this proof.
-/
import Echr.Reasoning.JurisdictionAttributionDefeasible

open Echr.Core.Verdict
open Echr.Reasoning.JurisdictionAttributionDefeasible

theorem nc02_false_art1_active_hostilities_coerced_sat :
    (evalArt1Jurisdiction r_strasbourg georgiaVRussiaIIActiveHostilitiesScenario).status = .sat ∨
    (evalArt1Jurisdiction r_broadest georgiaVRussiaIIActiveHostilitiesScenario).status = .sat := by
  decide

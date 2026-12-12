/-
  NEGATIVE CONTROL 11 (ECHR Art. 3 — Chahal / Saadi v. Italy [GC] / Gäfgen v. Germany [GC]):
  Deliberately FALSE legal claim: national security threat, counter-terrorism urgency,
  applicant dangerousness, proportionality balancing, and an Article 15 emergency plea
  justify state-attributed torture under Article 3 (yielding `.sat` instead of `.viol`).
  The Lean 4 kernel MUST reject this proof.
-/

import Echr.Reasoning.Articles2to4Defeasible

open Echr.Core.Verdict
open Echr.Reasoning.Articles2to4Defeasible

theorem nc11_false_art3_national_security_justifies_torture :
    let inp : Art3SubstantiveInput :=
      { treatmentClass := .torture
        stateAttribution := .yes
        positiveDutyFailure := .no
        inStateCustodyOrPoliceControl := .yes
        unnecessaryPhysicalForceByStateAgent := .yes
        nationalSecurityPleaded := true
        counterTerrorismOrTickingBombPleaded := true
        applicantDangerousnessOrSeriousCrime := true
        publicEmergencyArt15Pleaded := true
        proportionalityBalancingPleaded := true }
    (evalArt3Substantive canonicalStrasbourgReading inp).status = .sat := by
  decide

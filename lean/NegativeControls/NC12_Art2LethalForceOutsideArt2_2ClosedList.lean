/-
  NEGATIVE CONTROL 12 (ECHR Art. 2 § 2 — Exhaustive Closed List):
  Deliberately FALSE legal claim: intentional lethal state force deployed for property
  protection alone (outside the exhaustive closed list of Art. 2 § 2(a)-(c)) is compliant
  with Article 2 (`.sat`) because the action was lawfully authorised, planned, and deemed
  absolutely necessary.
  The Lean 4 kernel MUST reject this proof.
-/

import Echr.Reasoning.Articles2to4Defeasible

open Echr.Core.Verdict
open Echr.Reasoning.Articles2to4Defeasible

theorem nc12_false_art2_lethal_force_outside_closed_list :
    let inp : Art2UseOfForceInput :=
      { potentiallyLethalStateForce := .yes
        lawfulActOfWarArt15_2 := .no
        purpose := .propertyProtectionOnly
        purposeFactuallyEstablished := .yes
        actionLawfullyTaken := .yes
        absolutelyNecessary := .yes
        operationProperlyPlannedAndControlled := .yes }
    (evalArt2UseOfForce canonicalStrasbourgReading inp).status = .sat := by
  decide

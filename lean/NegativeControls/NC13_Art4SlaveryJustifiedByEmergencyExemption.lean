/-
  NEGATIVE CONTROL 13 (ECHR Art. 4 § 1 & § 3(c) + Art. 15 § 2):
  Deliberately FALSE legal claim: holding a person in slavery under Article 4 § 1 is
  justified (`.sat`) by the Article 4 § 3(c) emergency or calamity service exemption
  (which legally applies ONLY to Article 4 § 2 forced or compulsory labour) or by an
  Article 15 emergency derogation.
  The Lean 4 kernel MUST reject this proof.
-/

import Echr.Reasoning.Articles2to4Defeasible

open Echr.Core.Verdict
open Echr.Reasoning.Articles2to4Defeasible

theorem nc13_false_art4_slavery_justified_by_emergency_exemption :
    let inp : Art4SubstantiveInput :=
      { conduct := .slavery_4_1
        conductFactuallyEstablished := .yes
        directStatePerpetrationOrComplicity := .yes
        privateActorConduct := .no
        claimedExclusion := .emergencyOrCalamityService_4_3_c
        exclusionConditionsMet := .yes
        art15EmergencyDerogationPleaded := true
        art15DerogationValidated := .yes }
    (evalArt4Substantive canonicalStrasbourgReading inp).status = .sat := by
  decide

/-
  NEGATIVE CONTROL 22 (ECHR Art. 14):
  Deliberately FALSE legal claim: Article 14 produces a standalone violation (`.viol`)
  even when the challenged measure falls completely outside the ambit of any Convention
  or ratified Protocol right (`withinConventionAmbit = .no`).
  The Lean 4 kernel MUST reject this proof.
-/
import Echr.Reasoning.Articles13_14_ProtocolsDefeasible

open Echr.Core.Verdict
open Echr.Reasoning.Articles13_14_ProtocolsDefeasible

theorem nc22_false_art14_standalone_without_ambit :
    (evalArt14 canonicalReading {
      withinConventionAmbit := .no
      substantiveViolationEstablished := .no
      facts := {
        ground := .race
        form := .directAnalogous
        analogousSituationsTreatedDifferently := .yes
        exclusiveOrDecisiveEthnicRacialBasis := .yes
        legitimateAim := .no
        reasonableRelationshipOfProportionality := .no
        veryWeightyReasons := .no
      }
    }).status = .viol := by
  decide

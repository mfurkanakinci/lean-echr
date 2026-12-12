/-
  NEGATIVE CONTROL 21 (ECHR Art. 10 § 2 — Exhaustive Legitimate Aim List):
  Deliberately FALSE legal claim: "the economic well-being of the country" is a
  legitimate aim under Art. 10 § 2 permitting a restriction on freedom of expression
  to be found compliant (.sat). "The economic well-being of the country" appears
  exclusively in Art. 8 § 2 and is omitted from Art. 10 § 2 (as well as Arts. 9 § 2 and 11 § 2).
  The Lean 4 kernel MUST reject this proof.
-/
import Echr.Reasoning.Articles8to11Defeasible

open Echr.Core.Verdict
open Echr.Reasoning.Articles8to11Defeasible

theorem nc21_false_art10_economic_well_being_legitimate_aim :
    (evalArt10 r_wideMargin {
      speechCategory := .commercial
      art17DestructionOfRightsAimed := .no
      broadcastingLicensingMeasure := false
      interference := .yes
      priorRestraintOrChillingCriminalSanction := false
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .economicWellBeingOfCountry
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateMeasure := .yes
      publicWatchdogCompellingReasonsShown := .yes
      ulteriorPurposeArt18 := .no
    }).status = .sat := by
  decide

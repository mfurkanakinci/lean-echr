/-
  NEGATIVE CONTROL 26 (Art. 10 Objective-Only Non-Circularity Lock):
  A caller supplies `pressingSocialNeed := .yes` and `proportionateMeasure := .yes`
  on an Art. 10 interference and attempts to prove that `evalArt10ObjectiveOnly`
  returns `.sat` (rubber-stamping the interference from caller-supplied evaluative booleans).
  The Lean 4 kernel MUST REJECT this claim because `evalArt10ObjectiveOnly` strips all
  evaluative judicial-balancing inputs to `.unknown` and returns `.undet`.
-/

import Echr.Reasoning.Articles8to11Defeasible

open Echr.Core.Verdict
open Echr.Reasoning.Articles8to11Defeasible

theorem nc26_art10_objective_only_coerced_sat_must_fail :
    (evalArt10ObjectiveOnly r_orthodox {
      speechCategory := .artisticOrAcademic
      art17DestructionOfRightsAimed := .no
      broadcastingLicensingMeasure := false
      interference := .yes
      priorRestraintOrChillingCriminalSanction := false
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .protectionOfHealthOrMorals
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateMeasure := .yes
      ulteriorPurposeArt18 := .no
    }).status = .sat := by
  decide

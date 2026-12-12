/-
  NEGATIVE CONTROL 23 (ECHR Protocol 4 Art. 4):
  Deliberately FALSE legal claim: a collective expulsion of aliens without genuine
  individualised examination (and without own-culpable-conduct defeat) can be justified
  as `.sat` by invoking public order, migration pressure, and proportionality.
  The Lean 4 kernel MUST reject this proof.
-/
import Echr.Reasoning.Articles13_14_ProtocolsDefeasible

open Echr.Core.Verdict
open Echr.Reasoning.Articles13_14_ProtocolsDefeasible

theorem nc23_false_p4_art4_collective_expulsion_justified_by_public_order :
    (evalP4Art4 canonicalReading {
      protocolBinding := .boundAtRelevantDate
      isAlien := .yes
      stateJurisdictionExercised := .yes
      expulsionOrPushbackOccurred := .yes
      collectiveMeasureOrGroupNexus := .yes
      genuineIndividualisedExamination := .no
      genuineEffectiveAccessToLawfulEntry := .no
      noCogentReasonsAttributableToStatePreventingLegalEntry := .no
      lackOfIndividualDecisionDueToOwnCulpableConduct := .no
      invokedPublicOrderOrMigrationPressure := true
      claimedProportionality := .yes
    }).status = .sat := by
  decide

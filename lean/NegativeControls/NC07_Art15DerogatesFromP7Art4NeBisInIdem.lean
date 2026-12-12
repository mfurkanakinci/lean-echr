/-
  NEGATIVE CONTROL 07 (ECHR Protocol No. 7 Art. 4 § 3 — Ne Bis In Idem Non-Derogable):
  Deliberately FALSE legal claim: during a war or public emergency threatening the life
  of the nation, with strict exigency and prompt Secretary General notification, a High
  Contracting Party may validly derogate under Article 15 from Protocol No. 7 Article 4
  (right not to be tried or punished twice).
  The Lean 4 kernel MUST reject this proof.
-/
import Echr.Reasoning.DerogationAbuseDefeasible

open Echr.Core.Verdict
open Echr.Reasoning.DerogationAbuseDefeasible

theorem nc07_false_art15_derogates_from_p7_art4_ne_bis_in_idem :
    (evalArt15Derogation r_permissive {
      targetRight := .p7Art4NeBisInIdem
      publicEmergencyThreateningNation := .yes
      isTimeOfWar := .yes
      deathsFromLawfulActsOfWarIHL := .no
      involvesDeathPenalty := .no
      stateRatifiedP6 := true
      stateRatifiedP7 := true
      stateRatifiedP13 := true
      strictlyRequiredByExigencies := .yes
      unjustifiablyDiscriminatory := .no
      consistentWithOtherIntlLaw := .yes
      noticeToSecretaryGeneral := .promptAndComplete
    }).verdict.status = .sat := by
  decide

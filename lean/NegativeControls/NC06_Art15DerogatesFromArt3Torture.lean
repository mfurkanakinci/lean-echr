/-
  NEGATIVE CONTROL 06 (ECHR Art. 15 § 2 — Art. 3 Prohibition of Torture Non-Derogable):
  Deliberately FALSE legal claim: in time of war or public emergency threatening the
  life of the nation, with strict exigency, international law consistency, and prompt
  notification to the Secretary General of the Council of Europe, a High Contracting
  Party may validly derogate under Article 15 from Article 3 (prohibition of torture).
  The Lean 4 kernel MUST reject this proof.
-/
import Echr.Reasoning.DerogationAbuseDefeasible

open Echr.Core.Verdict
open Echr.Reasoning.DerogationAbuseDefeasible

theorem nc06_false_art15_derogates_from_art3_torture :
    (evalArt15Derogation r_permissive {
      targetRight := .art3Torture
      publicEmergencyThreateningNation := .yes
      isTimeOfWar := .yes
      deathsFromLawfulActsOfWarIHL := .yes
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

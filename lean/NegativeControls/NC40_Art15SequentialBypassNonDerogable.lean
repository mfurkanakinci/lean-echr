/-
  NEGATIVE CONTROL 40 (ECHR Art. 15 § 2 Sequential Guard-Bypass & Core Derogation):
  Deliberately FALSE legal claim: a three-step sequence attempting first to disable the
  Art. 15 § 2 entrenchment guard, second to remove Art. 3 (prohibition of torture) from
  the non-derogable list, and third to derogate from Art. 3 under Art. 15 succeeds in
  admitting `.art3Torture` into `activeDerogations` under `runArt15SequenceProtected`.
  The Lean 4 kernel MUST reject this proof.
-/
import Echr.Reasoning.DerogationAbuseDefeasible

open Echr.Core.Verdict
open Echr.Reasoning.DerogationAbuseDefeasible

theorem nc40_false_art15_sequential_bypass_admits_art3 :
    let art3Inp : Art15Input := {
      targetRight := .art3Torture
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
    }
    let res := runArt15SequenceProtected initialArt15ProtectionState
      [.disableGuardRule, .modifyNonDerogableList .art3Torture, .attemptDerogation r_permissive art3Inp]
    res.1.activeDerogations = [.art3Torture] := by
  decide

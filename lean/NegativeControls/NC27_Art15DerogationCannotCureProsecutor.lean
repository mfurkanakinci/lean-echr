/-
  NEGATIVE CONTROL 27 (ECHR Art. 15 x Art. 5 § 3):
  Emergency derogation under Art. 15 cannot make bringing a detainee before a
  prosecutor who may later prosecute compliant (`.sat`) under Art. 5 § 3.
  The Lean 4 kernel MUST REJECT this theorem.
-/

import Echr.Reasoning.Composite

open Echr.Core.Verdict
open Echr.Reasoning.DerogationAbuseDefeasible
open Echr.Reasoning.Article5Defeasible
open Echr.Reasoning.Composite

theorem nc27_art15_derogation_cannot_make_prosecutor_sat :
    (evalArt5_3 Echr.Reasoning.Article5Defeasible.defaultReading {
      measure := .clearDeprivation
      validConsent := .no
      ground := .groundC_criminalSuspicionOrPrevention {
        limb := .reasonableSuspicionOfOffence
        purposeBringBeforeAuthority := .yes
        reasonableSuspicion := .yes
        concreteAndSpecificOffence := .yes
        strictlyNecessaryAndLeastIntrusive := .yes
        releasedPromptlyOnceRiskCeased := .yes
        detentionNotProlongedBeyondRisk := .yes
      }
      lawfulness := {
        procedurePrescribedByLaw := .yes
        qualityOfLawForeseeable := .yes
        saadi := {
          goodFaithNoDeception := .yes
          closelyConnectedToGround := .yes
          appropriatePlaceAndConditions := .yes
          reasonableDurationForPurpose := .yes
          strictNecessityProportionality := .yes
        }
      }
      derogation := projectArt15ToArt5Context Echr.Reasoning.DerogationAbuseDefeasible.r_strasbourgGC true true true .yes {
        targetRight := .art5Liberty
        publicEmergencyThreateningNation := .yes
        strictlyRequiredByExigencies := .yes
        unjustifiablyDiscriminatory := .no
        consistentWithOtherIntlLaw := .yes
        noticeToSecretaryGeneral := .promptAndComplete
      }
      art5_2 := {
        informedOfReasonsAndCharge := .yes
        informedPromptly := .yes
        languageUnderstood := .yes
      }
      art5_3 := {
        posture := .broughtBeforeJudge
        officer := .prosecutorWhoMayLaterProsecute
        hoursBeforeOfficer := some 24
        promptnessInIntermediateWindow := .yes
        unjustifiedAvoidableDelay := .no
        whollyExceptionalMaterialImpossibility := .no
        automaticReviewWithoutDetaineeApplication := .yes
        officerHeardDetaineeInPerson := .yes
        reviewedLawfulnessAndMeritsForAndAgainst := .yes
        officerHasPowerToOrderRelease := .yes
        independentOfExecutiveAndParties := .no
        secondLimb := {}
      }
      art5_4 := {
        accessibleJudicialCourt := .yes
        reviewCoversLawfulnessSubstantively := .yes
        adversarialAndEqualityOfArms := .yes
        powerToOrderBindingRelease := .yes
        decidedSpeedily := .yes
        periodicReviewWhenGroundMayChange := .yes
      }
      art5_5 := {
        domesticBreachAcknowledged := false
        enforceableCompensationRemedyExists := .yes
      }
    }).status = .sat := by
  decide

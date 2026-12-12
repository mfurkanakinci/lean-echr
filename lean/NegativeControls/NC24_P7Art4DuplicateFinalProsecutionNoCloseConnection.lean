/-
  NEGATIVE CONTROL 24 (ECHR Protocol 7 Art. 4):
  Deliberately FALSE legal claim: a duplicate criminal prosecution for substantially
  the same facts after a final acquittal/conviction, with neither P7 Art. 4 § 2
  reopening nor an A and B v. Norway close connection in substance and time, can be
  justified as `.sat` via different domestic legal classification or Art. 15 derogation.
  The Lean 4 kernel MUST reject this proof.
-/
import Echr.Reasoning.Articles13_14_ProtocolsDefeasible

open Echr.Core.Verdict
open Echr.Reasoning.Articles13_14_ProtocolsDefeasible

theorem nc24_false_p7_art4_duplicate_final_prosecution_no_close_connection :
    (evalP7Art4 canonicalReading {
      protocolBinding := .boundAtRelevantDate
      sameStateJurisdiction := .yes
      firstProceedingCriminalEngel := .yes
      secondProceedingCriminalEngel := .yes
      firstDecisionFinal := .yes
      sameOrSubstantiallySameFacts := .yes
      duplicateTrialOrPunishment := .yes
      differentDomesticLegalClassification := true
      reopeningInAccordanceWithLaw := .no
      newFactsOrFundamentalDefectAffectingOutcome := .no
      dualProceedingsCloseConnectionSubstanceAndTime := .no
      art15EmergencyDerogationInvoked := true
    }).status = .sat := by
  decide

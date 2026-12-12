import Echr.Reasoning.Articles6and7Defeasible

/-! NEGATIVE CONTROL 16 (ECHR Art. 7 § 1, Art. 15 § 2):
Deliberately FALSE legal claim: imposing a retroactively heavier penalty (180 months)
than the maximum penalty applicable at the time the criminal offence was committed
(120 months) — even when a State invokes an Art. 15 state-of-emergency derogation —
is compliant (`.sat`) under Article 7 ECHR.
The Lean 4 kernel MUST reject this proof. -/

open Echr.Reasoning.Articles6and7Defeasible
open Echr.Core.Verdict

theorem nc16_false_art7_retroactive_heavier_penalty_compliant :
    (evalArt7 r_canonical {
      criminalConvictionOrPenaltyImposed := .yes
      offenceDefinedByNationalOrIntlLawAtCommission := .yes
      offenceAccessibleAndForeseeableAtCommission := .yes
      retroactiveExtensionByAnalogy := .no
      penaltyApplicableAtCommission := 120
      penaltyImposed := 180
      retroactivePenaltyRedefinitionDetrimental := .no
      stateOfEmergencyDerogationInvoked := true
    }).status = .sat := by
  decide

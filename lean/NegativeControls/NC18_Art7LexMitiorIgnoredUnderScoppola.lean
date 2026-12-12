import Echr.Reasoning.Articles6and7Defeasible

/-! NEGATIVE CONTROL 18 (ECHR Art. 7 § 1, Scoppola v. Italy No. 2 [GC]):
Deliberately FALSE legal claim: under the canonical *Scoppola v. Italy (no. 2)* [GC]
reading (`r_canonical`), ignoring a milder criminal law enacted between commission of
the offence and final judgment (imposing 600 scale units instead of the intervening
milder 360-unit penalty) satisfies Article 7 § 1 (`.sat`).
The Lean 4 kernel MUST reject this proof. -/

open Echr.Reasoning.Articles6and7Defeasible
open Echr.Core.Verdict

theorem nc18_false_art7_lex_mitior_ignored_under_scoppola :
    (evalArt7 r_canonical {
      criminalConvictionOrPenaltyImposed := .yes
      offenceDefinedByNationalOrIntlLawAtCommission := .yes
      offenceAccessibleAndForeseeableAtCommission := .yes
      retroactiveExtensionByAnalogy := .no
      penaltyApplicableAtCommission := 600
      penaltyImposed := 600
      retroactivePenaltyRedefinitionDetrimental := .no
      milderLawEnactedBeforeFinalJudgment := true
      milderLawPenalty := some 360
    }).status = .sat := by
  decide

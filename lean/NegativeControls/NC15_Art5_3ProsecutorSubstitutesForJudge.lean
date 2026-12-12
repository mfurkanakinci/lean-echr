/-
  NEGATIVE CONTROL 15 (ECHR Art. 5 § 3 Judicial Officer Independence):
  Deliberately FALSE legal claim: a public prosecutor who may later prosecute
  an Art. 5 § 1(c) detainee substitutes for an independent judge or judicial
  officer under Article 5 § 3 (*Huber v. Switzerland*, *Schiesser*).
  The Lean 4 kernel MUST reject this proof.
-/
import Echr.Reasoning.Article5Defeasible

open Echr.Core.Verdict
open Echr.Reasoning.Article5Defeasible

theorem nc15_false_prosecutor_substitutes_for_judge_art5_3 :
    (evalArt5_3 defaultReading prosecutorSubstitutesForJudgeCase).status = .sat := by
  decide

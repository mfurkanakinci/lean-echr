/-
  NEGATIVE CONTROL 08 (ECHR Art. 18 — Predominant Ulterior Purpose Prohibition):
  Deliberately FALSE legal claim: under Merabishvili v. Georgia [GC], a restriction on
  Article 5 liberty pursuing a plurality of purposes where the ulterior political purpose
  is predominant is nonetheless compliant with Article 18 because a Convention-prescribed
  purpose was also present and Article 5 taken alone was not breached.
  The Lean 4 kernel MUST reject this proof.
-/
import Echr.Reasoning.DerogationAbuseDefeasible

open Echr.Core.Verdict
open Echr.Reasoning.DerogationAbuseDefeasible

theorem nc08_false_art18_predominant_ulterior_purpose_compliant :
    (evalArt18UlteriorPurpose r_strict {
      underlyingRight := some .art5Liberty
      restrictionImposed := .yes
      underlyingRightBreachedAlone := .no
      purposeProfile := .pluralityUlteriorPredominant
    }).verdict.status = .sat := by
  decide

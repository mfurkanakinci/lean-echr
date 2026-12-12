/-
  NEGATIVE CONTROL 20 (ECHR Art. 9 § 2 — Nolan and K. v. Russia):
  Deliberately FALSE legal claim: "national security" is a permitted legitimate aim
  under Art. 9 § 2 allowing a State to justify a restriction on manifesting religion
  or beliefs (forum externum) as compliant (.sat). Unlike Arts. 8 § 2, 10 § 2, and
  11 § 2, Art. 9 § 2 deliberately omits "national security" (Nolan and K. v. Russia, § 73).
  The Lean 4 kernel MUST reject this proof.
-/
import Echr.Reasoning.Articles8to11Defeasible

open Echr.Core.Verdict
open Echr.Reasoning.Articles8to11Defeasible

theorem nc20_false_art9_2_national_security_legitimate_aim :
    (evalArt9 r_wideMargin {
      dimension := .forumExternum .practice
      cogencySeriousnessCohesion := .yes
      interferenceOrCoercion := .yes
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .nationalSecurity
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateMeasure := .yes
      concreteThirdPartyHarmShown := .yes
      concreteSafetyOrHealthRisk := .yes
      ulteriorPurposeArt18 := .no
    }).status = .sat := by
  decide

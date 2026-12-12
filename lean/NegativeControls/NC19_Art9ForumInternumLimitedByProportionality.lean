/-
  NEGATIVE CONTROL 19 (ECHR Art. 9 § 1 — Forum Internum Absoluteness):
  Deliberately FALSE legal claim: State coercion of an individual's forum internum
  (holding or changing thought, conscience, or religion) can be justified as compliant
  (.sat) under Art. 9 § 2 when prescribed by law, pursuing public safety, and
  proportionate. Under Art. 9 § 1 (Kokkinakis v. Greece; Ivanova v. Bulgaria),
  forum internum is strictly absolute and Art. 9 § 2 limitations never apply.
  The Lean 4 kernel MUST reject this proof.
-/
import Echr.Reasoning.Articles8to11Defeasible

open Echr.Core.Verdict
open Echr.Reasoning.Articles8to11Defeasible

theorem nc19_false_art9_forum_internum_limited_by_proportionality :
    (evalArt9 r_wideMargin {
      dimension := .forumInternum
      cogencySeriousnessCohesion := .yes
      interferenceOrCoercion := .yes
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .publicSafety
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateMeasure := .yes
      concreteThirdPartyHarmShown := .yes
      concreteSafetyOrHealthRisk := .yes
      ulteriorPurposeArt18 := .no
    }).status = .sat := by
  decide

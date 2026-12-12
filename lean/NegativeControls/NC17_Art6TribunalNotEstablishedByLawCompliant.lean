import Echr.Reasoning.Articles6and7Defeasible

/-! NEGATIVE CONTROL 17 (ECHR Art. 6 § 1, Gudmundur Andri Astradsson v. Iceland [GC]):
Deliberately FALSE legal claim: a judicial panel constituted through a manifest breach
of a fundamental domestic judicial-appointment rule, without effective domestic court
review and redress of the Convention issue (*Ástráðsson* three-step threshold fully met),
satisfies Art. 6 § 1 "tribunal established by law" (`.sat`).
The Lean 4 kernel MUST reject this proof. -/

open Echr.Reasoning.Articles6and7Defeasible
open Echr.Core.Verdict

theorem nc17_false_art6_tribunal_not_established_by_law_compliant :
    (evalArt6TribunalEstablishedByLaw r_canonical {
      statutoryLegalBasisExists := .yes
      manifestBreachOfDomesticLaw := .yes
      breachPertainsToFundamentalRule := .yes
      effectiveDomesticReviewAndRedress := .no
    }).status = .sat := by
  decide

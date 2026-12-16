import Echr.Reasoning.ObligationSpectrum

/-!
# NC41 — False Legal Claim: Satisfying Respect Prohibitions Implies Satisfying Protect & Fulfil Duties

A purely passive State abstains from unlawful lethal force, torture, and negative Art. 8
interference, yet violates triggered positive obligations (*Osman* Art. 2 protection,
Art. 13 effective domestic remedy, and Art. 46 § 1 judgment execution).
This negative control asserts the FALSE claim that satisfying `.respect` guarantees
`.protect` compliance for every `StateConduct` within jurisdiction.
Lean 4 MUST reject this file.
-/

open Echr.Core
open Echr.Core.Verdict
open Echr.Reasoning.ObligationSpectrum

theorem false_claim_respect_implies_protect_and_fulfil_compliance :
    ∀ sc : StateConduct,
      (evalObligationTier .respect sc).verdict.status = .sat →
      (evalObligationTier .protect sc).verdict.status = .sat ∧
      (evalObligationTier .fulfil sc).verdict.status = .sat := by
  intro sc _
  exact ⟨rfl, rfl⟩

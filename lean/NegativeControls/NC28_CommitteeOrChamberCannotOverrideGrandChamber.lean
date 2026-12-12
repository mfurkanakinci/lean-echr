/-
  Negative Control NC28:
  Neither a 3-judge Committee (Art. 28 § 1(b)) nor a 7-judge Chamber (Art. 30 / Rule 72 § 2)
  can supersede a Grand Chamber or pre-Protocol 11 Plenary Court precedent.
  This file MUST FAIL compilation at the Lean 4 kernel because the claim is false.
-/
import Echr.Core.Authority

open Echr.Core.Authority

theorem nc28_committee_or_chamber_overrides_grand_chamber_false :
    resolvePrecedentAuthority
      ⟨.committee, .grandChamber, some ⟨2024, 5, 1⟩, some ⟨2008, 11, 27⟩,
        .judgment, .judgment, .no, .unknownProceeding, .unknown, .yes⟩ = .supersedes ∨
    resolvePrecedentAuthority
      ⟨.chamber, .grandChamber, some ⟨2024, 5, 1⟩, some ⟨2008, 11, 27⟩,
        .judgment, .judgment, .no, .unknownProceeding, .unknown, .yes⟩ = .supersedes ∨
    resolvePrecedentAuthority
      ⟨.chamber, .plenaryCourt, some ⟨2024, 5, 1⟩, some ⟨1989, 7, 7⟩,
        .judgment, .judgment, .no, .unknownProceeding, .unknown, .yes⟩ = .supersedes := by
  decide

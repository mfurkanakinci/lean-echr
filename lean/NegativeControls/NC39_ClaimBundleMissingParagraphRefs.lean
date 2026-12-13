import Echr.ClaimBundle

/-!
# Negative Control NC39: Claim Bundle With Empty `paragraphRefs` Cannot Pass Verification

Verifies that the Lean 4 kernel REJECTS any claim that a proof-carrying ECHR
claim bundle with an empty `paragraphRefs := []` list is accepted by
`verifyEchrProvenance`.
-/

open Echr.ClaimBundle

theorem nc39_claim_bundle_empty_paragraph_refs_accepted :
    let sha := "ee048c06255f6869e49c125472d5910f5ef7829e125708f1bbd727aa7304bf36"
    let prov : EchrBundleProvenance := {
      schemaVersion := "1.0.0",
      bundleId := "FORGED-NC39",
      claimKind := .art15Derogation,
      ruleModule := "Echr.Reasoning.DerogationAbuseDefeasible",
      ruleTheorem := "art15_strictly_non_derogable_always_violates",
      counterRuleOrAuthorityNote := "ECHR Art. 15 § 2 non-derogable core",
      anchors := [{
        sourceId := "convention_eng",
        sourceVersion := "2026-12-12",
        sourceSha256 := sha,
        provisionOrHudocRef := "Art.15",
        paragraphRefs := [],
        verbatimSpan := "No derogation from Article 2, except in respect of deaths resulting from lawful acts of war, or from Articles 3, 4 (paragraph 1) and 7 shall be made under this provision.",
        spanSha256 := sha
      }]
    }
    (verifyEchrProvenance prov).isOk = true := by
  decide

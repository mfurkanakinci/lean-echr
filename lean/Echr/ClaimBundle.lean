/-
  Echr.ClaimBundle — Offline Proof-Carrying Legal Claim Bundles for ECHR

  A self-contained, zero-default JSON artifact packaging:
    1. Textual provenance anchors (`EchrAnchor`): pinned source ID, source version,
       64-hex source SHA-256, Convention provision or HUDOC item reference,
       non-empty `paragraphRefs`, non-blank `verbatimSpan` (rejecting ASCII and
       Unicode whitespace/NBSP/ZWSP), and 64-hex `spanSha256`.
    2. Authoritative kernel rule reference `(ruleModule, ruleTheorem)` checked
       against `registeredEchrRuleRefs` (every entry is a verified Lean 4 theorem
       in this repository) plus an explicit `counterRuleOrAuthorityNote`.
    3. Structured `premises` and `assertedVerdict`, replayed strictly through
       compiled `Echr.Verify.runVerifyJson` (for `art35_timelimit`, `art15_derogation`,
       `precedent_authority`, `precedent_constraint`) or
       `Echr.Core.ReadingInvariance.runReadingInvarianceJson` (for
       `reading_invariant_precedent`).

  Scope note:
    Lean 4 proves the fail-closed provenance invariants and deterministic kernel
    verdict derivation. Cryptographic SHA-256 verification and exact verbatim
    substring membership against committed offline source files are enforced in
    Stage 1 by `tools/verify_claim_bundles.py`. Verbatim span membership certifies
    textual provenance only, NOT semantic legal support or ground-truth facts.
-/

import Lean.Data.Json
import Echr.Verify
import Echr.Core.ReadingInvariance

namespace Echr.ClaimBundle

open Lean

/-! ### 1. Pure Kernel Provenance & Verdict Structures -/

inductive EchrClaimKind where
  | art35Timelimit
  | art15Derogation
  | precedentAuthority
  | precedentConstraint
  | readingInvariantPrecedent
  deriving Repr, DecidableEq, BEq

def EchrClaimKind.toCode : EchrClaimKind → String
  | .art35Timelimit            => "art35_timelimit"
  | .art15Derogation           => "art15_derogation"
  | .precedentAuthority        => "precedent_authority"
  | .precedentConstraint       => "precedent_constraint"
  | .readingInvariantPrecedent => "reading_invariant_precedent"

def EchrClaimKind.fromCode? : String → Option EchrClaimKind
  | "art35_timelimit"             => some .art35Timelimit
  | "art15_derogation"            => some .art15Derogation
  | "precedent_authority"         => some .precedentAuthority
  | "precedent_constraint"        => some .precedentConstraint
  | "reading_invariant_precedent" => some .readingInvariantPrecedent
  | _                             => none

structure EchrAnchor where
  sourceId            : String
  sourceVersion       : String
  sourceSha256        : String
  provisionOrHudocRef : String
  paragraphRefs       : List String
  verbatimSpan        : String
  spanSha256          : String
  deriving Repr, DecidableEq, BEq

structure EchrBundleProvenance where
  schemaVersion              : String
  bundleId                   : String
  claimKind                  : EchrClaimKind
  ruleModule                 : String
  ruleTheorem                : String
  counterRuleOrAuthorityNote : String
  anchors                    : List EchrAnchor
  deriving Repr, DecidableEq, BEq

inductive EchrBundleError where
  | invalidSchemaVersion (got : String)
  | emptyBundleId
  | emptyRuleRef
  | unregisteredRuleReference (ruleModule : String) (ruleTheorem : String)
  | emptyCounterRuleNote
  | emptyAnchors
  | malformedAnchorField (idx : Nat) (field : String)
  | emptyParagraphRefs (idx : Nat)
  | invalidSha256Format (idx : Nat) (field : String)
  | emptyVerbatimSpan (idx : Nat)
  | missingOrInvalidPremises (detail : String)
  | verdictContradicted (asserted : String) (derived : String)
  deriving Repr, DecidableEq, BEq

def EchrBundleError.toCode : EchrBundleError → String
  | .invalidSchemaVersion _      => "invalid_schema_version"
  | .emptyBundleId               => "empty_bundle_id"
  | .emptyRuleRef                => "empty_rule_reference"
  | .unregisteredRuleReference _ _ => "unregistered_rule_reference"
  | .emptyCounterRuleNote        => "empty_counter_rule_note"
  | .emptyAnchors                => "empty_anchors"
  | .malformedAnchorField _ _    => "malformed_anchor_field"
  | .emptyParagraphRefs _        => "empty_paragraph_refs"
  | .invalidSha256Format _ _     => "invalid_sha256_format"
  | .emptyVerbatimSpan _         => "empty_verbatim_span"
  | .missingOrInvalidPremises _  => "missing_or_invalid_premises"
  | .verdictContradicted _ _     => "verdict_contradicted"

/-! ### 2. Kernel-Reducible Helpers & Authoritative Theorem Registry -/

def isHexLowerChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def isHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all isHexLowerChar

/-- Kernel-reducible whitespace predicate covering ASCII and Unicode spaces/NBSP/ZWSP. -/
def isWhitespaceChar (c : Char) : Bool :=
  let n := c.toNat
  c == ' ' || c == '\t' || c == '\n' || c == '\r' ||
  n == 0x0B || n == 0x0C || n == 0x85 || n == 0xA0 || n == 0x1680 ||
  (0x2000 ≤ n && n ≤ 0x200B) || n == 0x2028 || n == 0x2029 ||
  n == 0x202F || n == 0x205F || n == 0x3000 || n == 0xFEFF

def isBlank (s : String) : Bool :=
  s.toList.all isWhitespaceChar

/-- Authoritative allowlist of `(claimKind, ruleModule, ruleTheorem)` triples
    verified in this repository. Prevents both unregistered theorem citations and
    cross-kind theorem mismatches (e.g. citing ReadingInvariance on Art. 35). -/
def registeredEchrRuleRefs : List (EchrClaimKind × String × String) :=
  [ (.art35Timelimit, "Echr.Reasoning.AdmissibilityDefeasible", "regimeMonths_pre_p15_is_six")
  , (.art35Timelimit, "Echr.Reasoning.AdmissibilityDefeasible", "regimeMonths_post_p15_is_four")
  , (.art35Timelimit, "Echr.Reasoning.AdmissibilityDefeasible", "computeTimeLimitDeadline_uses_regimeMonths_post_p15")
  , (.art35Timelimit, "Echr.Reasoning.AdmissibilityDefeasible", "computeTimeLimitDeadline_uses_regimeMonths_pre_p15")
  , (.art15Derogation, "Echr.Reasoning.DerogationAbuseDefeasible", "art15_strictly_non_derogable_always_violates")
  , (.art15Derogation, "Echr.Reasoning.DerogationAbuseDefeasible", "art4_1_vs_art4_2_derogability_distinction")
  , (.art15Derogation, "Echr.Core.DerogationRegister", "nonDerogable_ref_always_flagged")
  , (.art15Derogation, "Echr.Core.DerogationRegister", "greece_denunciation_gap_never_bound")
  , (.precedentAuthority, "Echr.Core.Authority", "advisory_opinion_never_legally_binding_override")
  , (.precedentAuthority, "Echr.Core.Authority", "committee_never_supersedes_any_precedent")
  , (.precedentAuthority, "Echr.Core.Authority", "chamber_never_supersedes_supreme_court")
  , (.precedentAuthority, "Echr.Core.Authority", "chamber_split_never_auto_resolves")
  , (.precedentConstraint, "Echr.Core.Precedent", "evalAt_temporal_no_future_leakage_case")
  , (.precedentConstraint, "Echr.Core.Precedent", "evalAt_temporal_no_future_leakage_departure")
  , (.readingInvariantPrecedent, "Echr.Core.ReadingInvariance", "readingInvariant_soundness")
  , (.readingInvariantPrecedent, "Echr.Core.ReadingInvariance", "readingInvariant_sensitive_separates")
  , (.readingInvariantPrecedent, "Echr.Core.ReadingInvariance", "readingInvariant_no_future_leakage")
  ]

def isRegisteredEchrRuleRef (kind : EchrClaimKind) (ruleModule ruleTheorem : String) : Bool :=
  registeredEchrRuleRefs.any (fun p => p.1 == kind && p.2.1 == ruleModule && p.2.2 == ruleTheorem)

/-- Authoritative pinned source metadata ledger `(sourceId, sourceVersion, sourceSha256)`
    mirroring `formalisation.json`. Rejects unknown source IDs, tampered versions, and
    mismatched source SHA-256 digests directly inside the Lean 4 kernel even when
    `lake exe echr verify-bundle --stdin` is invoked standalone. -/
def pinnedEchrSourceLedger : List (String × String × String) :=
  [ ("convention_eng", "2026-12-12", "ee048c06255f6869e49c125472d5910f5ef7829e125708f1bbd727aa7304bf36")
  , ("convention_fra", "2026-12-13", "a7c7c6617d9d95aaa81395c5f2bab4b243695354225d4a20f84c4c7820f2a007")
  , ("coe_art15_ukraine_2022_jj9325c", "2026-12-13", "db5de3398fe95cdae015a38c4cb09d325876ee59f6801318c68f74643bec11b8")
  ]

def isPinnedEchrSourceAnchor (sourceId sourceVersion sourceSha256 : String) : Bool :=
  pinnedEchrSourceLedger.any (fun p => p.1 == sourceId && p.2.1 == sourceVersion && p.2.2 == sourceSha256)

def verifyAnchor (idx : Nat) (a : EchrAnchor) : Except EchrBundleError Unit :=
  if isBlank a.sourceId then .error (.malformedAnchorField idx "sourceId")
  else if isBlank a.sourceVersion then .error (.malformedAnchorField idx "sourceVersion")
  else if !isHex64 a.sourceSha256 then .error (.invalidSha256Format idx "sourceSha256")
  else if !isPinnedEchrSourceAnchor a.sourceId a.sourceVersion a.sourceSha256 then
    .error (.malformedAnchorField idx "unpinned_or_mismatched_source_metadata")
  else if isBlank a.provisionOrHudocRef then .error (.malformedAnchorField idx "provisionOrHudocRef")
  else if a.paragraphRefs.isEmpty || a.paragraphRefs.any isBlank then .error (.emptyParagraphRefs idx)
  else if isBlank a.verbatimSpan then .error (.emptyVerbatimSpan idx)
  else if !isHex64 a.spanSha256 then .error (.invalidSha256Format idx "spanSha256")
  else .ok ()

def verifyAnchorsAux : Nat → List EchrAnchor → Except EchrBundleError Unit
  | _, [] => .ok ()
  | idx, a :: rest =>
    match verifyAnchor idx a with
    | .error e => .error e
    | .ok () => verifyAnchorsAux (idx + 1) rest

def verifyEchrProvenance (p : EchrBundleProvenance) : Except EchrBundleError Unit :=
  if p.schemaVersion != "1.0.0" then .error (.invalidSchemaVersion p.schemaVersion)
  else if isBlank p.bundleId then .error .emptyBundleId
  else if isBlank p.ruleModule || isBlank p.ruleTheorem then .error .emptyRuleRef
  else if !isRegisteredEchrRuleRef p.claimKind p.ruleModule p.ruleTheorem then
    .error (.unregisteredRuleReference p.ruleModule p.ruleTheorem)
  else if isBlank p.counterRuleOrAuthorityNote then .error .emptyCounterRuleNote
  else if p.anchors.isEmpty then .error .emptyAnchors
  else verifyAnchorsAux 0 p.anchors

def verifyEchrClaimCore (p : EchrBundleProvenance) (derivedOpt : Option String) (asserted : String) :
    Except EchrBundleError String :=
  match verifyEchrProvenance p with
  | .error e => .error e
  | .ok () =>
    if isBlank asserted then
      .error (.missingOrInvalidPremises "empty_asserted_verdict")
    else
      match derivedOpt with
      | none => .error (.missingOrInvalidPremises "kernel_derivation_failed")
      | some derived =>
        if derived == asserted then .ok derived
        else .error (.verdictContradicted asserted derived)

/-! ### 3. Universal Fail-Closed Lean 4 Kernel Theorems (11 Theorems) -/

theorem isHex64_implies_length_64 (s : String) (h : isHex64 s = true) : s.length = 64 := by
  unfold isHex64 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem verifyEchrProvenance_rejects_bad_schema (p : EchrBundleProvenance)
    (h : p.schemaVersion ≠ "1.0.0") :
    verifyEchrProvenance p = .error (.invalidSchemaVersion p.schemaVersion) := by
  unfold verifyEchrProvenance
  have hne : (p.schemaVersion != "1.0.0") = true := by
    simp [bne_iff_ne, h]
  simp [hne]

theorem verifyEchrProvenance_rejects_empty_anchors (p : EchrBundleProvenance)
    (h : p.anchors = []) :
    (verifyEchrProvenance p).isOk = false := by
  unfold verifyEchrProvenance
  rw [h]
  repeat' (split <;> try rfl)

private theorem verifyAnchorsAux_error_of_head (idx : Nat) (a : EchrAnchor) (rest : List EchrAnchor)
    (hErr : (verifyAnchor idx a).isOk = false) :
    (verifyAnchorsAux idx (a :: rest)).isOk = false := by
  unfold verifyAnchorsAux
  cases hv : verifyAnchor idx a with
  | error _ => rfl
  | ok _ => simp [hv, Except.isOk, Except.toBool] at hErr

theorem verifyEchrProvenance_rejects_empty_paragraph_refs (p : EchrBundleProvenance)
    (a : EchrAnchor) (rest : List EchrAnchor)
    (hA : p.anchors = a :: rest)
    (hP : a.paragraphRefs = []) :
    (verifyEchrProvenance p).isOk = false := by
  have hHead : (verifyAnchor 0 a).isOk = false := by
    unfold verifyAnchor
    rw [hP]
    repeat' (split <;> try rfl)
  unfold verifyEchrProvenance
  rw [hA]
  repeat' (split <;> try rfl)
  exact verifyAnchorsAux_error_of_head 0 a rest hHead

theorem verifyEchrProvenance_rejects_unregistered_rule (p : EchrBundleProvenance)
    (h : isRegisteredEchrRuleRef p.claimKind p.ruleModule p.ruleTheorem = false) :
    (verifyEchrProvenance p).isOk = false := by
  unfold verifyEchrProvenance
  rw [h]
  repeat' (split <;> try rfl)

theorem verifyEchrProvenance_rejects_unpinned_source (p : EchrBundleProvenance)
    (a : EchrAnchor) (rest : List EchrAnchor)
    (hA : p.anchors = a :: rest)
    (hUnpinned : isPinnedEchrSourceAnchor a.sourceId a.sourceVersion a.sourceSha256 = false) :
    (verifyEchrProvenance p).isOk = false := by
  have hHead : (verifyAnchor 0 a).isOk = false := by
    unfold verifyAnchor
    rw [hUnpinned]
    repeat' (split <;> try rfl)
  unfold verifyEchrProvenance
  rw [hA]
  repeat' (split <;> try rfl)
  exact verifyAnchorsAux_error_of_head 0 a rest hHead

theorem verifyEchrProvenance_rejects_bad_sha256 (p : EchrBundleProvenance)
    (a : EchrAnchor) (rest : List EchrAnchor)
    (hA : p.anchors = a :: rest)
    (hBad : isHex64 a.sourceSha256 = false ∨ isHex64 a.spanSha256 = false) :
    (verifyEchrProvenance p).isOk = false := by
  have hHead : (verifyAnchor 0 a).isOk = false := by
    unfold verifyAnchor
    rcases hBad with hS | hP
    · rw [hS]
      repeat' (split <;> try rfl)
    · rw [hP]
      repeat' (split <;> try rfl)
  unfold verifyEchrProvenance
  rw [hA]
  repeat' (split <;> try rfl)
  exact verifyAnchorsAux_error_of_head 0 a rest hHead

theorem verifyEchrProvenance_rejects_empty_span (p : EchrBundleProvenance)
    (a : EchrAnchor) (rest : List EchrAnchor)
    (hA : p.anchors = a :: rest)
    (hSpan : isBlank a.verbatimSpan = true) :
    (verifyEchrProvenance p).isOk = false := by
  have hHead : (verifyAnchor 0 a).isOk = false := by
    unfold verifyAnchor
    rw [hSpan]
    repeat' (split <;> try rfl)
  unfold verifyEchrProvenance
  rw [hA]
  repeat' (split <;> try rfl)
  exact verifyAnchorsAux_error_of_head 0 a rest hHead

theorem verifyEchrClaimCore_accepted_iff (p : EchrBundleProvenance)
    (derivedOpt : Option String) (asserted : String) :
    (verifyEchrClaimCore p derivedOpt asserted).isOk = true ↔
      (verifyEchrProvenance p).isOk = true ∧
      isBlank asserted = false ∧
      derivedOpt = some asserted := by
  unfold verifyEchrClaimCore
  cases hp : verifyEchrProvenance p with
  | error e =>
    simp [Except.isOk, Except.toBool]
  | ok u =>
    cases u
    simp only [Except.isOk, Except.toBool]
    cases hb : isBlank asserted with
    | true =>
      simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases derivedOpt with
      | none =>
        simp
      | some d =>
        by_cases heq : d = asserted
        · subst heq; simp
        · have hbeq : (d == asserted) = false := beq_false_of_ne heq
          simp [hbeq, heq]

theorem verifyEchrClaimCore_missing_premise_never_accepted (p : EchrBundleProvenance)
    (asserted : String) :
    (verifyEchrClaimCore p none asserted).isOk = false := by
  unfold verifyEchrClaimCore
  cases verifyEchrProvenance p with
  | error _ => rfl
  | ok _ =>
    cases isBlank asserted <;> rfl

theorem verifyEchrClaimCore_contradicted_rejected (p : EchrBundleProvenance)
    (derived asserted : String) (hNe : derived ≠ asserted) :
    (verifyEchrClaimCore p (some derived) asserted).isOk = false := by
  unfold verifyEchrClaimCore
  cases verifyEchrProvenance p with
  | error _ => rfl
  | ok _ =>
    cases isBlank asserted with
    | true => rfl
    | false =>
      have hbeq : (derived == asserted) = false := beq_false_of_ne hNe
      simp [hbeq, Except.isOk, Except.toBool]

/-! ### 4. JSON Deserialization & Live Kernel Replay (`lake exe echr verify-bundle --stdin`) -/

private def rejectUnknownKeys (j : Json) (allowed : List String) : Except String Unit := do
  match j with
  | Json.obj kvs =>
    for (k, _) in kvs.toList do
      if !allowed.contains k then
        .error s!"unknown_or_unsupported_field:{k}"
  | _ => .error "expected_json_object"

private def reqStr (j : Json) (k : String) : Except String String := do
  match j.getObjVal? k with
  | .ok (Json.str s) => .ok s
  | .ok _ => .error s!"field_not_string:{k}"
  | .error _ => .error s!"missing_required_field:{k}"

private def reqStrList (j : Json) (k : String) : Except String (List String) := do
  match j.getObjVal? k with
  | .ok (Json.arr arr) =>
    arr.toList.mapM fun v =>
      match v with
      | Json.str s => .ok s
      | _ => .error s!"field_array_element_not_string:{k}"
  | .ok _ => .error s!"field_not_array:{k}"
  | .error _ => .error s!"missing_required_field:{k}"

private def parseAnchorJson (j : Json) : Except String EchrAnchor := do
  rejectUnknownKeys j [
    "sourceId", "sourceVersion", "sourceSha256",
    "provisionOrHudocRef", "paragraphRefs", "verbatimSpan", "spanSha256"
  ]
  let sid ← reqStr j "sourceId"
  let sver ← reqStr j "sourceVersion"
  let ssha ← reqStr j "sourceSha256"
  let pref ← reqStr j "provisionOrHudocRef"
  let prefs ← reqStrList j "paragraphRefs"
  let span ← reqStr j "verbatimSpan"
  let spSha ← reqStr j "spanSha256"
  return {
    sourceId            := sid
    sourceVersion       := sver
    sourceSha256        := ssha
    provisionOrHudocRef := pref
    paragraphRefs       := prefs
    verbatimSpan        := span
    spanSha256          := spSha
  }

/-- Enforce non-blank `hudocItemId` on any `extraCases` supplied inside a proof-carrying bundle. -/
private def checkExtraCasesHaveHudocId (premises : Json) : Except String Unit := do
  match premises.getObjVal? "extraCases" with
  | .error _ => .ok ()
  | .ok (Json.arr arr) =>
    for item in arr.toList do
      match item.getObjVal? "hudocItemId" with
      | .ok (Json.str s) =>
        if isBlank s then .error "extraCase_blank_hudocItemId"
        else pure ()
      | _ => .error "extraCase_missing_hudocItemId"
  | .ok _ => .error "extraCases_not_array"

/-- Replay structured premises through `Echr.Verify` or `Echr.Core.ReadingInvariance`,
    also enforcing `premises.kind` parity and intra-kind theorem/regime alignment. -/
private def deriveVerdictForClaim (kind : EchrClaimKind) (ruleTheorem : String) (premises : Json) :
    Except String String := do
  let pKind ← reqStr premises "kind"
  if pKind != kind.toCode then
    .error s!"premises_kind_mismatch:{pKind}_vs_{kind.toCode}"
  else
    match kind with
    | .readingInvariantPrecedent =>
      checkExtraCasesHaveHudocId premises
      let (rc, outStr) ← Echr.Core.ReadingInvariance.runReadingInvarianceJson premises.compress
      if rc != 0 then .error s!"reading_invariance_rc:{rc}"
      else
        let outJ ← Json.parse outStr
        let st ← reqStr outJ "invariantStatus"
        if ruleTheorem == "readingInvariant_sensitive_separates" && st != "reading_sensitive" then
          .error s!"rule_theorem_mismatch:{ruleTheorem}_requires_reading_sensitive_got_{st}"
        else if ruleTheorem == "readingInvariant_soundness" && st == "reading_sensitive" then
          .error s!"rule_theorem_mismatch:{ruleTheorem}_requires_invariant_status_got_{st}"
        else
          .ok st
    | .art35Timelimit | .art15Derogation | .precedentAuthority | .precedentConstraint =>
      if kind == .precedentConstraint then
        checkExtraCasesHaveHudocId premises
      if kind == .art35Timelimit then
        let fdt ← reqStr premises "finalDecisionTakenDate"
        let isPostP15 := fdt ≥ "2022-02-01"
        if (ruleTheorem == "regimeMonths_post_p15_is_four" ||
            ruleTheorem == "computeTimeLimitDeadline_uses_regimeMonths_post_p15") && !isPostP15 then
          .error s!"rule_theorem_regime_mismatch:{ruleTheorem}_invalid_for_pre_p15_date_{fdt}"
        if (ruleTheorem == "regimeMonths_pre_p15_is_six" ||
            ruleTheorem == "computeTimeLimitDeadline_uses_regimeMonths_pre_p15") && isPostP15 then
          .error s!"rule_theorem_regime_mismatch:{ruleTheorem}_invalid_for_post_p15_date_{fdt}"
      let (_, outStr) ← Echr.Verify.runVerifyJson (Json.mkObj [("claims", Json.arr #[premises])]).compress
      let outJ ← Json.parse outStr
      match outJ.getObjVal? "results" with
      | .ok (Json.arr arr) =>
        match arr.toList with
        | [r] =>
          let ent ← reqStr r "entailment"
          let mst ← reqStr r "underlyingStatus"
          if ent == "missing_fact" then
            .error "premises_missing_fact"
          else
            .ok s!"{ent}:{mst}"
        | _ => .error "unexpected_verify_result_count"
      | _ => .error "verify_missing_results"

private def verifySingleBundleJson (j : Json) : Json :=
  let bid := match j.getObjVal? "bundleId" with | .ok (Json.str s) => s | _ => "<unknown>"
  let kindRaw := match j.getObjVal? "claimKind" with | .ok (Json.str s) => s | _ => "<unknown>"
  let run : Except (String × String) (String × String) := do
    match rejectUnknownKeys j [
      "schemaVersion", "bundleId", "claimKind", "ruleModule", "ruleTheorem",
      "counterRuleOrAuthorityNote", "anchors", "premises", "assertedVerdict"
    ] with
    | .error e => .error ("schema_error", e)
    | .ok () => pure ()
    let sv ← match reqStr j "schemaVersion" with | .ok x => .ok x | .error e => .error ("schema_error", e)
    let bId ← match reqStr j "bundleId" with | .ok x => .ok x | .error e => .error ("schema_error", e)
    let kStr ← match reqStr j "claimKind" with | .ok x => .ok x | .error e => .error ("schema_error", e)
    let kind ← match EchrClaimKind.fromCode? kStr with
      | some k => .ok k
      | none => .error ("unsupported_claim_kind", s!"unsupported claimKind '{kStr}'")
    let rMod ← match reqStr j "ruleModule" with | .ok x => .ok x | .error e => .error ("schema_error", e)
    let rThm ← match reqStr j "ruleTheorem" with | .ok x => .ok x | .error e => .error ("schema_error", e)
    let cNote ← match reqStr j "counterRuleOrAuthorityNote" with | .ok x => .ok x | .error e => .error ("schema_error", e)
    let asserted ← match reqStr j "assertedVerdict" with | .ok x => .ok x | .error e => .error ("schema_error", e)
    let anchors ←
      match j.getObjVal? "anchors" with
      | .ok (Json.arr arr) =>
        match arr.toList.mapM parseAnchorJson with
        | .ok xs => .ok xs
        | .error e => .error ("anchor_parse_error", e)
      | .ok _ => .error ("schema_error", "anchors_not_array")
      | .error _ => .error ("schema_error", "missing_required_field:anchors")
    let premises ←
      match j.getObjVal? "premises" with
      | .ok (Json.obj kvs) => .ok (Json.obj kvs)
      | .ok _ => .error ("schema_error", "premises_not_object")
      | .error _ => .error ("schema_error", "missing_required_field:premises")
    let prov : EchrBundleProvenance := {
      schemaVersion              := sv
      bundleId                   := bId
      claimKind                  := kind
      ruleModule                 := rMod
      ruleTheorem                := rThm
      counterRuleOrAuthorityNote := cNote
      anchors                    := anchors
    }
    match verifyEchrProvenance prov with
    | .error e => .error (e.toCode, s!"provenance check failed: {repr e}")
    | .ok () => pure ()
    let derivedOpt : Option String ←
      match deriveVerdictForClaim kind rThm premises with
      | .ok d => .ok (some d)
      | .error e => .error ("missing_or_invalid_premises", e)
    match verifyEchrClaimCore prov derivedOpt asserted with
    | .ok d => .ok (d, asserted)
    | .error (.verdictContradicted a d) =>
      .error ("verdict_contradicted", s!"asserted verdict '{a}' contradicted by kernel derivation '{d}'")
    | .error e => .error (e.toCode, s!"claim verification failed: {repr e}")
  match run with
  | .ok (derived, asserted) =>
    Json.mkObj [
      ("bundleId", Json.str bid),
      ("claimKind", Json.str kindRaw),
      ("status", Json.str "verified"),
      ("verificationScope", Json.str "stage2_kernel_derivation_and_pinned_source_metadata"),
      ("requiresStage1OfflineTextMembershipCheck", Json.bool true),
      ("derivedVerdict", Json.str derived),
      ("assertedVerdict", Json.str asserted)
    ]
  | .error (code, msg) =>
    Json.mkObj [
      ("bundleId", Json.str bid),
      ("claimKind", Json.str kindRaw),
      ("status", Json.str "rejected"),
      ("errorCode", Json.str code),
      ("errorMessage", Json.str msg)
    ]

/-- CLI entrypoint for `lake exe echr verify-bundle --stdin`.
    Supports single bundle or `{ "batch": [ ... ] }`. -/
def runVerifyBundleJson (raw : String) : Except String (UInt32 × String) := do
  let j ← Json.parse raw
  match j.getObjVal? "batch" with
  | .ok (Json.arr arr) =>
    let results := arr.toList.map verifySingleBundleJson
    let nOk := results.foldl (fun acc r =>
      match r.getObjVal? "status" with
      | .ok (Json.str "verified") => acc + 1
      | _ => acc) 0
    let nRej := results.length - nOk
    let out := Json.mkObj [
      ("total", Json.num results.length),
      ("verified", Json.num nOk),
      ("rejected", Json.num nRej),
      ("results", Json.arr results.toArray)
    ]
    return (0, out.compress)
  | .ok _ => .error "batch must be a JSON array"
  | .error _ =>
    let r := verifySingleBundleJson j
    let rc : UInt32 := match r.getObjVal? "status" with | .ok (Json.str "verified") => 0 | _ => 2
    return (rc, r.compress)

end Echr.ClaimBundle

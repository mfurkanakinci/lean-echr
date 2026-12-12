/-
  Echr/Core/Partial.lean
  Information-order monotonicity calculus (`TriBool.infoLe`, `StatusTag.infoLe`)
  and orthogonal `AuditVerdict` meta-layer for verifying legal drafts without
  polluting `Verdict` or weakening `WellFormedFields` (Lean 4).

  Design principles:
    - Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
    - Information refinement (`⊑`): refining an `.unknown` fact to `.yes` or `.no`
      can resolve `.undet` to `.sat`, `.viol`, or `.conf`, or escalate to `.conf`
      if a normative collision is uncovered, but can NEVER flip a definite `.sat`
      to `.viol`/`.undet` nor flip a definite `.viol` to `.sat`/`.undet`.
    - `AuditVerdict` wraps a proof-carrying `Verdict` and cleanly separates four
      orthogonal axes: applicability, entailment status, factual/evaluative
      uncertainty decomposition, and field-level internal contradictions.
    - Never uses an overbroad `"verified"` label; the strongest positive audit
      outcome is `.consistentWithModel`.
-/

import Echr.Core.Verdict

namespace Echr.Core.Partial

open Echr.Core.Verdict

/-! ### 1. Information Order on `TriBool` -/

/-- Information refinement order on `TriBool`: `.unknown ⊑ x` for all `x`,
    and definite values `.yes`, `.no` only refine themselves. -/
def TriBool.infoLe (a b : TriBool) : Prop :=
  match a, b with
  | .unknown, _ => True
  | .yes, .yes => True
  | .no, .no => True
  | _, _ => False

def TriBool.infoLeBool (a b : TriBool) : Bool :=
  match a, b with
  | .unknown, _ => true
  | .yes, .yes => true
  | .no, .no => true
  | _, _ => false

theorem TriBool.infoLe_iff_bool (a b : TriBool) :
    TriBool.infoLe a b ↔ TriBool.infoLeBool a b = true := by
  cases a <;> cases b <;> simp [TriBool.infoLe, TriBool.infoLeBool]

theorem TriBool.infoLe_refl (a : TriBool) : TriBool.infoLe a a := by
  cases a <;> trivial

theorem TriBool.infoLe_antisymm {a b : TriBool}
    (h1 : TriBool.infoLe a b) (h2 : TriBool.infoLe b a) : a = b := by
  cases a <;> cases b <;> simp [TriBool.infoLe] at h1 h2 ⊢

theorem TriBool.infoLe_trans {a b c : TriBool}
    (h1 : TriBool.infoLe a b) (h2 : TriBool.infoLe b c) : TriBool.infoLe a c := by
  cases a <;> cases b <;> cases c <;> simp [TriBool.infoLe] at h1 h2 ⊢

theorem TriBool.unknown_infoLe (a : TriBool) : TriBool.infoLe .unknown a := by
  trivial

theorem TriBool.and_monotone {a1 a2 b1 b2 : TriBool}
    (ha : TriBool.infoLe a1 a2) (hb : TriBool.infoLe b1 b2) :
    TriBool.infoLe (TriBool.and a1 b1) (TriBool.and a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    simp [TriBool.infoLe, TriBool.and] at ha hb ⊢

theorem TriBool.or_monotone {a1 a2 b1 b2 : TriBool}
    (ha : TriBool.infoLe a1 a2) (hb : TriBool.infoLe b1 b2) :
    TriBool.infoLe (TriBool.or a1 b1) (TriBool.or a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    simp [TriBool.infoLe, TriBool.or] at ha hb ⊢

theorem TriBool.not_monotone {a1 a2 : TriBool}
    (ha : TriBool.infoLe a1 a2) :
    TriBool.infoLe (TriBool.not a1) (TriBool.not a2) := by
  cases a1 <;> cases a2 <;> simp [TriBool.infoLe, TriBool.not] at ha ⊢

/-! ### 2. Information Order on `StatusTag` and `Verdict` -/

/-- Information refinement order on `StatusTag`:
    - `.undet` may refine to any status (`.undet`, `.sat`, `.viol`, `.conf`).
    - `.sat` may only stay `.sat` (or escalate to `.conf` if a hidden collision branch
      resolves to `.conf`), NEVER flip to `.viol` or `.undet`.
    - `.viol` may only stay `.viol` (or escalate to `.conf`), NEVER flip to `.sat` or `.undet`.
    - `.conf` stays `.conf`. -/
def StatusTag.infoLe (s1 s2 : StatusTag) : Prop :=
  match s1, s2 with
  | .undet, _ => True
  | .sat, .sat => True
  | .sat, .conf => True
  | .viol, .viol => True
  | .viol, .conf => True
  | .conf, .conf => True
  | _, _ => False

def StatusTag.infoLeBool (s1 s2 : StatusTag) : Bool :=
  match s1, s2 with
  | .undet, _ => true
  | .sat, .sat => true
  | .sat, .conf => true
  | .viol, .viol => true
  | .viol, .conf => true
  | .conf, .conf => true
  | _, _ => false

theorem StatusTag.infoLe_refl (s : StatusTag) : StatusTag.infoLe s s := by
  cases s <;> trivial

theorem StatusTag.infoLe_antisymm {s1 s2 : StatusTag}
    (h1 : StatusTag.infoLe s1 s2) (h2 : StatusTag.infoLe s2 s1) : s1 = s2 := by
  cases s1 <;> cases s2 <;> simp [StatusTag.infoLe] at h1 h2 ⊢

theorem StatusTag.infoLe_trans {s1 s2 s3 : StatusTag}
    (h1 : StatusTag.infoLe s1 s2) (h2 : StatusTag.infoLe s2 s3) :
    StatusTag.infoLe s1 s3 := by
  cases s1 <;> cases s2 <;> cases s3 <;> simp [StatusTag.infoLe] at h1 h2 ⊢

/-- Definite `.sat` can never refine to `.viol` or `.undet`. -/
theorem StatusTag.infoLe_sat_never_viol {s : StatusTag}
    (h : StatusTag.infoLe .sat s) : s ≠ .viol ∧ s ≠ .undet := by
  cases s <;> simp [StatusTag.infoLe] at h ⊢

/-- Definite `.viol` can never refine to `.sat` or `.undet`. -/
theorem StatusTag.infoLe_viol_never_sat {s : StatusTag}
    (h : StatusTag.infoLe .viol s) : s ≠ .sat ∧ s ≠ .undet := by
  cases s <;> simp [StatusTag.infoLe] at h ⊢

/-- Verdict-level status monotonicity predicate. -/
def Verdict.statusInfoLe (v1 v2 : Verdict) : Prop :=
  StatusTag.infoLe v1.status v2.status

theorem Verdict.statusInfoLe_refl (v : Verdict) : Verdict.statusInfoLe v v :=
  StatusTag.infoLe_refl v.status

theorem Verdict.statusInfoLe_trans {v1 v2 v3 : Verdict}
    (h1 : Verdict.statusInfoLe v1 v2) (h2 : Verdict.statusInfoLe v2 v3) :
    Verdict.statusInfoLe v1 v3 :=
  StatusTag.infoLe_trans h1 h2

/-- Helper characterizing the status of `Verdict.and`. -/
theorem Verdict.and_status_eq (v1 v2 : Verdict) :
    (Verdict.and v1 v2).status =
      match v1.status, v2.status with
      | .conf, _ => .conf
      | _, .conf => .conf
      | .viol, _ => .viol
      | _, .viol => .viol
      | .undet, _ => .undet
      | _, .undet => .undet
      | .sat, .sat => .sat := by
  cases v1 with
  | mk s1 vi1 u1 c1 wf1 =>
    cases v2 with
    | mk s2 vi2 u2 c2 wf2 =>
      cases s1 <;> cases s2 <;> rfl

/-- Helper characterizing the status of `Verdict.or`. -/
theorem Verdict.or_status_eq (v1 v2 : Verdict) :
    (Verdict.or v1 v2).status =
      match v1.status, v2.status with
      | .conf, _ => .conf
      | _, .conf => .conf
      | .sat, _ => .sat
      | _, .sat => .sat
      | .undet, _ => .undet
      | _, .undet => .undet
      | .viol, .viol => .viol := by
  cases v1 with
  | mk s1 vi1 u1 c1 wf1 =>
    cases v2 with
    | mk s2 vi2 u2 c2 wf2 =>
      cases s1 <;> cases s2 <;> rfl

/-- **Universal Monotonicity of `Verdict.and`**: refining either conjunct preserves
    definite outcomes under `StatusTag.infoLe`. -/
theorem Verdict.and_status_monotone {a1 a2 b1 b2 : Verdict}
    (ha : Verdict.statusInfoLe a1 a2) (hb : Verdict.statusInfoLe b1 b2) :
    Verdict.statusInfoLe (Verdict.and a1 b1) (Verdict.and a2 b2) := by
  unfold Verdict.statusInfoLe at ha hb ⊢
  rw [Verdict.and_status_eq, Verdict.and_status_eq]
  cases ha_s : a1.status <;> cases ha_s2 : a2.status <;>
    cases hb_s : b1.status <;> cases hb_s2 : b2.status <;>
    simp [StatusTag.infoLe, ha_s, ha_s2, hb_s, hb_s2] at ha hb ⊢

/-- **Universal Monotonicity of `Verdict.or`**: refining either disjunct preserves
    definite outcomes under `StatusTag.infoLe`. -/
theorem Verdict.or_status_monotone {a1 a2 b1 b2 : Verdict}
    (ha : Verdict.statusInfoLe a1 a2) (hb : Verdict.statusInfoLe b1 b2) :
    Verdict.statusInfoLe (Verdict.or a1 b1) (Verdict.or a2 b2) := by
  unfold Verdict.statusInfoLe at ha hb ⊢
  rw [Verdict.or_status_eq, Verdict.or_status_eq]
  cases ha_s : a1.status <;> cases ha_s2 : a2.status <;>
    cases hb_s : b1.status <;> cases hb_s2 : b2.status <;>
    simp [StatusTag.infoLe, ha_s, ha_s2, hb_s, hb_s2] at ha hb ⊢

/-- **Universal Monotonicity of `Verdict.requireFact`**. -/
theorem Verdict.requireFact_status_monotone {a b : TriBool}
    (h : TriBool.infoLe a b) (violCode missingLabel : String) :
    Verdict.statusInfoLe
      (Verdict.requireFact a violCode missingLabel)
      (Verdict.requireFact b violCode missingLabel) := by
  cases a <;> cases b <;>
    simp [TriBool.infoLe, Verdict.statusInfoLe, Verdict.requireFact,
          Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet,
          StatusTag.infoLe] at h ⊢

/-- **Universal Monotonicity of `Verdict.requireEvaluative`**. -/
theorem Verdict.requireEvaluative_status_monotone {a b : TriBool}
    (h : TriBool.infoLe a b) (violCode : String) (reason : OpenTextureReason) :
    Verdict.statusInfoLe
      (Verdict.requireEvaluative a violCode reason)
      (Verdict.requireEvaluative b violCode reason) := by
  cases a <;> cases b <;>
    simp [TriBool.infoLe, Verdict.statusInfoLe, Verdict.requireEvaluative,
          Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet,
          StatusTag.infoLe] at h ⊢

/-- Pointwise information refinement on lists of verdicts (zero-Mathlib). -/
inductive VerdictListInfoLe : List Verdict → List Verdict → Prop where
  | nil : VerdictListInfoLe [] []
  | cons {x y : Verdict} {xs ys : List Verdict} :
      Verdict.statusInfoLe x y → VerdictListInfoLe xs ys →
      VerdictListInfoLe (x :: xs) (y :: ys)

/-- **Universal Monotonicity of `Verdict.allOf`** over pointwise-refined lists. -/
theorem Verdict.allOf_status_monotone :
    ∀ {xs ys : List Verdict},
      VerdictListInfoLe xs ys →
      Verdict.statusInfoLe (Verdict.allOf xs) (Verdict.allOf ys)
  | [], [], .nil => Verdict.statusInfoLe_refl Verdict.mkSat
  | [x], [y], .cons hxy .nil => by
    simpa [Verdict.allOf] using hxy
  | x :: x' :: xs, y :: y' :: ys, .cons hxy (.cons hxy' hrest) => by
    simp only [Verdict.allOf]
    exact Verdict.and_status_monotone hxy
      (Verdict.allOf_status_monotone (.cons hxy' hrest))

/-- **Universal Monotonicity of `Verdict.anyOf`** over pointwise-refined lists. -/
theorem Verdict.anyOf_status_monotone (emptyViol : String) :
    ∀ {xs ys : List Verdict},
      VerdictListInfoLe xs ys →
      Verdict.statusInfoLe (Verdict.anyOf emptyViol xs) (Verdict.anyOf emptyViol ys)
  | [], [], .nil => Verdict.statusInfoLe_refl (Verdict.mkViol emptyViol)
  | [x], [y], .cons hxy .nil => by
    simpa [Verdict.anyOf] using hxy
  | x :: x' :: xs, y :: y' :: ys, .cons hxy (.cons hxy' hrest) => by
    simp only [Verdict.anyOf]
    exact Verdict.or_status_monotone hxy
      (Verdict.anyOf_status_monotone emptyViol (.cons hxy' hrest))

/-! ### 3. Orthogonal `AuditVerdict` Meta-Layer -/

/-- Conclusion asserted by the legal draft or LLM output under audit. -/
inductive AssertedConclusion where
  | assertCompliant
  | assertViolation
  | assertInadmissible
  | assertNoConclusion
  deriving DecidableEq, Repr

/-- Applicability axis, strictly separated from compliance/entailment. -/
inductive AuditApplicability where
  | applicable
  | notApplicable (reason : String)
  | outOfScope (reason : String)
  deriving DecidableEq, Repr

/-- Schema-fixed epistemic class of a field (never chosen freely by an LLM extractor). -/
inductive EpistemicClass where
  | objectiveFact
  | derivedRegistry
  | judicialEvaluative
  deriving DecidableEq, Repr

/-- Source provenance of a field value extracted from a document or registry. -/
inductive FieldProvenance where
  | documentedFact
  | derivedFromRegistry
  | partyAllegation
  | assumedForArgument
  | notAddressed
  deriving DecidableEq, Repr

/-- Five-valued meta-audit entailment status (avoids overclaiming `"verified"`). -/
inductive AuditEntailment where
  | consistentWithModel
  | contradicted
  | prematureConclusion
  | missingFact
  | requiresJudicialAssessment
  deriving DecidableEq, Repr

/-- Extract missing-fact labels from an uncertainty list. -/
def extractMissingFacts (xs : List UncertaintyItem) : List String :=
  xs.filterMap fun
    | .missingFact lbl => some lbl
    | .openTexture _ => none

/-- Extract open-texture judicial-discretion reasons from an uncertainty list. -/
def extractOpenTexture (xs : List UncertaintyItem) : List OpenTextureReason :=
  xs.filterMap fun
    | .missingFact _ => none
    | .openTexture r => some r

/-- Proof-carrying audit wrapper separating applicability, entailment, underlying
    Lean `Verdict`, missing facts, judicial-discretion frontier, field-level
    internal contradictions, canonical rule IDs, and certifying Lean theorem names. -/
structure AuditVerdict where
  applicability          : AuditApplicability
  entailment             : AuditEntailment
  asserted               : AssertedConclusion
  underlying             : Verdict
  missingFacts           : List String
  openTextureIssues      : List OpenTextureReason
  internalContradictions : List String
  decisiveRuleIds        : List String
  decisiveTheorems       : List String
  deriving Repr

/-- Construct an `AuditVerdict` from a Lean `Verdict`, the draft's asserted conclusion,
    applicability gate, and any wire-level internal contradictions (e.g. two conflicting
    values extracted for the same objective field). -/
def auditFromVerdict
    (applicability : AuditApplicability)
    (asserted : AssertedConclusion)
    (v : Verdict)
    (internalContradictions : List String := [])
    (decisiveRuleIds : List String := [])
    (decisiveTheorems : List String := []) : AuditVerdict :=
  let missing := extractMissingFacts v.uncertain
  let openTex := extractOpenTexture v.uncertain
  let entail : AuditEntailment :=
    if !internalContradictions.isEmpty then
      .contradicted
    else
      match v.status with
      | .conf => .contradicted
      | .viol =>
        match asserted with
        | .assertCompliant => .contradicted
        | .assertViolation | .assertInadmissible => .consistentWithModel
        | .assertNoConclusion => .consistentWithModel
      | .sat =>
        match asserted with
        | .assertViolation | .assertInadmissible => .contradicted
        | .assertCompliant | .assertNoConclusion => .consistentWithModel
      | .undet =>
        if missing.isEmpty then
          .requiresJudicialAssessment
        else
          match asserted with
          | .assertCompliant | .assertViolation | .assertInadmissible =>
            .prematureConclusion
          | .assertNoConclusion =>
            .missingFact
  {
    applicability := applicability
    entailment := entail
    asserted := asserted
    underlying := v
    missingFacts := missing
    openTextureIssues := openTex
    internalContradictions := internalContradictions
    decisiveRuleIds := decisiveRuleIds
    decisiveTheorems := decisiveTheorems
  }

/-! ### 4. Universal Audit Soundness Theorems -/

/-- **Theorem 1**: Asserting compliance when Lean derives `.viol` ALWAYS produces
    `.contradicted` (never `.consistentWithModel`). -/
theorem auditFromVerdict_viol_vs_compliant_contradicted
    (app : AuditApplicability) (v : Verdict) (hv : v.status = .viol)
    (ic rids thms : List String) :
    (auditFromVerdict app .assertCompliant v ic rids thms).entailment = .contradicted := by
  unfold auditFromVerdict
  cases ic.isEmpty <;> simp [hv]

/-- **Theorem 2**: Asserting violation when Lean derives `.sat` ALWAYS produces
    `.contradicted`. -/
theorem auditFromVerdict_sat_vs_violation_contradicted
    (app : AuditApplicability) (v : Verdict) (hv : v.status = .sat)
    (ic rids thms : List String) :
    (auditFromVerdict app .assertViolation v ic rids thms).entailment = .contradicted := by
  unfold auditFromVerdict
  cases ic.isEmpty <;> simp [hv]

/-- **Theorem 3**: Asserting compliance (or violation) when Lean derives `.undet`
    with at least one missing factual prong ALWAYS produces `.prematureConclusion`
    (assuming no wire-level internal contradiction already forced `.contradicted`). -/
theorem auditFromVerdict_undet_missing_vs_compliant_premature
    (app : AuditApplicability) (v : Verdict) (hv : v.status = .undet)
    (hm : (extractMissingFacts v.uncertain).isEmpty = false)
    (rids thms : List String) :
    (auditFromVerdict app .assertCompliant v [] rids thms).entailment =
      .prematureConclusion := by
  simp [auditFromVerdict, hv, hm]

/-- **Theorem 4**: When Lean derives `.undet` and every uncertainty item is judicial
    `openTexture` (zero missing facts), `auditFromVerdict` ALWAYS reports
    `.requiresJudicialAssessment` — never `.consistentWithModel` and never `.contradicted`. -/
theorem auditFromVerdict_undet_only_open_texture_is_judicial
    (app : AuditApplicability) (a : AssertedConclusion) (v : Verdict)
    (hv : v.status = .undet)
    (hm : (extractMissingFacts v.uncertain).isEmpty = true)
    (rids thms : List String) :
    (auditFromVerdict app a v [] rids thms).entailment =
      .requiresJudicialAssessment := by
  simp [auditFromVerdict, hv, hm]

/-- **Theorem 5**: Any wire-level internal contradiction ALWAYS yields `.contradicted`,
    preventing a self-contradictory draft from ever being marked `.consistentWithModel`. -/
theorem auditFromVerdict_internal_contradiction_never_consistent
    (app : AuditApplicability) (a : AssertedConclusion) (v : Verdict)
    (c : String) (cs rids thms : List String) :
    (auditFromVerdict app a v (c :: cs) rids thms).entailment = .contradicted := by
  simp [auditFromVerdict]

/-- **Theorem 6 (Universal Monotonic Entailment Soundness)**:
    For ANY information-monotone legal evaluator `eval : α → Verdict`, if a partial
    input `x` already yields `.viol`, then NO factual refinement `x'` (`le x x'`)
    can ever rescue the draft into `.sat` or `.undet`. Hence flagging a draft that
    asserts compliance on `x` as `.contradicted` is universally sound across ALL
    possible completions of omitted fields. -/
theorem audit_monotone_viol_cannot_be_rescued_by_refinement
    {α : Type} (le : α → α → Prop) (eval : α → Verdict)
    (hMono : ∀ x y, le x y → Verdict.statusInfoLe (eval x) (eval y))
    {x x' : α} (href : le x x') (hviol : (eval x).status = .viol) :
    (eval x').status ≠ .sat ∧ (eval x').status ≠ .undet := by
  have hle := hMono x x' href
  unfold Verdict.statusInfoLe at hle
  rw [hviol] at hle
  exact StatusTag.infoLe_viol_never_sat hle

/-- **Theorem 7 (Dual Soundness for `.sat`)**:
    For ANY information-monotone legal evaluator `eval : α → Verdict`, if a partial
    input `x` already yields `.sat`, then NO factual refinement `x'` can ever flip
    it to `.viol` or `.undet`. -/
theorem audit_monotone_sat_cannot_flip_to_viol_by_refinement
    {α : Type} (le : α → α → Prop) (eval : α → Verdict)
    (hMono : ∀ x y, le x y → Verdict.statusInfoLe (eval x) (eval y))
    {x x' : α} (href : le x x') (hsat : (eval x).status = .sat) :
    (eval x').status ≠ .viol ∧ (eval x').status ≠ .undet := by
  have hle := hMono x x' href
  unfold Verdict.statusInfoLe at hle
  rw [hsat] at hle
  exact StatusTag.infoLe_sat_never_viol hle

end Echr.Core.Partial

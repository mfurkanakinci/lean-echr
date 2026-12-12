/-
  Echr/Core/Verdict.lean
  Four-valued ECHR compliance/violation verdict calculus with explicit separation
  of factual gaps (`missingFact`) from normative open texture (`openTexture`),
  proof-carrying `WellFormedFields` invariants, non-blank reason validation (B9),
  and associative audit-preserving disjunction `TracedVerdict` (B3) (Lean 4).

  Design principles:
    - Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
    - No silent boolean coercion: `TriBool.unknown` never collapses to `false`.
    - `Verdict` carries `wf : WellFormedFields`; no `viol`, `undet`, or `conf`
      value can ever be constructed without a non-empty justification list.
    - Checked constructors (`mkViolChecked`, `mkMissingChecked`, `mkOpenTextureChecked`,
      `NormativeCollision.mkChecked`, `mkConfChecked`) reject empty/whitespace-only
      reasons and preserve `hasNonBlankReasons = true` (B9).
    - `Verdict.and` preserves all three reason lists across all 16 status combinations.
    - `Verdict.or` preserves `WellFormedFields` by clearing superseded violation
      reasons when `.sat` or `.undet` dominates; for full associative preservation of
      eliminated alternative-branch reasons across all groupings, use `TracedVerdict`
      and `TracedVerdict.or` (B3).
-/

namespace Echr.Core.Verdict

/-- Epistemic/legal provenance of a premise in ECHR reasoning. -/
inductive PremiseKind where
  | treatyText
  | protocolText
  | rulesOfCourt
  | grandChamberCaseLaw
  | interpretive
  | factual
  deriving DecidableEq, Repr

/-- Three-valued truth type preventing silent collapse of unknown facts to `false`. -/
inductive TriBool where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

def TriBool.and : TriBool → TriBool → TriBool
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def TriBool.or : TriBool → TriBool → TriBool
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

def TriBool.not : TriBool → TriBool
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

/-- Open-texture doctrines where the ECtHR performs evaluative, case-specific
    judicial balancing rather than purely mechanical rule application. -/
inductive OpenTextureReason where
  | necessaryInDemocraticSociety
  | proportionalityStrictoSensu
  | marginOfAppreciation
  | minimumLevelOfSeverityArt3
  | reasonableTimeArt6
  | overallFairnessArt6
  | reasonableSuspicionArt5
  | qualityOfLawForeseeability
  | livingInstrumentConsensus
  | fairBalanceP1Art1
  | significantDisadvantageMerits
  | effectiveControlFactualThreshold
  | strictlyRequiredByExigenciesArt15
  | absoluteNecessityArt2_2
  | reasonableAndObjectiveJustificationArt14
  | ulteriorPurposeProofArt18
  | custom (label : String)
  deriving DecidableEq, Repr

/-- Explicit separation of factual gaps from evaluative open texture. -/
inductive UncertaintyItem where
  | missingFact (label : String)
  | openTexture (reason : OpenTextureReason)
  deriving DecidableEq, Repr

/-- Applicability status of a legal rule (a defeated rule is not violated). -/
inductive RuleApplicability where
  | applicable
  | inapplicablePrereq (code : String)
  | defeatedByException (exceptionCode : String)
  | undetermined (head : UncertaintyItem) (tail : List UncertaintyItem)
  deriving DecidableEq, Repr

/-- Concrete normative context for collision detection (same actor, measure, right/context). -/
structure NormContext where
  actor   : String
  action  : String
  context : String
  deriving DecidableEq, Repr

/-- Basic deontic modalities. -/
inductive DeonticModality where
  | obligatory
  | permitted
  | prohibited
  deriving DecidableEq, Repr

/-- Record of an unresolved collision between two competing norms in the same context. -/
structure NormativeCollision where
  leftRule    : String
  rightRule   : String
  leftMod     : DeonticModality
  rightMod    : DeonticModality
  context     : NormContext
  description : String
  deriving DecidableEq, Repr

/-! ### Non-Blank Justification String Guards (B9) -/

/-- Full ASCII + Unicode whitespace and control-character test (rejects ASCII spaces,
    tabs/newlines, VT U+000B, FF U+000C, NEL U+0085, NBSP U+00A0, Ogham U+1680,
    Unicode spaces U+2000..U+200D including em space U+2003, line/paragraph separators
    U+2028..U+2029, narrow NBSP U+202F, MMSP U+205F, ideographic space U+3000,
    and BOM U+FEFF) (B9). -/
def isBlankChar (c : Char) : Bool :=
  let n := c.toNat
  n <= 0x20 ||
  n == 0x7F ||
  n == 0x85 ||
  n == 0xA0 ||
  n == 0x1680 ||
  (0x2000 <= n && n <= 0x200D) ||
  n == 0x2028 ||
  n == 0x2029 ||
  n == 0x202F ||
  n == 0x205F ||
  n == 0x3000 ||
  n == 0xFEFF

/-- True iff `s` contains at least one visible non-whitespace character (B9). -/
def isNonBlank (s : String) : Bool :=
  s.toList.any (fun c => !isBlankChar c)

/-- Non-blank validation for `OpenTextureReason` (guards `.custom ""`). -/
def OpenTextureReason.isNonBlank : OpenTextureReason → Bool
  | .custom lbl => Verdict.isNonBlank lbl
  | _ => true

/-- Non-blank validation for `UncertaintyItem` (guards empty `missingFact` and `.custom`). -/
def UncertaintyItem.isNonBlank : UncertaintyItem → Bool
  | .missingFact lbl => Verdict.isNonBlank lbl
  | .openTexture r => r.isNonBlank

/-- Non-blank validation for `NormContext`. -/
def NormContext.isNonBlank (ctx : NormContext) : Bool :=
  Verdict.isNonBlank ctx.actor && Verdict.isNonBlank ctx.action && Verdict.isNonBlank ctx.context

/-- Non-blank validation for `NormativeCollision` (B9). -/
def NormativeCollision.isNonBlank (col : NormativeCollision) : Bool :=
  Verdict.isNonBlank col.leftRule &&
  Verdict.isNonBlank col.rightRule &&
  col.context.isNonBlank &&
  Verdict.isNonBlank col.description

/-- Checked constructor for `NormContext` rejecting blank strings (B9). -/
def NormContext.mkChecked (actor action context : String) : Option NormContext :=
  let ctx : NormContext := ⟨actor, action, context⟩
  if ctx.isNonBlank then some ctx else none

/-- Checked constructor for `NormativeCollision` rejecting any blank field (B9). -/
def NormativeCollision.mkChecked (leftRule rightRule : String)
    (leftMod rightMod : DeonticModality) (context : NormContext)
    (description : String) : Option NormativeCollision :=
  let col : NormativeCollision := ⟨leftRule, rightRule, leftMod, rightMod, context, description⟩
  if col.isNonBlank then some col else none

/-- Four-valued legal evaluation status. -/
inductive StatusTag where
  | sat
  | viol
  | undet
  | conf
  deriving DecidableEq, Repr

/-- Proof-carrying well-formedness invariant linking status tag to reason lists. -/
def WellFormedFields (status : StatusTag) (violations : List String)
    (uncertain : List UncertaintyItem) (collisions : List NormativeCollision) : Prop :=
  match status with
  | .sat   => violations = [] ∧ uncertain = [] ∧ collisions = []
  | .viol  => violations ≠ [] ∧ collisions = []
  | .undet => violations = [] ∧ uncertain ≠ [] ∧ collisions = []
  | .conf  => collisions ≠ []

/-- Proof-carrying four-valued legal verdict. -/
structure Verdict where
  status     : StatusTag
  violations : List String
  uncertain  : List UncertaintyItem
  collisions : List NormativeCollision
  wf         : WellFormedFields status violations uncertain collisions

instance : Repr Verdict where
  reprPrec v _ :=
    s!"Verdict(status={repr v.status}, viols={v.violations.length}, undet={v.uncertain.length}, confs={v.collisions.length})"

/-- True iff every violation code, uncertainty label, and collision record inside `v`
    is non-blank (B9). -/
def Verdict.hasNonBlankReasons (v : Verdict) : Bool :=
  v.violations.all isNonBlank &&
  v.uncertain.all UncertaintyItem.isNonBlank &&
  v.collisions.all NormativeCollision.isNonBlank

/-- Equality on `Verdict` reduces to structural equality of data fields (proof irrelevance). -/
theorem Verdict.ext {v1 v2 : Verdict}
    (hs : v1.status = v2.status)
    (hv : v1.violations = v2.violations)
    (hu : v1.uncertain = v2.uncertain)
    (hc : v1.collisions = v2.collisions) : v1 = v2 := by
  cases v1; cases v2
  simp only at hs hv hu hc
  subst hs; subst hv; subst hu; subst hc
  rfl

/-- Smart constructors preserving `WellFormedFields` by construction.
    For input validation rejecting blank strings, use the `*Checked` constructors below. -/
def Verdict.mkSat : Verdict :=
  ⟨.sat, [], [], [], ⟨rfl, rfl, rfl⟩⟩

def Verdict.mkViol (code : String) (extraViol : List String := [])
    (extraUndet : List UncertaintyItem := []) : Verdict :=
  ⟨.viol, code :: extraViol, extraUndet, [], ⟨List.cons_ne_nil _ _, rfl⟩⟩

def Verdict.mkUndet (item : UncertaintyItem) (extra : List UncertaintyItem := []) : Verdict :=
  ⟨.undet, [], item :: extra, [], ⟨rfl, List.cons_ne_nil _ _, rfl⟩⟩

def Verdict.mkMissing (label : String) : Verdict :=
  Verdict.mkUndet (.missingFact label)

def Verdict.mkOpenTexture (reason : OpenTextureReason) : Verdict :=
  Verdict.mkUndet (.openTexture reason)

def Verdict.mkConf (col : NormativeCollision) (extraConf : List NormativeCollision := [])
    (extraViol : List String := []) (extraUndet : List UncertaintyItem := []) : Verdict :=
  ⟨.conf, extraViol, extraUndet, col :: extraConf, List.cons_ne_nil _ _⟩

/-- Checked constructors rejecting blank/empty justification strings (B9). -/
def Verdict.mkViolChecked (code : String) (extraViol : List String := [])
    (extraUndet : List UncertaintyItem := []) : Option Verdict :=
  let v := Verdict.mkViol code extraViol extraUndet
  if v.hasNonBlankReasons then some v else none

def Verdict.mkMissingChecked (label : String) : Option Verdict :=
  if isNonBlank label then some (Verdict.mkMissing label) else none

def Verdict.mkOpenTextureChecked (reason : OpenTextureReason) : Option Verdict :=
  if reason.isNonBlank then some (Verdict.mkOpenTexture reason) else none

def Verdict.mkConfChecked (col : NormativeCollision) (extraConf : List NormativeCollision := [])
    (extraViol : List String := []) (extraUndet : List UncertaintyItem := []) : Option Verdict :=
  let v := Verdict.mkConf col extraConf extraViol extraUndet
  if v.hasNonBlankReasons then some v else none

/-- Status combination for conjunctive requirements (both prongs must hold).
    Dominance order: `conf > viol > undet > sat`. -/
def StatusTag.and : StatusTag → StatusTag → StatusTag
  | .conf, _ => .conf
  | _, .conf => .conf
  | .viol, _ => .viol
  | _, .viol => .viol
  | .undet, _ => .undet
  | _, .undet => .undet
  | .sat, .sat => .sat

/-- Status combination for disjunctive justifications / alternative routes
    (at least one valid route suffices unless there is a normative conflict).
    Dominance order: `conf > sat > undet > viol`. -/
def StatusTag.or : StatusTag → StatusTag → StatusTag
  | .conf, _ => .conf
  | _, .conf => .conf
  | .sat, _ => .sat
  | _, .sat => .sat
  | .undet, _ => .undet
  | _, .undet => .undet
  | .viol, .viol => .viol

private theorem append_ne_nil_left {α : Type} {a b : List α} (h : a ≠ []) : a ++ b ≠ [] := by
  cases a with
  | nil => exact absurd rfl h
  | cons _ _ => simp

private theorem append_ne_nil_right {α : Type} {a b : List α} (h : b ≠ []) : a ++ b ≠ [] := by
  cases a with
  | nil => simpa using h
  | cons _ _ => simp

/-- Conjunctive verdict composition preserving all justification lists and `WellFormedFields`. -/
def Verdict.and (v1 v2 : Verdict) : Verdict :=
  let st := StatusTag.and v1.status v2.status
  let vs := v1.violations ++ v2.violations
  let us := v1.uncertain ++ v2.uncertain
  let cs := v1.collisions ++ v2.collisions
  have hwf : WellFormedFields st vs us cs := by
    rcases v1 with ⟨s1, vs1, us1, cs1, h1⟩
    rcases v2 with ⟨s2, vs2, us2, cs2, h2⟩
    cases s1 <;> cases s2 <;>
      simp only [st, vs, us, cs, StatusTag.and, WellFormedFields] at h1 h2 ⊢
    · rcases h1 with ⟨hv1, hu1, hc1⟩; rcases h2 with ⟨hv2, hu2, hc2⟩
      exact ⟨by simp [hv1, hv2], by simp [hu1, hu2], by simp [hc1, hc2]⟩
    · rcases h1 with ⟨_, _, hc1⟩; rcases h2 with ⟨hv2, hc2⟩
      exact ⟨append_ne_nil_right hv2, by simp [hc1, hc2]⟩
    · rcases h1 with ⟨hv1, _, hc1⟩; rcases h2 with ⟨hv2, hu2, hc2⟩
      exact ⟨by simp [hv1, hv2], append_ne_nil_right hu2, by simp [hc1, hc2]⟩
    · exact append_ne_nil_right h2
    · rcases h1 with ⟨hv1, hc1⟩; rcases h2 with ⟨_, _, hc2⟩
      exact ⟨append_ne_nil_left hv1, by simp [hc1, hc2]⟩
    · rcases h1 with ⟨hv1, hc1⟩; rcases h2 with ⟨_, hc2⟩
      exact ⟨append_ne_nil_left hv1, by simp [hc1, hc2]⟩
    · rcases h1 with ⟨hv1, hc1⟩; rcases h2 with ⟨_, _, hc2⟩
      exact ⟨append_ne_nil_left hv1, by simp [hc1, hc2]⟩
    · exact append_ne_nil_right h2
    · rcases h1 with ⟨hv1, hu1, hc1⟩; rcases h2 with ⟨hv2, _, hc2⟩
      exact ⟨by simp [hv1, hv2], append_ne_nil_left hu1, by simp [hc1, hc2]⟩
    · rcases h1 with ⟨_, _, hc1⟩; rcases h2 with ⟨hv2, hc2⟩
      exact ⟨append_ne_nil_right hv2, by simp [hc1, hc2]⟩
    · rcases h1 with ⟨hv1, hu1, hc1⟩; rcases h2 with ⟨hv2, _, hc2⟩
      exact ⟨by simp [hv1, hv2], append_ne_nil_left hu1, by simp [hc1, hc2]⟩
    · exact append_ne_nil_right h2
    · exact append_ne_nil_left h1
    · exact append_ne_nil_left h1
    · exact append_ne_nil_left h1
    · exact append_ne_nil_left h1
  ⟨st, vs, us, cs, hwf⟩

/-- Disjunctive verdict composition (alternative sufficient legal routes).
    To preserve `WellFormedFields`, when `.sat` dominates (without `.conf`), residual
    reasons from the unused branch are cleared; when `.undet` dominates `.viol`
    (without `.conf`), violations from the defeated alternative branch are cleared
    while uncertainties are retained. To preserve ALL eliminated-branch reasons
    associatively across arbitrary groupings, use `TracedVerdict.or` (B3). -/
def Verdict.or (v1 v2 : Verdict) : Verdict :=
  match v1, v2 with
  | ⟨.conf, vs1, us1, cs1, h1⟩, ⟨_, vs2, us2, cs2, _⟩ =>
    ⟨.conf, vs1 ++ vs2, us1 ++ us2, cs1 ++ cs2, append_ne_nil_left h1⟩
  | ⟨_, vs1, us1, cs1, _⟩, ⟨.conf, vs2, us2, cs2, h2⟩ =>
    ⟨.conf, vs1 ++ vs2, us1 ++ us2, cs1 ++ cs2, append_ne_nil_right h2⟩
  | ⟨.sat, _, _, _, _⟩, ⟨.sat, _, _, _, _⟩ => Verdict.mkSat
  | ⟨.sat, _, _, _, _⟩, ⟨.viol, _, _, _, _⟩ => Verdict.mkSat
  | ⟨.sat, _, _, _, _⟩, ⟨.undet, _, _, _, _⟩ => Verdict.mkSat
  | ⟨.viol, _, _, _, _⟩, ⟨.sat, _, _, _, _⟩ => Verdict.mkSat
  | ⟨.undet, _, _, _, _⟩, ⟨.sat, _, _, _, _⟩ => Verdict.mkSat
  | ⟨.undet, _, us1, _, h1⟩, ⟨.undet, _, us2, _, _⟩ =>
    ⟨.undet, [], us1 ++ us2, [], ⟨rfl, append_ne_nil_left h1.2.1, rfl⟩⟩
  | ⟨.undet, _, us1, _, h1⟩, ⟨.viol, _, us2, _, _⟩ =>
    ⟨.undet, [], us1 ++ us2, [], ⟨rfl, append_ne_nil_left h1.2.1, rfl⟩⟩
  | ⟨.viol, _, us1, _, _⟩, ⟨.undet, _, us2, _, h2⟩ =>
    ⟨.undet, [], us1 ++ us2, [], ⟨rfl, append_ne_nil_right h2.2.1, rfl⟩⟩
  | ⟨.viol, vs1, us1, _, h1⟩, ⟨.viol, vs2, us2, _, _⟩ =>
    ⟨.viol, vs1 ++ vs2, us1 ++ us2, [], ⟨append_ne_nil_left h1.1, rfl⟩⟩

/-- Fold conjunctive list of verdicts (empty list = `.sat`). -/
def Verdict.allOf : List Verdict → Verdict
  | [] => Verdict.mkSat
  | [v] => v
  | v :: vs => v.and (Verdict.allOf vs)

/-- Fold disjunctive list of verdicts with a fallback violation code if empty. -/
def Verdict.anyOf (emptyCode : String) : List Verdict → Verdict
  | [] => Verdict.mkViol emptyCode
  | [v] => v
  | v :: vs => v.or (Verdict.anyOf emptyCode vs)

/-- Convert a `TriBool` factual requirement into a `Verdict`. -/
def Verdict.requireFact (tb : TriBool) (violCode : String) (missingLabel : String) : Verdict :=
  match tb with
  | .yes => Verdict.mkSat
  | .no => Verdict.mkViol violCode
  | .unknown => Verdict.mkMissing missingLabel

/-- Convert a `TriBool` open-texture evaluative threshold into a `Verdict`. -/
def Verdict.requireEvaluative (tb : TriBool) (violCode : String) (reason : OpenTextureReason) : Verdict :=
  match tb with
  | .yes => Verdict.mkSat
  | .no => Verdict.mkViol violCode
  | .unknown => Verdict.mkOpenTexture reason

/-- Predicate: does this verdict contain any `openTexture` uncertainty? -/
def Verdict.hasOpenTexture (v : Verdict) : Bool :=
  v.uncertain.any fun
    | .openTexture _ => true
    | .missingFact _ => false

/-- Predicate: does this verdict contain any `missingFact` uncertainty? -/
def Verdict.hasMissingFact (v : Verdict) : Bool :=
  v.uncertain.any fun
    | .missingFact _ => true
    | .openTexture _ => false

/-! ### Strictly Associative Audit-Preserving Disjunction: `TracedVerdict` (B3) -/

/-- Proof-carrying invariant for `TracedVerdict`: guarantees the active `Verdict`
    projected by `toVerdict` ALWAYS satisfies `WellFormedFields`, while keeping the
    complete left-to-right list of all violations, uncertainties, and collisions
    intact across arbitrary disjunctive/conjunctive groupings (B3). -/
def TracedWellFormed (status : StatusTag) (allViolations : List String)
    (allUncertain : List UncertaintyItem) (allCollisions : List NormativeCollision) : Prop :=
  match status with
  | .sat   => allCollisions = []
  | .viol  => allViolations ≠ [] ∧ allCollisions = []
  | .undet => allUncertain ≠ [] ∧ allCollisions = []
  | .conf  => allCollisions ≠ []

/-- Audit-preserving four-valued verdict whose disjunction (`TracedVerdict.or`) and
    conjunction (`TracedVerdict.and`) are BOTH **strictly associative**
    (`(a.or b).or c = a.or (b.or c)` and `(a.and b).and c = a.and (b.and c)`), while:
    1. Sealing eliminated disjunctive reasons upon conjunction so an eliminated violation
       or uncertainty from `.or` NEVER resurrects into active reasons under `.and`.
    2. Preserving exact left-to-right source order in `recordedViolations` and
       `recordedUncertain` across arbitrary combinations of `.or` and `.and` (B3). -/
structure TracedVerdict where
  status                     : StatusTag
  allViolations              : List String
  allUncertain               : List UncertaintyItem
  allCollisions              : List NormativeCollision
  sealedEliminatedViolations : List String := []
  sealedEliminatedUncertain  : List UncertaintyItem := []
  recordedViolations         : List String := allViolations
  recordedUncertain          : List UncertaintyItem := allUncertain
  wfTrace                    : TracedWellFormed status allViolations allUncertain allCollisions

instance : Repr TracedVerdict where
  reprPrec tv _ :=
    s!"TracedVerdict(status={repr tv.status}, activeV={tv.allViolations.length}, sealedV={tv.sealedEliminatedViolations.length}, recordedV={tv.recordedViolations.length}, confs={tv.allCollisions.length})"

theorem TracedVerdict.ext {t1 t2 : TracedVerdict}
    (hs : t1.status = t2.status)
    (hv : t1.allViolations = t2.allViolations)
    (hu : t1.allUncertain = t2.allUncertain)
    (hc : t1.allCollisions = t2.allCollisions)
    (hsev : t1.sealedEliminatedViolations = t2.sealedEliminatedViolations)
    (hseu : t1.sealedEliminatedUncertain = t2.sealedEliminatedUncertain)
    (hrv : t1.recordedViolations = t2.recordedViolations)
    (hru : t1.recordedUncertain = t2.recordedUncertain) : t1 = t2 := by
  cases t1; cases t2
  simp only at hs hv hu hc hsev hseu hrv hru
  subst hs; subst hv; subst hu; subst hc; subst hsev; subst hseu; subst hrv; subst hru
  rfl

/-- Project the proof-carrying active `Verdict` (satisfying `WellFormedFields`). -/
def TracedVerdict.verdict (tv : TracedVerdict) : Verdict :=
  match tv with
  | ⟨.sat, _, _, _, _, _, _, _, _⟩ => Verdict.mkSat
  | ⟨.viol, vs, us, _, _, _, _, _, h⟩ => ⟨.viol, vs, us, [], ⟨h.1, rfl⟩⟩
  | ⟨.undet, _, us, _, _, _, _, _, h⟩ => ⟨.undet, [], us, [], ⟨rfl, h.1, rfl⟩⟩
  | ⟨.conf, vs, us, cs, _, _, _, _, h⟩ => ⟨.conf, vs, us, cs, h⟩

/-- Violations cleared from the active `verdict` (either within the current `.or`
    because `.sat`/`.undet` dominated, or permanently sealed by an earlier `.and`). -/
def TracedVerdict.eliminatedViolations (tv : TracedVerdict) : List String :=
  let currentElim :=
    match tv.status with
    | .sat | .undet => tv.allViolations
    | .viol | .conf => []
  currentElim ++ tv.sealedEliminatedViolations

/-- Uncertainties cleared from the active `verdict` (either within the current `.or`
    because `.sat` dominated, or permanently sealed by an earlier `.and`). -/
def TracedVerdict.eliminatedUncertain (tv : TracedVerdict) : List UncertaintyItem :=
  let currentElim :=
    match tv.status with
    | .sat => tv.allUncertain
    | .viol | .undet | .conf => []
  currentElim ++ tv.sealedEliminatedUncertain

/-- Complete audit list of all recorded violations in exact left-to-right source order (B3). -/
def TracedVerdict.allRecordedViolations (tv : TracedVerdict) : List String :=
  tv.recordedViolations

/-- Complete audit list of all recorded uncertainties in exact left-to-right source order (B3). -/
def TracedVerdict.allRecordedUncertain (tv : TracedVerdict) : List UncertaintyItem :=
  tv.recordedUncertain

/-- Lift a `Verdict` into a `TracedVerdict`. -/
def TracedVerdict.ofVerdict (v : Verdict) : TracedVerdict :=
  match v with
  | ⟨.sat, vs, us, cs, h⟩ => ⟨.sat, vs, us, cs, [], [], vs, us, h.2.2⟩
  | ⟨.viol, vs, us, cs, h⟩ => ⟨.viol, vs, us, cs, [], [], vs, us, h⟩
  | ⟨.undet, vs, us, cs, h⟩ => ⟨.undet, vs, us, cs, [], [], vs, us, ⟨h.2.1, h.2.2⟩⟩
  | ⟨.conf, vs, us, cs, h⟩ => ⟨.conf, vs, us, cs, [], [], vs, us, h⟩

/-- Strictly associative conjunctive composition of traced verdicts (B3):
    seals any already-eliminated reasons from each operand into `sealedEliminated*`
    so an eliminated reason from a prior `.or` (e.g. `(viol "A" OR sat) AND viol "D"`)
    NEVER resurrects into active `verdict.violations` or `verdict.uncertain`, while
    preserving exact left-to-right source order in `recordedViolations` and `recordedUncertain`! -/
def TracedVerdict.and (t1 t2 : TracedVerdict) : TracedVerdict :=
  let st := StatusTag.and t1.status t2.status
  let av1 := t1.verdict.violations
  let av2 := t2.verdict.violations
  let au1 := t1.verdict.uncertain
  let au2 := t2.verdict.uncertain
  let vs := av1 ++ av2
  let us := au1 ++ au2
  let cs := t1.allCollisions ++ t2.allCollisions
  let sev := t1.eliminatedViolations ++ t2.eliminatedViolations
  let seu := t1.eliminatedUncertain ++ t2.eliminatedUncertain
  let rv := t1.recordedViolations ++ t2.recordedViolations
  let ru := t1.recordedUncertain ++ t2.recordedUncertain
  have hwf : TracedWellFormed st vs us cs := by
    rcases t1 with ⟨s1, vs1, us1, cs1, sev1, seu1, rv1, ru1, h1⟩
    rcases t2 with ⟨s2, vs2, us2, cs2, sev2, seu2, rv2, ru2, h2⟩
    cases s1 <;> cases s2 <;>
      simp only [st, vs, us, cs, av1, av2, au1, au2, TracedVerdict.verdict, Verdict.mkSat,
                 StatusTag.and, TracedWellFormed] at h1 h2 ⊢
    · simp [h1, h2]
    · exact ⟨append_ne_nil_right h2.1, by simp [h1, h2.2]⟩
    · exact ⟨append_ne_nil_right h2.1, by simp [h1, h2.2]⟩
    · exact append_ne_nil_right h2
    · exact ⟨append_ne_nil_left h1.1, by simp [h1.2, h2]⟩
    · exact ⟨append_ne_nil_left h1.1, by simp [h1.2, h2.2]⟩
    · exact ⟨append_ne_nil_left h1.1, by simp [h1.2, h2.2]⟩
    · exact append_ne_nil_right h2
    · exact ⟨append_ne_nil_left h1.1, by simp [h1.2, h2]⟩
    · exact ⟨append_ne_nil_right h2.1, by simp [h1.2, h2.2]⟩
    · exact ⟨append_ne_nil_left h1.1, by simp [h1.2, h2.2]⟩
    · exact append_ne_nil_right h2
    · exact append_ne_nil_left h1
    · exact append_ne_nil_left h1
    · exact append_ne_nil_left h1
    · exact append_ne_nil_left h1
  ⟨st, vs, us, cs, sev, seu, rv, ru, hwf⟩

/-- Strictly associative disjunctive composition of traced verdicts (B3):
    preserves exact left-to-right ordering of ALL violations, uncertainties, and
    collisions regardless of parenthesization `(a.or b).or c` vs `a.or (b.or c)`! -/
def TracedVerdict.or (t1 t2 : TracedVerdict) : TracedVerdict :=
  let st := StatusTag.or t1.status t2.status
  let vs := t1.allViolations ++ t2.allViolations
  let us := t1.allUncertain ++ t2.allUncertain
  let cs := t1.allCollisions ++ t2.allCollisions
  let sev := t1.sealedEliminatedViolations ++ t2.sealedEliminatedViolations
  let seu := t1.sealedEliminatedUncertain ++ t2.sealedEliminatedUncertain
  let rv := t1.recordedViolations ++ t2.recordedViolations
  let ru := t1.recordedUncertain ++ t2.recordedUncertain
  have hwf : TracedWellFormed st vs us cs := by
    rcases t1 with ⟨s1, vs1, us1, cs1, sev1, seu1, rv1, ru1, h1⟩
    rcases t2 with ⟨s2, vs2, us2, cs2, sev2, seu2, rv2, ru2, h2⟩
    cases s1 <;> cases s2 <;>
      simp only [st, vs, us, cs, StatusTag.or, TracedWellFormed] at h1 h2 ⊢
    · simp [h1, h2]
    · simp [h1, h2.2]
    · simp [h1, h2.2]
    · exact append_ne_nil_right h2
    · simp [h1.2, h2]
    · exact ⟨append_ne_nil_left h1.1, by simp [h1.2, h2.2]⟩
    · exact ⟨append_ne_nil_right h2.1, by simp [h1.2, h2.2]⟩
    · exact append_ne_nil_right h2
    · simp [h1.2, h2]
    · exact ⟨append_ne_nil_left h1.1, by simp [h1.2, h2.2]⟩
    · exact ⟨append_ne_nil_left h1.1, by simp [h1.2, h2.2]⟩
    · exact append_ne_nil_right h2
    · exact append_ne_nil_left h1
    · exact append_ne_nil_left h1
    · exact append_ne_nil_left h1
    · exact append_ne_nil_left h1
  ⟨st, vs, us, cs, sev, seu, rv, ru, hwf⟩

def TracedVerdict.allOf : List TracedVerdict → TracedVerdict
  | [] => TracedVerdict.ofVerdict Verdict.mkSat
  | [t] => t
  | t :: ts => t.and (TracedVerdict.allOf ts)

def TracedVerdict.anyOf (emptyCode : String) : List TracedVerdict → TracedVerdict
  | [] => TracedVerdict.ofVerdict (Verdict.mkViol emptyCode)
  | [t] => t
  | t :: ts => t.or (TracedVerdict.anyOf emptyCode ts)

/-! ### Core Algebraic, Soundness, Audit-Preservation & Non-Blank Theorems -/

theorem statusTag_and_comm (a b : StatusTag) : StatusTag.and a b = StatusTag.and b a := by
  cases a <;> cases b <;> rfl

theorem statusTag_and_assoc (a b c : StatusTag) :
    StatusTag.and (StatusTag.and a b) c = StatusTag.and a (StatusTag.and b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem statusTag_or_comm (a b : StatusTag) : StatusTag.or a b = StatusTag.or b a := by
  cases a <;> cases b <;> rfl

theorem statusTag_or_assoc (a b c : StatusTag) :
    StatusTag.or (StatusTag.or a b) c = StatusTag.or a (StatusTag.or b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem statusTag_and_sat_left (a : StatusTag) : StatusTag.and .sat a = a := by
  cases a <;> rfl

theorem statusTag_and_conf_absorbs (a : StatusTag) : StatusTag.and .conf a = .conf := by
  cases a <;> rfl

theorem statusTag_or_conf_absorbs (a : StatusTag) : StatusTag.or .conf a = .conf := by
  cases a <;> rfl

theorem verdict_sat_has_no_reasons (v : Verdict) (h : v.status = .sat) :
    v.violations = [] ∧ v.uncertain = [] ∧ v.collisions = [] := by
  have hwf := v.wf
  rw [h] at hwf
  exact hwf

theorem verdict_viol_has_nonempty_violations (v : Verdict) (h : v.status = .viol) :
    v.violations ≠ [] ∧ v.collisions = [] := by
  have hwf := v.wf
  rw [h] at hwf
  exact hwf

theorem verdict_undet_has_nonempty_uncertainty (v : Verdict) (h : v.status = .undet) :
    v.violations = [] ∧ v.uncertain ≠ [] ∧ v.collisions = [] := by
  have hwf := v.wf
  rw [h] at hwf
  exact hwf

theorem verdict_conf_has_nonempty_collisions (v : Verdict) (h : v.status = .conf) :
    v.collisions ≠ [] := by
  have hwf := v.wf
  rw [h] at hwf
  exact hwf

theorem verdict_and_status (v1 v2 : Verdict) :
    (v1.and v2).status = StatusTag.and v1.status v2.status := rfl

theorem verdict_or_status (v1 v2 : Verdict) :
    (v1.or v2).status = StatusTag.or v1.status v2.status := by
  rcases v1 with ⟨s1, vs1, us1, cs1, h1⟩
  rcases v2 with ⟨s2, vs2, us2, cs2, h2⟩
  cases s1 <;> cases s2 <;> rfl

theorem triBool_not_involutive (t : TriBool) : t.not.not = t := by
  cases t <;> rfl

theorem triBool_and_comm (a b : TriBool) : a.and b = b.and a := by
  cases a <;> cases b <;> rfl

theorem triBool_or_comm (a b : TriBool) : a.or b = b.or a := by
  cases a <;> cases b <;> rfl

theorem triBool_deMorgan_and (a b : TriBool) : (a.and b).not = a.not.or b.not := by
  cases a <;> cases b <;> rfl

theorem triBool_deMorgan_or (a b : TriBool) : (a.or b).not = a.not.and b.not := by
  cases a <;> cases b <;> rfl

theorem openTexture_never_coerced_to_sat_or_viol (r : OpenTextureReason) :
    (Verdict.mkOpenTexture r).status = .undet ∧
    (Verdict.mkOpenTexture r).hasOpenTexture = true ∧
    (Verdict.mkOpenTexture r).hasMissingFact = false := by
  simp [Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.hasOpenTexture, Verdict.hasMissingFact]

theorem missingFact_distinct_from_openTexture (lbl : String) :
    (Verdict.mkMissing lbl).status = .undet ∧
    (Verdict.mkMissing lbl).hasMissingFact = true ∧
    (Verdict.mkMissing lbl).hasOpenTexture = false := by
  simp [Verdict.mkMissing, Verdict.mkUndet, Verdict.hasMissingFact, Verdict.hasOpenTexture]

theorem traced_verdict_status (tv : TracedVerdict) :
    tv.verdict.status = tv.status := by
  rcases tv with ⟨s, _, _, _, _, _, _, _, _⟩
  cases s <;> rfl

/-- **B3 (Universal Strict Associativity)**: `TracedVerdict.or` and `TracedVerdict.and`
    are BOTH strictly associative as full data structures — preserving identical status,
    identical active `verdict` fields, identical eliminated-branch fields, and exact
    left-to-right source order in `allRecordedViolations` and `allRecordedUncertain`! -/
theorem traced_or_assoc (a b c : TracedVerdict) :
    (a.or b).or c = a.or (b.or c) := by
  apply TracedVerdict.ext
  · exact statusTag_or_assoc _ _ _
  · exact List.append_assoc _ _ _
  · exact List.append_assoc _ _ _
  · exact List.append_assoc _ _ _
  · exact List.append_assoc _ _ _
  · exact List.append_assoc _ _ _
  · exact List.append_assoc _ _ _
  · exact List.append_assoc _ _ _

theorem traced_and_assoc (a b c : TracedVerdict) :
    (a.and b).and c = a.and (b.and c) := by
  rcases a with ⟨sa, vsa, usa, csa, seva, seua, rva, rua, ha⟩
  rcases b with ⟨sb, vsb, usb, csb, sevb, seub, rvb, rub, hb⟩
  rcases c with ⟨sc, vsc, usc, csc, sevc, seuc, rvc, ruc, hc⟩
  apply TracedVerdict.ext
  · exact statusTag_and_assoc sa sb sc
  · cases sa <;> cases sb <;> cases sc <;>
      simp [TracedVerdict.and, TracedVerdict.verdict, Verdict.mkSat, StatusTag.and, List.append_assoc]
  · cases sa <;> cases sb <;> cases sc <;>
      simp [TracedVerdict.and, TracedVerdict.verdict, Verdict.mkSat, StatusTag.and, List.append_assoc]
  · exact List.append_assoc csa csb csc
  · cases sa <;> cases sb <;> cases sc <;>
      simp [TracedVerdict.and, TracedVerdict.eliminatedViolations, TracedVerdict.verdict,
            Verdict.mkSat, StatusTag.and, List.append_assoc]
  · cases sa <;> cases sb <;> cases sc <;>
      simp [TracedVerdict.and, TracedVerdict.eliminatedUncertain, TracedVerdict.verdict,
            Verdict.mkSat, StatusTag.and, List.append_assoc]
  · exact List.append_assoc rva rvb rvc
  · exact List.append_assoc rua rub ruc

theorem traced_or_status_assoc (a b c : TracedVerdict) :
    ((a.or b).or c).verdict.status = (a.or (b.or c)).verdict.status := by
  rw [traced_or_assoc]

theorem traced_or_preserves_violation_count (a b : TracedVerdict) :
    (a.or b).allRecordedViolations.length =
      a.allRecordedViolations.length + b.allRecordedViolations.length := by
  simp [TracedVerdict.or, TracedVerdict.allRecordedViolations, List.length_append]

theorem traced_or_preserves_uncertain_count (a b : TracedVerdict) :
    (a.or b).allRecordedUncertain.length =
      a.allRecordedUncertain.length + b.allRecordedUncertain.length := by
  simp [TracedVerdict.or, TracedVerdict.allRecordedUncertain, List.length_append]

theorem traced_or_preserves_collision_count (a b : TracedVerdict) :
    (a.or b).allCollisions.length =
      a.allCollisions.length + b.allCollisions.length := by
  simp [TracedVerdict.or, List.length_append]

/-- B3 Regression:
    1. On `(viol "A" OR missing "B") OR (conf col ["C"])` vs `viol "A" OR (missing "B" OR conf col ["C"])`,
       BOTH groupings yield IDENTICAL `allRecordedViolations = ["A", "C"]` and active `["A", "C"]`.
    2. On `(viol "A" OR sat) AND viol "D"`, eliminated `"A"` stays in `eliminatedViolations`,
       active violations are `["D"]`, AND `allRecordedViolations = ["A", "D"]` (exact source order,
       distinct from `D AND (A OR sat)` which gives `["D", "A"]`)!
    3. On `(missing "B" OR sat) AND viol "D"`, eliminated `"B"` stays in `eliminatedUncertain`,
       active uncertainties are `[]`, AND `allRecordedUncertain = [.missingFact "B"]`! -/
theorem b3_traced_or_preserves_reasons_on_viol_undet_conf_counterexample :
    let col : NormativeCollision :=
      ⟨"R1", "R2", .obligatory, .prohibited, ⟨"State", "measure", "ctx"⟩, "direct conflict"⟩
    let a := TracedVerdict.ofVerdict (Verdict.mkViol "A")
    let b := TracedVerdict.ofVerdict (Verdict.mkMissing "B")
    let c := TracedVerdict.ofVerdict (Verdict.mkConf col [] ["C"])
    let s := TracedVerdict.ofVerdict Verdict.mkSat
    let d := TracedVerdict.ofVerdict (Verdict.mkViol "D")
    let lhs := (a.or b).or c
    let rhs := a.or (b.or c)
    let noResurrectV := (a.or s).and d
    let swappedV := d.and (a.or s)
    let noResurrectU := (b.or s).and d
    lhs.verdict.status = .conf ∧
    rhs.verdict.status = .conf ∧
    lhs.allRecordedViolations = ["A", "C"] ∧
    rhs.allRecordedViolations = ["A", "C"] ∧
    lhs.verdict.violations = ["A", "C"] ∧
    rhs.verdict.violations = ["A", "C"] ∧
    lhs.allRecordedUncertain = [.missingFact "B"] ∧
    rhs.allRecordedUncertain = [.missingFact "B"] ∧
    lhs.verdict.collisions = [col] ∧
    rhs.verdict.collisions = [col] ∧
    noResurrectV.verdict.status = .viol ∧
    noResurrectV.verdict.violations = ["D"] ∧
    noResurrectV.eliminatedViolations = ["A"] ∧
    noResurrectV.allRecordedViolations = ["A", "D"] ∧
    swappedV.allRecordedViolations = ["D", "A"] ∧
    noResurrectU.verdict.status = .viol ∧
    noResurrectU.verdict.violations = ["D"] ∧
    noResurrectU.verdict.uncertain = [] ∧
    noResurrectU.eliminatedUncertain = [.missingFact "B"] ∧
    noResurrectU.allRecordedUncertain = [.missingFact "B"] := by
  decide

/-- B9 (Universal): `Verdict.and` preserves `hasNonBlankReasons = true`. -/
theorem verdict_and_preserves_nonBlankReasons (v1 v2 : Verdict)
    (h1 : v1.hasNonBlankReasons = true) (h2 : v2.hasNonBlankReasons = true) :
    (v1.and v2).hasNonBlankReasons = true := by
  simp only [Verdict.hasNonBlankReasons, Verdict.and, Bool.and_eq_true, List.all_append] at h1 h2 ⊢
  exact ⟨⟨⟨h1.1.1, h2.1.1⟩, ⟨h1.1.2, h2.1.2⟩⟩, ⟨h1.2, h2.2⟩⟩

/-- B9 (Universal): Every checked constructor returning `some v` guarantees
    `v.hasNonBlankReasons = true`. -/
theorem mkViolChecked_some_nonBlank (code : String) (ev : List String) (eu : List UncertaintyItem)
    (v : Verdict) (h : Verdict.mkViolChecked code ev eu = some v) :
    v.hasNonBlankReasons = true := by
  unfold Verdict.mkViolChecked at h
  cases hb : (Verdict.mkViol code ev eu).hasNonBlankReasons with
  | false => simp [hb] at h
  | true =>
    simp only [hb, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact hb

/-- B9 Regression: Empty, ASCII whitespace, and Unicode whitespace strings
    (including U+000B VT, U+000C FF, U+00A0 NBSP, U+2003 EM SPACE) are rejected
    by ALL six checked constructors! -/
theorem b9_checked_constructors_reject_blank_strings :
    let vt := String.ofList [Char.ofNat 0x000B]
    let ff := String.ofList [Char.ofNat 0x000C]
    let nbsp := String.ofList [Char.ofNat 0x00A0]
    let emsp := String.ofList [Char.ofNat 0x2003]
    Verdict.mkViolChecked "" = none ∧
    Verdict.mkViolChecked vt = none ∧
    Verdict.mkViolChecked ff = none ∧
    Verdict.mkViolChecked nbsp = none ∧
    Verdict.mkViolChecked emsp = none ∧
    Verdict.mkMissingChecked "" = none ∧
    Verdict.mkMissingChecked nbsp = none ∧
    Verdict.mkMissingChecked emsp = none ∧
    Verdict.mkOpenTextureChecked (.custom "") = none ∧
    Verdict.mkOpenTextureChecked (.custom vt) = none ∧
    Verdict.mkOpenTextureChecked (.custom emsp) = none ∧
    NormContext.mkChecked nbsp "act" "ctx" = none ∧
    NormativeCollision.mkChecked emsp "R2" .obligatory .prohibited ⟨"S", "a", "c"⟩ "d" = none ∧
    NormativeCollision.mkChecked "R1" "R2" .obligatory .prohibited ⟨"S", "a", "c"⟩ ff = none ∧
    Verdict.mkConfChecked ⟨"R1", "R2", .obligatory, .prohibited, ⟨"S", "a", "c"⟩, nbsp⟩ = none := by
  decide

/-! ### Epistemic Type Distinction: Evaluative Judicial Assessment vs Objective Fact -/

/-- Explicit type-level wrapper distinguishing judicial evaluative assessments
    (proportionality, pressing social need, fair balance, margin of appreciation)
    from objective pre-judgment facts (`SimpleDate`, `Nat`, closed treaty aims,
    statutory basis). Under objective-only evaluation, evaluative fields are
    mechanically locked to `.openToCourt` (`.unknown`). -/
inductive EvaluativeJudgment where
  | openToCourt
  | assumedYes
  | assumedNo
  deriving DecidableEq, Repr

/-- Default locked value for non-circular objective-only evaluation: leaves judicial
    balancing strictly open to the Court rather than echoing a pre-supplied verdict. -/
def EvaluativeJudgment.locked : EvaluativeJudgment := .openToCourt

/-- Project an `EvaluativeJudgment` to `TriBool` for conditional doctrinal evaluation. -/
def EvaluativeJudgment.toTriBool : EvaluativeJudgment → TriBool
  | .openToCourt => .unknown
  | .assumedYes  => .yes
  | .assumedNo   => .no

/-- Erase any caller-supplied evaluative assumption back to `.openToCourt`. -/
def EvaluativeJudgment.strip (_ : EvaluativeJudgment) : EvaluativeJudgment := .openToCourt

theorem evaluativeJudgment_locked_is_unknown :
    EvaluativeJudgment.locked.toTriBool = .unknown := rfl

theorem evaluativeJudgment_strip_always_unknown (e : EvaluativeJudgment) :
    e.strip.toTriBool = .unknown := rfl

theorem evaluativeJudgment_strip_idempotent (e : EvaluativeJudgment) :
    e.strip.strip = e.strip := rfl

end Echr.Core.Verdict

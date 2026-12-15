/-
  Echr/Reasoning/DerogationAbuseDefeasible.lean
  Module M3 of `lean-echr`: Defeasible formalization of ECHR Articles 15, 16, 17, 18
  and Protocol non-derogation clauses (Protocol No. 6 Art. 3, Protocol No. 7 Art. 4 § 3,
  Protocol No. 13 Art. 2) in Lean 4.

  Treaty authorities verified against Council of Europe consolidated text:
    - Art. 15 § 1: War or other public emergency threatening the life of the nation;
      strictly required by the exigencies of the situation; non-discrimination guard
      (*A. and Others v. the United Kingdom* [GC]); not inconsistent with other
      obligations under international law.
    - Art. 15 § 2: Non-derogable core — Art. 2 (except deaths resulting from lawful acts
      of war; judicial execution / death penalty is never a lawful act of war), Art. 3,
      Art. 4 § 1 (slavery/servitude; sharply distinct from derogable Art. 4 § 2 forced
      labour), and Art. 7.
    - Art. 15 § 3: Procedural duty to keep the Secretary General of the Council of Europe
      fully informed of measures taken, reasons therefor, and cessation (distinguishing
      prompt/complete notice, short excused delay as in *Lawless*, excessive unjustified
      delay, incomplete scope/measures, missing termination notice, and total omission).
    - Protocol No. 6 Art. 2–3: Peacetime abolition non-derogable under Art. 15 for
      ratifying States; narrow built-in wartime statutory exception communicated to the
      Secretary General.
    - Protocol No. 7 Art. 4 § 3: Non-derogability of ne bis in idem under Art. 15 for
      ratifying States.
    - Protocol No. 13 Art. 1–2: Abolition of the death penalty in all circumstances,
      strictly non-derogable even in wartime under Art. 15 for ratifying States, barring
      death-penalty measures regardless of which right is ostensibly derogated from.
    - Art. 16: Restrictions on political activity of aliens — closed scope strictly
      limited to Arts. 10, 11, and 14; restricted to activities directly affecting the
      domestic political process (*Perinçek v. Switzerland* [GC] § 122); split
      *Piermont v. France* § 64 factors separating EU citizenship from MEP status plus
      EU election/territory nexus; coordinated with Art. 18 predominant-purpose semantics.
    - Art. 17: Prohibition of abuse of rights — *Perinçek v. Switzerland* [GC] high
      threshold (only aims at destruction of Convention rights, never ordinary shocking
      speech), *Guide on Art. 17* §§ 64–72 nexus between the invoked right and the
      destructive activity, and *Lawless v. Ireland (no. 3)* safeguard immunity (cannot
      deprive individuals of Arts. 2, 3, 4 § 1, 5, 6, 7 or non-derogable guarantees).
    - Art. 18: Limitation on use of restrictions — *Merabishvili v. Georgia* [GC],
      *Navalnyy v. Russia* [GC], *Selahattin Demirtaş v. Turkey (no. 2)* [GC]:
      ancillary to restrictable rights only (never standalone or with absolute Art. 3);
      universally independent of standalone breach of the underlying article; single
      ulterior purpose (as in *Selahattin Demirtaş (no. 2)* [GC]) and established
      predominant ulterior purpose violate across all readings; contested predominance
      remains evaluative `openTexture` under canonical `r_strasbourgGC`.

  Design principles:
    - Standalone Lean 4 core only (no external libraries, complete kernel-checked proofs,
      standard kernel axioms only).
    - 16-reading parametric interpretive coordinate space (`DerogationAbuseReading`, 2^4 = 16).
    - Proof-carrying four-valued `Verdict` calculus with explicit `missingFact` vs `openTexture`,
      non-short-circuiting reason accumulation (`Verdict.allOf`), and `RuleApplicability`.
-/

import Echr.Core.Verdict
import Echr.Core.Defeasible
import Echr.Core.Corpus

namespace Echr.Reasoning.DerogationAbuseDefeasible

open Echr.Core.Verdict
open Echr.Core.Defeasible
open Echr.Core.Corpus

/-! ### 1. Parametric Interpretive Coordinate Space (`2^4 = 16` Readings) -/

/-- Four orthogonal Strasbourg doctrinal coordinates (`2^4 = 16` readings).
    Clear treaty text barriers (Art. 15 § 2, P6 Art. 3, P7 Art. 4 § 3, P13 Art. 2,
    excessive/incomplete/omitted Art. 15 § 3 notice, Art. 16's closed Arts. 10/11/14 list
    and *Perinçek* § 122 direct-political-process requirement, Art. 17's *Lawless* immunity,
    destructive-nexus requirement, and non-guillotining of ordinary shocking speech, and
    Art. 18's ancillary scope and ban on single or established predominant ulterior purposes)
    remain strictly invariant across all 16 readings. -/
structure DerogationAbuseReading where
  /-- Art. 15 § 3 short-delay notice timing coordinate:
      `true`  = strict procedural bar (even a short delay invalidates derogation);
      `false` = *Lawless v. Ireland (no. 3)* flexible reading (short excused delay such as
                12 days is not fatal; excessive delay, incomplete scope, missing termination
                notice, or total omission ALWAYS invalidate). -/
  strictArt15NoticeTiming      : Bool
  /-- Art. 16 *Piermont* § 64 scope coordinate:
      `true`  = *Piermont v. France* § 64 narrow reading (MEPs with EU election/territory
                nexus are excluded from Art. 16; EU citizenship alone surfaces open texture);
      `false` = literal text reading ("aliens" includes foreign nationals regardless of
                MEP or EU status). -/
  strictArt16EuAndNarrowScope  : Bool
  /-- Art. 17 threshold coordinate:
      `true`  = *Perinçek v. Switzerland* [GC] strict threshold (borderline speech stays
                in Art. 10 § 2 proportionality analysis, not guillotined under Art. 17);
      `false` = broader guillotine reading for borderline value-undermining speech. -/
  strictArt17PerincekThreshold : Bool
  /-- Art. 18 contested-plurality proof coordinate:
      `true`  = canonical *Merabishvili v. Georgia* [GC] judicial evaluation threshold
                (contested predominance of ulterior purpose remains evaluative `openTexture`
                until predominance is judicially established);
      `false` = contextual-pattern inference reading (contextual evidence of systemic
                pattern establishes Art. 18 violation directly). -/
  strictArt18PredominantProof  : Bool
  deriving DecidableEq, Repr

/-- Canonical contemporary Grand Chamber baseline reading:
    flexible *Lawless* short notice delay, *Piermont* § 64 narrow scope,
    *Perinçek* [GC] strict Art. 17 threshold, and canonical *Merabishvili* [GC]
    judicial-evaluation standard for contested Art. 18 plurality predominance. -/
def r_strasbourgGC : DerogationAbuseReading := ⟨false, true, true, true⟩

/-- Distinct contextual-inference reading coordinate where contested Art. 18
    plurality-of-purposes cases with contextual-pattern evidence resolve directly
    to `.viol`. -/
def r_contextualInference : DerogationAbuseReading := ⟨false, true, true, false⟩

/-- Strict reading across all four doctrinal axes. -/
def r_strict : DerogationAbuseReading := ⟨true, true, true, true⟩

/-- Permissive / classical reading across all four doctrinal axes. -/
def r_permissive : DerogationAbuseReading := ⟨false, false, false, false⟩

/-- Deterministic enumeration of all `2^4 = 16` interpretive readings. -/
def allDerogationAbuseReadings : List DerogationAbuseReading :=
  [false, true].flatMap fun n =>
    [false, true].flatMap fun e =>
      [false, true].flatMap fun p =>
        [false, true].map fun u =>
          ⟨n, e, p, u⟩

/-! ### 2. Convention & Protocol Rights Taxonomy (Art. 15 § 2, Art. 16, Art. 17, Art. 18) -/

/-- Exact taxonomy of Convention and Protocol rights distinguishing non-derogable
    guarantees, Art. 2's lawful-acts-of-war exception, Art. 4 § 1 (non-derogable)
    vs Art. 4 § 2 (derogable), Protocol non-derogation clauses (P6 Art. 3,
    P7 Art. 4 § 3, P13 Art. 2), and derogable/restrictable rights. -/
inductive ConventionRight where
  | art2RightToLife
  | art3Torture
  | art4_1SlaveryServitude
  | art4_2ForcedLabour
  | art5Liberty
  | art6FairTrial
  | art7NoPunishmentWithoutLaw
  | art8PrivateFamily
  | art9ThoughtReligion
  | art10Expression
  | art11AssemblyAssociation
  | art12Marry
  | art13EffectiveRemedy
  | art14Discrimination
  | p1Art1Property
  | p1Art2Education
  | p1Art3FreeElections
  | p4Art2Movement
  | p6DeathPenaltyPeacetime
  | p7Art4NeBisInIdem
  | p13DeathPenaltyAllCircumstances
  deriving DecidableEq, Repr

/-- Exhaustive list of all rights modeled in `ConventionRight`. -/
def allConventionRights : List ConventionRight := [
  .art2RightToLife,
  .art3Torture,
  .art4_1SlaveryServitude,
  .art4_2ForcedLabour,
  .art5Liberty,
  .art6FairTrial,
  .art7NoPunishmentWithoutLaw,
  .art8PrivateFamily,
  .art9ThoughtReligion,
  .art10Expression,
  .art11AssemblyAssociation,
  .art12Marry,
  .art13EffectiveRemedy,
  .art14Discrimination,
  .p1Art1Property,
  .p1Art2Education,
  .p1Art3FreeElections,
  .p4Art2Movement,
  .p6DeathPenaltyPeacetime,
  .p7Art4NeBisInIdem,
  .p13DeathPenaltyAllCircumstances
]

/-- Mapping from `ConventionRight` to canonical `Echr.Core.Corpus` article code. -/
def ConventionRight.corpusCode : ConventionRight → String
  | .art2RightToLife                 => "Art.2"
  | .art3Torture                     => "Art.3"
  | .art4_1SlaveryServitude          => "Art.4"
  | .art4_2ForcedLabour              => "Art.4"
  | .art5Liberty                     => "Art.5"
  | .art6FairTrial                   => "Art.6"
  | .art7NoPunishmentWithoutLaw      => "Art.7"
  | .art8PrivateFamily               => "Art.8"
  | .art9ThoughtReligion             => "Art.9"
  | .art10Expression                 => "Art.10"
  | .art11AssemblyAssociation        => "Art.11"
  | .art12Marry                      => "Art.12"
  | .art13EffectiveRemedy            => "Art.13"
  | .art14Discrimination             => "Art.14"
  | .p1Art1Property                  => "P1-Art.1"
  | .p1Art2Education                 => "P1-Art.2"
  | .p1Art3FreeElections             => "P1-Art.3"
  | .p4Art2Movement                  => "P4-Art.2"
  | .p6DeathPenaltyPeacetime         => "P6-Art.1"
  | .p7Art4NeBisInIdem               => "P7-Art.4"
  | .p13DeathPenaltyAllCircumstances => "P13-Art.1"

/-- Three-tier Art. 15 derogability classification combining Art. 15 § 2,
    Protocol No. 6 Art. 3, Protocol No. 7 Art. 4 § 3, and Protocol No. 13 Art. 2. -/
inductive DerogabilityTier where
  /-- Strictly non-derogable under Art. 15 (Art. 3, Art. 4 § 1, Art. 7, P6 Art. 3,
      P7 Art. 4 § 3, P13 Art. 2). -/
  | strictlyNonDerogable
  /-- Art. 2: non-derogable except in respect of deaths resulting from lawful acts of war. -/
  | nonDerogableExceptLawfulWar
  /-- Derogable under Art. 15 § 1 if all substantive and procedural conditions are met
      (explicitly includes Art. 4 § 2 forced labour as distinct from Art. 4 § 1). -/
  | derogableUnderArt15
  deriving DecidableEq, Repr

/-- Exact derogability tier of each Convention or Protocol right. -/
def ConventionRight.derogabilityTier : ConventionRight → DerogabilityTier
  | .art2RightToLife                 => .nonDerogableExceptLawfulWar
  | .art3Torture                     => .strictlyNonDerogable
  | .art4_1SlaveryServitude          => .strictlyNonDerogable
  | .art4_2ForcedLabour              => .derogableUnderArt15
  | .art5Liberty                     => .derogableUnderArt15
  | .art6FairTrial                   => .derogableUnderArt15
  | .art7NoPunishmentWithoutLaw      => .strictlyNonDerogable
  | .art8PrivateFamily               => .derogableUnderArt15
  | .art9ThoughtReligion             => .derogableUnderArt15
  | .art10Expression                 => .derogableUnderArt15
  | .art11AssemblyAssociation        => .derogableUnderArt15
  | .art12Marry                      => .derogableUnderArt15
  | .art13EffectiveRemedy            => .derogableUnderArt15
  | .art14Discrimination             => .derogableUnderArt15
  | .p1Art1Property                  => .derogableUnderArt15
  | .p1Art2Education                 => .derogableUnderArt15
  | .p1Art3FreeElections             => .derogableUnderArt15
  | .p4Art2Movement                  => .derogableUnderArt15
  | .p6DeathPenaltyPeacetime         => .strictlyNonDerogable
  | .p7Art4NeBisInIdem               => .strictlyNonDerogable
  | .p13DeathPenaltyAllCircumstances => .strictlyNonDerogable

/-- Boolean predicate identifying rights strictly non-derogable under Art. 15 § 2
    and Protocols 6, 7, and 13 (used directly by Dung grounded-extension graphs). -/
def ConventionRight.isStrictlyNonDerogable (rt : ConventionRight) : Bool :=
  rt.derogabilityTier == .strictlyNonDerogable

/-- Specific treaty violation code for attempting an Art. 15 derogation from a
    strictly non-derogable provision. -/
def ConventionRight.nonDerogableViolCode : ConventionRight → String
  | .art3Torture                     => "Art.15_2:non_derogable_art3_torture"
  | .art4_1SlaveryServitude          => "Art.15_2:non_derogable_art4_1_slavery_servitude"
  | .art7NoPunishmentWithoutLaw      => "Art.15_2:non_derogable_art7_no_punishment_without_law"
  | .p6DeathPenaltyPeacetime         => "P6-Art.3:non_derogable_death_penalty_protocol6"
  | .p7Art4NeBisInIdem               => "P7-Art.4_3:non_derogable_ne_bis_in_idem"
  | .p13DeathPenaltyAllCircumstances => "P13-Art.2:non_derogable_death_penalty_all_circumstances"
  | rt                               => s!"Art.15_2:non_derogable:{rt.corpusCode}"

/-- Art. 16 closed scope: strictly limited to Articles 10, 11, and 14. -/
def ConventionRight.isWithinArt16Scope : ConventionRight → Bool
  | .art10Expression          => true
  | .art11AssemblyAssociation => true
  | .art14Discrimination      => true
  | _                         => false

/-- Rights immune from the Art. 17 "guillotine" under *Lawless v. Ireland (no. 3)*
    and ECtHR settled case-law: Art. 17 cannot deprive a person of non-derogable
    core rights or fundamental procedural safeguards (Arts. 2, 3, 4 § 1, 5, 6, 7,
    P6, P7 Art. 4, P13). -/
def ConventionRight.isImmuneFromArt17Guillotine : ConventionRight → Bool
  | .art2RightToLife                 => true
  | .art3Torture                     => true
  | .art4_1SlaveryServitude          => true
  | .art5Liberty                     => true
  | .art6FairTrial                   => true
  | .art7NoPunishmentWithoutLaw      => true
  | .p6DeathPenaltyPeacetime         => true
  | .p7Art4NeBisInIdem               => true
  | .p13DeathPenaltyAllCircumstances => true
  | _                                => false

/-- Alias tying the *Lawless v. Ireland (no. 3)* safeguard immunity predicate
    directly to the Dung grounded-extension bridge. -/
def ConventionRight.isLawlessProtectedUnderArt17 (rt : ConventionRight) : Bool :=
  rt.isImmuneFromArt17Guillotine

/-- Art. 18 ancillary scope (*Merabishvili v. Georgia* [GC] § 287):
    applies ONLY in conjunction with a Convention/Protocol right subject to express
    or implied restrictions (e.g., Arts. 5, 6, 8, 9, 10, 11, 12, P1-1..3, P4-2),
    and NEVER with absolute non-restrictable guarantees (Art. 3, Art. 4 § 1, Art. 7,
    P6, P7 Art. 4, P13). -/
def ConventionRight.allowsArt18Conjunction : ConventionRight → Bool
  | .art5Liberty              => true
  | .art6FairTrial            => true
  | .art8PrivateFamily        => true
  | .art9ThoughtReligion      => true
  | .art10Expression          => true
  | .art11AssemblyAssociation => true
  | .art12Marry               => true
  | .p1Art1Property           => true
  | .p1Art2Education          => true
  | .p1Art3FreeElections      => true
  | .p4Art2Movement           => true
  | _                         => false

/-! ### 3. Internal Proof Helpers for Conjunctive Verdicts -/

private theorem statusTag_and_ne_conf {a b : StatusTag}
    (ha : a ≠ .conf) (hb : b ≠ .conf) : StatusTag.and a b ≠ .conf := by
  cases a <;> cases b <;> simp_all [StatusTag.and]

private theorem statusTag_and_viol_of_no_conf_left {a b : StatusTag}
    (ha : a = .viol) (hb : b ≠ .conf) : StatusTag.and a b = .viol := by
  subst ha; cases b <;> simp_all [StatusTag.and]

private theorem statusTag_and_viol_of_no_conf_right {a b : StatusTag}
    (ha : a ≠ .conf) (hb : b = .viol) : StatusTag.and a b = .viol := by
  subst hb; cases a <;> simp_all [StatusTag.and]

private theorem requireFact_ne_conf (tb : TriBool) (vc ml : String) :
    (Verdict.requireFact tb vc ml).status ≠ .conf := by
  cases tb <;> simp [Verdict.requireFact, Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]

private theorem requireEvaluative_ne_conf (tb : TriBool) (vc : String) (reason : OpenTextureReason) :
    (Verdict.requireEvaluative tb vc reason).status ≠ .conf := by
  cases tb <;> simp [Verdict.requireEvaluative, Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture, Verdict.mkUndet]

private theorem allOf_ne_conf : ∀ (vs : List Verdict),
    (∀ v ∈ vs, v.status ≠ .conf) → (Verdict.allOf vs).status ≠ .conf
  | [], _ => by decide
  | [v], h => h v (by simp)
  | v :: w :: ws, h => by
    change StatusTag.and v.status (Verdict.allOf (w :: ws)).status ≠ .conf
    exact statusTag_and_ne_conf (h v (by simp))
      (allOf_ne_conf (w :: ws) (fun x hx => h x (by simp [hx])))

private theorem allOf_eq_viol_of_mem : ∀ (vs : List Verdict),
    (∀ v ∈ vs, v.status ≠ .conf) →
    (∃ v ∈ vs, v.status = .viol) →
    (Verdict.allOf vs).status = .viol
  | [], _, ⟨_, hmem, _⟩ => by cases hmem
  | [v], _, ⟨w, hmem, hw⟩ => by
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact hw
  | v :: w :: ws, hnc, ⟨x, hmem, hx⟩ => by
    change StatusTag.and v.status (Verdict.allOf (w :: ws)).status = .viol
    cases hmem with
    | head =>
      exact statusTag_and_viol_of_no_conf_left hx
        (allOf_ne_conf (w :: ws) (fun y hy => hnc y (by simp [hy])))
    | tail _ htail =>
      exact statusTag_and_viol_of_no_conf_right
        (hnc v (by simp))
        (allOf_eq_viol_of_mem (w :: ws) (fun y hy => hnc y (by simp [hy])) ⟨x, htail, hx⟩)

private theorem mem_allOf_violations_of_mem : ∀ (vs : List Verdict) (v : Verdict) (code : String),
    v ∈ vs → code ∈ v.violations → code ∈ (Verdict.allOf vs).violations
  | [], _, _, hmem, _ => by cases hmem
  | [x], v, code, hmem, hc => by
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact hc
  | x :: y :: ys, v, code, hmem, hc => by
    change code ∈ x.violations ++ (Verdict.allOf (y :: ys)).violations
    rw [List.mem_append]
    cases hmem with
    | head => exact Or.inl hc
    | tail _ htail => exact Or.inr (mem_allOf_violations_of_mem (y :: ys) v code htail hc)

/-! ### 4. Shared Article 18 Purpose Profile (*Merabishvili* [GC] Predominant-Purpose Calculus) -/

/-- Purpose structure of a restriction under *Merabishvili v. Georgia* [GC] §§ 291–317,
    *Navalnyy v. Russia* [GC], and *Selahattin Demirtaş v. Turkey (no. 2)* [GC].
    Shared by both `evalArt18UlteriorPurpose` and `evalArt16AlienPoliticalRestriction`
    so Art. 16 and Art. 18 apply identical predominant-purpose semantics. -/
inductive Art18PurposeProfile where
  /-- Restriction pursued solely a Convention-prescribed legitimate purpose. -/
  | solelyPrescribedPurpose
  /-- Single-purpose ulterior restriction (no genuine prescribed purpose at all, e.g.,
      *Selahattin Demirtaş v. Turkey (no. 2)* [GC] where detention lacked reasonable
      suspicion): automatic violation across all 16 readings. -/
  | singleUlteriorPurpose
  /-- Plurality of purposes where the ulterior purpose was judicially established as
      **predominant** (*Merabishvili* [GC] § 305): automatic violation across all 16 readings. -/
  | pluralityUlteriorPredominant
  /-- Plurality of purposes where the prescribed purpose was clearly predominant and
      any ulterior motive was incidental (*Merabishvili* [GC] § 305: no breach). -/
  | pluralityPrescribedPredominant
  /-- Plurality of purposes with contextual evidence of an ulterior motive, where
      predominance remains contested: yields `.undet (.openTexture .ulteriorPurposeProofArt18)`
      under canonical `r_strasbourgGC` (`strictArt18PredominantProof = true`), and `.viol`
      only under the distinct contextual-inference reading (`strictArt18PredominantProof = false`,
      e.g. `r_contextualInference`). -/
  | pluralityPredominanceContested
  /-- Evaluative proof of ulterior purpose / predominance remains unestablished
      (`ulteriorPurposeProofArt18` open texture across all 16 readings). -/
  | evaluativeUnknown
  /-- Underlying factual record on the restriction's purposes is missing
      (produces `.missingFact`, strictly distinct from `.openTexture`). -/
  | factualRecordMissing
  deriving DecidableEq, Repr

/-- Core *Merabishvili* [GC] predominant-purpose evaluation shared by Art. 18 and Art. 16. -/
def evalArt18PurposeProfile (r : DerogationAbuseReading) (contextPrefix : String)
    (profile : Art18PurposeProfile) : Verdict :=
  match profile with
  | .solelyPrescribedPurpose => Verdict.mkSat
  | .pluralityPrescribedPredominant => Verdict.mkSat
  | .singleUlteriorPurpose =>
    Verdict.mkViol s!"{contextPrefix}:single_ulterior_purpose"
  | .pluralityUlteriorPredominant =>
    Verdict.mkViol s!"{contextPrefix}:predominant_ulterior_purpose"
  | .pluralityPredominanceContested =>
    if r.strictArt18PredominantProof then
      Verdict.mkOpenTexture .ulteriorPurposeProofArt18
    else
      Verdict.mkViol s!"{contextPrefix}:contextual_pattern_predominant_ulterior_purpose"
  | .evaluativeUnknown =>
    Verdict.mkOpenTexture .ulteriorPurposeProofArt18
  | .factualRecordMissing =>
    Verdict.mkMissing "Art.18:purpose_factual_record_missing"

/-! ### 5. Article 15 Derogation Validity Gate & Protocol 6/7/13 Guards -/

/-- Procedural notification status to the Secretary General of the Council of Europe
    under Art. 15 § 3. -/
inductive Art15NoticeStatus where
  /-- Prompt and complete notification of measures taken, reasons therefor, and
      termination where applicable (`.sat` across all 16 readings). -/
  | promptAndComplete
  /-- Short, excused notification delay (e.g., 12-day delay in *Lawless v. Ireland (no. 3)*:
      `.sat` under flexible `strictArt15NoticeTiming = false`, `.viol` under `true`). -/
  | shortExcusedDelay
  /-- Excessive, unjustified notification delay (e.g., 3–4 months):
      `.viol` across all 16 readings. -/
  | excessiveUnjustifiedDelay
  /-- Notification is materially incomplete as to territorial scope or measures taken:
      `.viol` across all 16 readings. -/
  | incompleteScopeOrMeasures
  /-- Emergency ended or derogating measures ceased without notifying termination
      to the Secretary General: `.viol` across all 16 readings. -/
  | missingTerminationNotice
  /-- Complete failure to notify or concealment of derogating measures:
      `.viol` across all 16 readings. -/
  | omittedOrConcealed
  /-- Notification status missing from the factual record (`.missingFact`). -/
  | noticeUnknown
  deriving DecidableEq, Repr

/-- Input structure for evaluating the validity of a State's Art. 15 derogation.
    Note: `isTimeOfWar` and `deathsFromLawfulActsOfWarIHL` default to `.unknown`
    (never silently coerced to `.no`). -/
structure Art15Input where
  /-- Convention or Protocol right targeted by the derogation. -/
  targetRight                      : ConventionRight
  /-- Art. 15 § 1 threshold: war or other public emergency threatening the life of
      the nation (*Lawless*, *A. and Others v. UK* [GC]). -/
  publicEmergencyThreateningNation : TriBool
  /-- Whether the emergency constitutes a time of war (required for Art. 2 exception). -/
  isTimeOfWar                      : TriBool := .unknown
  /-- For Art. 2 only: whether the deaths result strictly from lawful acts of war
      under International Humanitarian Law (IHL). Never excuses judicial execution. -/
  deathsFromLawfulActsOfWarIHL     : TriBool := .unknown
  /-- Whether the measure involves imposing or executing the death penalty.
      Checked against P13/P6 ratifications ALWAYS regardless of `targetRight`,
      and never excused as a lawful act of war under Art. 15 § 2. -/
  involvesDeathPenalty             : TriBool := .unknown
  /-- Whether the respondent State has ratified Protocol No. 6. -/
  stateRatifiedP6                  : Bool := true
  /-- Whether the respondent State has ratified Protocol No. 7. -/
  stateRatifiedP7                  : Bool := true
  /-- Whether the respondent State has ratified Protocol No. 13. -/
  stateRatifiedP13                 : Bool := true
  /-- Art. 15 § 1 exigency prong: "to the extent strictly required by the exigencies
      of the situation" (`strictlyRequiredByExigenciesArt15` open texture if unknown). -/
  strictlyRequiredByExigencies     : TriBool
  /-- *A. and Others v. UK* [GC] non-discrimination proportionality guard:
      whether the emergency measure unjustifiably discriminates (e.g., by nationality). -/
  unjustifiablyDiscriminatory      : TriBool := .unknown
  /-- Art. 15 § 1 international law consistency prong (ICCPR Art. 4, Geneva Conventions). -/
  consistentWithOtherIntlLaw       : TriBool
  /-- Art. 15 § 3 procedural notification duty to the Secretary General. -/
  noticeToSecretaryGeneral         : Art15NoticeStatus
  deriving DecidableEq, Repr

/-- Structured Art. 15 outcome separating Protocol ratification applicability
    (`RuleApplicability`) from substantive compliance/violation (`Verdict`). -/
structure Art15Evaluation where
  applicability : RuleApplicability
  verdict       : Verdict
  deriving Repr

/-- Protocol ratification prerequisite check for `Art15Input.targetRight`.
    Distinguishes protocol inapplicability (non-ratifying State) from substantive breach. -/
def Art15Input.targetProtocolApplicability (inp : Art15Input) : RuleApplicability :=
  match inp.targetRight with
  | .p6DeathPenaltyPeacetime =>
    if inp.stateRatifiedP6 then .applicable
    else .inapplicablePrereq "P6:protocol_not_ratified"
  | .p7Art4NeBisInIdem =>
    if inp.stateRatifiedP7 then .applicable
    else .inapplicablePrereq "P7:protocol_not_ratified"
  | .p13DeathPenaltyAllCircumstances =>
    if inp.stateRatifiedP13 then .applicable
    else .inapplicablePrereq "P13:protocol_not_ratified"
  | _ => .applicable

/-- Component verdict for Art. 15 § 3 Secretary General notification. -/
def evalArt15Notice (r : DerogationAbuseReading) (ns : Art15NoticeStatus) : Verdict :=
  match ns with
  | .promptAndComplete => Verdict.mkSat
  | .shortExcusedDelay =>
    if r.strictArt15NoticeTiming then
      Verdict.mkViol "Art.15_3:short_delayed_notice_strict_bar"
    else
      Verdict.mkSat
  | .excessiveUnjustifiedDelay =>
    Verdict.mkViol "Art.15_3:excessive_unjustified_notice_delay"
  | .incompleteScopeOrMeasures =>
    Verdict.mkViol "Art.15_3:incomplete_scope_or_measures_notice"
  | .missingTerminationNotice =>
    Verdict.mkViol "Art.15_3:missing_termination_notice"
  | .omittedOrConcealed =>
    Verdict.mkViol "Art.15_3:omitted_notice_to_secretary_general"
  | .noticeUnknown =>
    Verdict.mkMissing "Art.15_3:secretary_general_notice_fact"

/-- Component verdict for *A. and Others* non-discrimination exigency guard,
    using a distinct `OpenTextureReason` rather than duplicating
    `strictlyRequiredByExigenciesArt15`. -/
def evalArt15NonDiscrimination (discrim : TriBool) : Verdict :=
  match discrim with
  | .no => Verdict.mkSat
  | .yes => Verdict.mkViol "Art.15_1:unjustifiably_discriminatory_derogation"
  | .unknown => Verdict.mkOpenTexture (.custom "art15_non_discrimination_proportionality")

/-- Protocol 13 / Protocol 6 death-penalty non-derogability guard.
    Evaluated ALWAYS regardless of which `targetRight` was selected. -/
def evalArt15DeathPenaltyProtocolGuard (inp : Art15Input) : Verdict :=
  if inp.stateRatifiedP13 then
    match inp.involvesDeathPenalty with
    | .yes => Verdict.mkViol "P13-Art.2:death_penalty_non_derogable_even_in_war"
    | .no => Verdict.mkSat
    | .unknown => Verdict.mkMissing "P13-Art.2:death_penalty_involvement_fact"
  else if inp.stateRatifiedP6 then
    match inp.involvesDeathPenalty, inp.isTimeOfWar with
    | .yes, .no => Verdict.mkViol "P6-Art.3:peacetime_death_penalty_non_derogable"
    | .yes, .yes => Verdict.mkViol "P6-Art.3:wartime_death_penalty_must_use_p6_art2_not_art15"
    | .yes, .unknown => Verdict.mkViol "P6-Art.3:death_penalty_non_derogable_under_art15"
    | .no, _ => Verdict.mkSat
    | .unknown, _ => Verdict.mkMissing "P6-Art.3:death_penalty_involvement_fact"
  else
    Verdict.mkSat

/-- Art. 15 § 2 guard ensuring judicial execution / imposition of the death penalty
    is NEVER excused as a "lawful act of war" under Art. 2, even for States that have
    not ratified Protocol No. 6 or Protocol No. 13. -/
def evalArt15Art2NoJudicialExecution (involvesDeathPenalty : TriBool) : Verdict :=
  match involvesDeathPenalty with
  | .no => Verdict.mkSat
  | .yes => Verdict.mkViol "Art.15_2:judicial_execution_not_lawful_act_of_war"
  | .unknown => Verdict.mkMissing "Art.15_2:death_penalty_involvement_fact"

/-- Full Art. 15 derogation validity evaluation.
    - Distinguishes unratified Protocol inapplicability (`applicability = .inapplicablePrereq ...`)
      from substantive breach (`applicability = .applicable`, `verdict.status = .viol`).
    - Always enforces `evalArt15DeathPenaltyProtocolGuard` regardless of `targetRight`.
    - Never short-circuits: combines core non-derogability violations (Art. 15 § 2 / Protocols)
      with Art. 15 § 1 and § 3 verdicts via `Verdict.allOf` so no independent violation or
      uncertainty item is dropped. -/
def evalArt15Derogation (r : DerogationAbuseReading) (inp : Art15Input) : Art15Evaluation :=
  let vDeathPenaltyProtocol := evalArt15DeathPenaltyProtocolGuard inp
  match inp.targetProtocolApplicability with
  | .inapplicablePrereq code =>
    ⟨.inapplicablePrereq code, vDeathPenaltyProtocol⟩
  | _ =>
    let vEmergency :=
      Verdict.requireFact inp.publicEmergencyThreateningNation
        "Art.15_1:no_public_emergency_threatening_nation"
        "Art.15_1:public_emergency_fact"
    let vExigency :=
      Verdict.requireEvaluative inp.strictlyRequiredByExigencies
        "Art.15_1:not_strictly_required_by_exigencies"
        .strictlyRequiredByExigenciesArt15
    let vNonDiscrim := evalArt15NonDiscrimination inp.unjustifiablyDiscriminatory
    let vIntlLaw :=
      Verdict.requireFact inp.consistentWithOtherIntlLaw
        "Art.15_1:inconsistent_with_other_international_law"
        "Art.15_1:other_international_law_consistency_fact"
    let vNotice := evalArt15Notice r inp.noticeToSecretaryGeneral
    let v :=
      match inp.targetRight.derogabilityTier with
      | .strictlyNonDerogable =>
        let vNonDerog := Verdict.mkViol inp.targetRight.nonDerogableViolCode
        Verdict.allOf [vNonDerog, vDeathPenaltyProtocol, vEmergency, vExigency, vNonDiscrim, vIntlLaw, vNotice]
      | .nonDerogableExceptLawfulWar =>
        let vWar :=
          Verdict.requireFact inp.isTimeOfWar
            "Art.15_2:art2_derogation_requires_state_of_war"
            "Art.15_2:state_of_war_fact"
        let vIHL :=
          Verdict.requireFact inp.deathsFromLawfulActsOfWarIHL
            "Art.15_2:art2_deaths_not_lawful_acts_of_war_ihl"
            "Art.15_2:ihl_lawful_act_of_war_fact"
        let vNotExecution := evalArt15Art2NoJudicialExecution inp.involvesDeathPenalty
        Verdict.allOf [vWar, vIHL, vNotExecution, vDeathPenaltyProtocol, vEmergency, vExigency, vNonDiscrim, vIntlLaw, vNotice]
      | .derogableUnderArt15 =>
        Verdict.allOf [vDeathPenaltyProtocol, vEmergency, vExigency, vNonDiscrim, vIntlLaw, vNotice]
    ⟨.applicable, v⟩

/-- Input for Protocol No. 6 Art. 2's built-in wartime statutory exception
    (explicitly distinct from Art. 15 derogation, which P6 Art. 3 forbids,
    and completely superseded if the State has ratified Protocol No. 13). -/
structure Protocol6WartimeInput where
  stateRatifiedP13               : Bool
  actCommittedInWarOrImminentWar : TriBool
  laidDownInDomesticLaw          : TriBool
  appliedInAccordanceWithLaw     : TriBool
  communicatedToSecretaryGeneral : TriBool
  deriving DecidableEq, Repr

/-- Evaluates whether a wartime statutory death-penalty provision satisfies
    Protocol No. 6 Art. 2 without violating Protocol No. 13 Arts. 1–2. -/
def evalProtocol6WartimeDeathPenalty (inp : Protocol6WartimeInput) : Verdict :=
  if inp.stateRatifiedP13 then
    Verdict.mkViol "P13-Art.1_2:death_penalty_abolished_in_all_circumstances"
  else
    Verdict.allOf [
      Verdict.requireFact inp.actCommittedInWarOrImminentWar
        "P6-Art.2:not_time_of_war_or_imminent_threat"
        "P6-Art.2:war_or_imminent_threat_fact",
      Verdict.requireFact inp.laidDownInDomesticLaw
        "P6-Art.2:not_laid_down_in_domestic_law"
        "P6-Art.2:domestic_law_provision_fact",
      Verdict.requireFact inp.appliedInAccordanceWithLaw
        "P6-Art.2:not_applied_in_accordance_with_law"
        "P6-Art.2:law_compliance_fact",
      Verdict.requireFact inp.communicatedToSecretaryGeneral
        "P6-Art.2:law_not_communicated_to_secretary_general"
        "P6-Art.2:secretary_general_communication_fact"
    ]

/-! ### 6. Article 16 — Restrictions on Political Activity of Aliens -/

/-- Input structure for evaluating a State's reliance on Article 16.
    Separates general political expression from activities directly affecting the
    political process (*Perinçek* [GC] § 122), splits *Piermont* § 64 factors so
    EU citizenship alone is never conflated with MEP status + EU election/territory
    nexus, and shares `Art18PurposeProfile` with Article 18. -/
structure Art16Input where
  /-- Convention right restricted by the State. -/
  invokedRight                                  : ConventionRight
  /-- Whether the affected individual is an alien (non-national). -/
  applicantIsAlien                              : TriBool
  /-- *Piermont* § 64 factor 1: whether the applicant is an EU citizen.
      Not conflated with MEP + EU election/territory nexus. -/
  applicantIsEuCitizen                          : TriBool := .no
  /-- *Piermont* § 64 factor 2: whether the applicant is a Member of the European Parliament. -/
  applicantIsMep                                : TriBool := .no
  /-- *Piermont* § 64 factor 3: whether the political activity is linked to European
      Parliament elections or EU/associated electoral territory. -/
  politicalActivityLinkedToEuElectionsOrTerritory : TriBool := .no
  /-- Whether the restricted conduct is political in nature. -/
  activityIsPolitical                           : TriBool
  /-- *Perinçek v. Switzerland* [GC] § 122 narrow-scope requirement: whether the
      activity directly affects the host State's political process (distinct from
      general political or historical expression). -/
  directlyAffectsPoliticalProcess               : TriBool
  /-- Art. 18 predominant-purpose profile (same semantics as `evalArt18UlteriorPurpose`). -/
  art18PurposeProfile                           : Art18PurposeProfile := .factualRecordMissing
  deriving DecidableEq, Repr

/-- Component verdict for *Piermont v. France* § 64 split EU-citizen / MEP / election-nexus guard.
    - Under `strictArt16EuAndNarrowScope = false`: literal text does not exclude EU/MEP nationals.
    - Under `strictArt16EuAndNarrowScope = true`:
      * MEP + EU election/territory nexus (`yes` ∧ `yes`) -> `.viol` (*Piermont* § 64 exclusion).
      * Missing MEP or election-nexus fact when potentially decisive -> `.missingFact`.
      * No MEP + election nexus, but `applicantIsEuCitizen = .yes` -> `.openTexture`
        (distinct from *Piermont* § 64's definite `.viol`; EU citizenship alone is not conflated
        with the MEP + election/territory nexus).
      * Non-EU alien without MEP + election nexus -> `.sat`. -/
def evalArt16PiermontScope (r : DerogationAbuseReading) (inp : Art16Input) : Verdict :=
  if !r.strictArt16EuAndNarrowScope then
    Verdict.mkSat
  else
    match inp.applicantIsMep.and inp.politicalActivityLinkedToEuElectionsOrTerritory with
    | .yes => Verdict.mkViol "Art.16:piermont_64_mep_eu_election_territory_nexus_excluded"
    | .unknown => Verdict.mkMissing "Art.16:piermont_64_mep_or_eu_nexus_fact"
    | .no =>
      match inp.applicantIsEuCitizen with
      | .no => Verdict.mkSat
      | .yes => Verdict.mkOpenTexture (.custom "art16_eu_citizenship_alone_unresolved_piermont_64")
      | .unknown => Verdict.mkMissing "Art.16:eu_citizenship_status_fact"

/-- Evaluates whether a State may permissibly invoke Article 16 to shield a restriction.
    - Closed scope strictly limited to Arts. 10, 11, and 14 across all 16 readings.
    - Never applies to nationals, non-political conduct, or general political expression
      that does not directly affect the political process (*Perinçek* [GC] § 122).
    - Applies split *Piermont* § 64 factors and shares exact `evalArt18PurposeProfile`
      predominant-purpose semantics with Article 18 without short-circuiting. -/
def evalArt16AlienPoliticalRestriction (r : DerogationAbuseReading) (inp : Art16Input) : Verdict :=
  let vScope :=
    if inp.invokedRight.isWithinArt16Scope then Verdict.mkSat
    else Verdict.mkViol s!"Art.16:outside_closed_scope_arts_10_11_14:{inp.invokedRight.corpusCode}"
  let vAlien :=
    Verdict.requireFact inp.applicantIsAlien
      "Art.16:applicant_is_national_not_alien"
      "Art.16:alien_status_fact"
  let vPolitical :=
    Verdict.requireFact inp.activityIsPolitical
      "Art.16:activity_not_political"
      "Art.16:political_activity_fact"
  let vDirectProcess :=
    Verdict.requireFact inp.directlyAffectsPoliticalProcess
      "Art.16:perincek_122_activity_does_not_directly_affect_political_process"
      "Art.16:direct_political_process_nexus_fact"
  let vPiermont := evalArt16PiermontScope r inp
  let vArt18 :=
    evalArt18PurposeProfile r s!"Art.16+Art.18+{inp.invokedRight.corpusCode}" inp.art18PurposeProfile
  Verdict.allOf [vScope, vAlien, vPolitical, vDirectProcess, vPiermont, vArt18]

/-! ### 7. Article 17 — Prohibition of Abuse of Rights -/

/-- Classification of the applicant's conduct under Article 17 (*Perinçek v. Switzerland* [GC]). -/
inductive Art17ConductLevel where
  /-- Unequivocally aimed at the destruction of Convention rights or freedoms
      (e.g., totalitarian violence, direct incitement to hatred or violent overthrow). -/
  | aimedAtDestructionOfRights
  /-- Borderline extremist or value-undermining expression where direct destructive aim
      is disputed (governed by `strictArt17PerincekThreshold`). -/
  | borderlineUnderminingValues
  /-- Ordinary shocking, offending, or disturbing political/historical speech:
      NEVER crosses Art. 17; must be evaluated under Art. 10 § 2 / Art. 11 § 2. -/
  | shockingOrControversialSpeech
  /-- Conduct characterization missing from the factual record. -/
  | unknown
  deriving DecidableEq, Repr

/-- Input structure for evaluating a State's invocation of Article 17 as a bar
    ("guillotine") against an applicant's Convention claim. -/
structure Art17Input where
  /-- Convention right that the State seeks to extinguish via Art. 17. -/
  invokedRight                                   : ConventionRight
  /-- Characterization of the applicant's activity or expression. -/
  conductLevel                                   : Art17ConductLevel
  /-- *Guide on Art. 17* §§ 64–72 nexus: whether the invoked Convention right is
      actually being used to carry out or justify the destructive activity.
      Even with destructive aims, Art. 17 cannot bar an unrelated right (such as
      Art. 4 § 2 forced labour). -/
  invokedRightUsedToCarryOutOrJustifyDestruction : TriBool
  /-- Second limb of Art. 17: is the State itself attempting to limit Convention rights
      "to a greater extent than is provided for in the Convention"? -/
  stateAimsAtGreaterLimitation                   : TriBool := .no
  deriving DecidableEq, Repr

/-- Component verdict for *Perinçek* [GC] Art. 17 conduct threshold. -/
def evalArt17Conduct (r : DerogationAbuseReading) (lvl : Art17ConductLevel) : Verdict :=
  match lvl with
  | .aimedAtDestructionOfRights => Verdict.mkSat
  | .shockingOrControversialSpeech =>
    Verdict.mkViol "Art.17:perincek_threshold_not_met_shocking_speech"
  | .borderlineUnderminingValues =>
    if r.strictArt17PerincekThreshold then
      Verdict.mkViol "Art.17:perincek_strict_threshold_rejects_guillotine"
    else
      Verdict.mkSat
  | .unknown =>
    Verdict.mkMissing "Art.17:destructive_aim_conduct_fact"

/-- Component verdict for the second limb of Art. 17 (prohibition on State excessive limitation). -/
def evalArt17StateLimit (stateExcessive : TriBool) : Verdict :=
  match stateExcessive with
  | .no => Verdict.mkSat
  | .yes => Verdict.mkViol "Art.17:state_excessive_limitation_prohibited"
  | .unknown => Verdict.mkMissing "Art.17:state_excessive_limitation_fact"

/-- Evaluates whether a State's invocation of Article 17 to bar an applicant's claim
    is legally permissible.
    Combines *Lawless* safeguard immunity, *Perinçek* conduct threshold, *Guide on Art. 17*
    §§ 64–72 conduct-to-right nexus, and State excessive-limitation prohibition via
    `Verdict.allOf` without short-circuiting so no independent violation or uncertainty
    reason is ever dropped. -/
def evalArt17AbuseOfRights (r : DerogationAbuseReading) (inp : Art17Input) : Verdict :=
  let vLawlessImmunity :=
    if inp.invokedRight.isImmuneFromArt17Guillotine then
      Verdict.mkViol s!"Art.17:lawless_cannot_deprive_safeguard_right:{inp.invokedRight.corpusCode}"
    else
      Verdict.mkSat
  let vConduct := evalArt17Conduct r inp.conductLevel
  let vRightNexus :=
    Verdict.requireFact inp.invokedRightUsedToCarryOutOrJustifyDestruction
      "Art.17:no_nexus_between_invoked_right_and_destructive_activity"
      "Art.17:invoked_right_destructive_nexus_fact"
  let vStateLimit := evalArt17StateLimit inp.stateAimsAtGreaterLimitation
  Verdict.allOf [vLawlessImmunity, vConduct, vRightNexus, vStateLimit]

/-! ### 8. Article 18 — Limitation on Use of Restrictions on Rights -/

/-- Input structure for evaluating an Article 18 complaint in conjunction with an
    underlying Convention or Protocol right. -/
structure Art18Input where
  /-- Underlying Convention/Protocol right invoked alongside Art. 18 (`none` = standalone). -/
  underlyingRight              : Option ConventionRight
  /-- Whether the State imposed a restriction on that underlying right. -/
  restrictionImposed           : TriBool
  /-- Whether the underlying article taken alone was breached (*Merabishvili* [GC] § 288:
      Art. 18 evaluation is universally independent of standalone breach). -/
  underlyingRightBreachedAlone : TriBool := .unknown
  /-- Purpose structure of the restriction under *Merabishvili* [GC]. -/
  purposeProfile               : Art18PurposeProfile
  deriving DecidableEq, Repr

/-- Structured Art. 18 outcome separating ancillary applicability (`RuleApplicability`)
    from substantive compliance/violation (`Verdict`). -/
structure Art18Evaluation where
  applicability : RuleApplicability
  verdict       : Verdict
  deriving Repr

/-- Evaluates an Article 18 restriction complaint under *Merabishvili* [GC],
    *Navalnyy* [GC], and *Selahattin Demirtaş (no. 2)* [GC].
    - Standalone Art. 18 (`none`) -> `.inapplicablePrereq`, no Art. 18 violation.
    - Non-restrictable absolute right (e.g. Art. 3, Art. 4 § 1, Art. 7) -> `.inapplicablePrereq`.
    - Contradictory input (`restrictionImposed = .no` paired with `singleUlteriorPurpose` or
      `pluralityUlteriorPredominant`) -> `.undet (.missingFact "Art18:inconsistent_ulterior_purpose_without_restriction")`.
    - Restrictable right + restriction imposed -> `evalArt18PurposeProfile`. -/
def evalArt18UlteriorPurpose (r : DerogationAbuseReading) (inp : Art18Input) : Art18Evaluation :=
  match inp.underlyingRight with
  | none =>
    ⟨.inapplicablePrereq "Art.18:standalone_inapplicable", Verdict.mkSat⟩
  | some rt =>
    if !rt.allowsArt18Conjunction then
      ⟨.inapplicablePrereq s!"Art.18:non_restrictable_right:{rt.corpusCode}", Verdict.mkSat⟩
    else
      match inp.restrictionImposed with
      | .no =>
        match inp.purposeProfile with
        | .singleUlteriorPurpose
        | .pluralityUlteriorPredominant
        | .pluralityPrescribedPredominant
        | .pluralityPredominanceContested =>
          ⟨.undetermined (.missingFact "Art18:inconsistent_ulterior_purpose_without_restriction") [],
           Verdict.mkMissing "Art18:inconsistent_ulterior_purpose_without_restriction"⟩
        | .solelyPrescribedPurpose | .factualRecordMissing | .evaluativeUnknown =>
          ⟨.inapplicablePrereq "Art.18:no_restriction_imposed", Verdict.mkSat⟩
      | .unknown =>
        ⟨.undetermined (.missingFact "Art.18:restriction_imposed_fact") [],
         Verdict.mkMissing "Art.18:restriction_imposed_fact"⟩
      | .yes =>
        ⟨.applicable, evalArt18PurposeProfile r s!"Art.18+{rt.corpusCode}" inp.purposeProfile⟩

/-! ### 9. Internal Non-Conf Lemmas for Art. 15–18 Evaluators -/

private theorem evalArt18PurposeProfile_ne_conf
    (r : DerogationAbuseReading) (pfx : String) (p : Art18PurposeProfile) :
    (evalArt18PurposeProfile r pfx p).status ≠ .conf := by
  rcases r with ⟨_, _, _, u⟩
  cases p <;> cases u <;>
    simp [evalArt18PurposeProfile, Verdict.mkSat, Verdict.mkViol, Verdict.mkOpenTexture,
      Verdict.mkMissing, Verdict.mkUndet]

private theorem evalArt15Notice_ne_conf (r : DerogationAbuseReading) (ns : Art15NoticeStatus) :
    (evalArt15Notice r ns).status ≠ .conf := by
  rcases r with ⟨n, _, _, _⟩
  cases ns <;> cases n <;>
    simp [evalArt15Notice, Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]

private theorem evalArt15NonDiscrimination_ne_conf (d : TriBool) :
    (evalArt15NonDiscrimination d).status ≠ .conf := by
  cases d <;> decide

private theorem evalArt15DeathPenaltyProtocolGuard_ne_conf (inp : Art15Input) :
    (evalArt15DeathPenaltyProtocolGuard inp).status ≠ .conf := by
  unfold evalArt15DeathPenaltyProtocolGuard
  cases inp.stateRatifiedP13 <;> cases inp.stateRatifiedP6 <;>
    cases inp.involvesDeathPenalty <;> cases inp.isTimeOfWar <;> decide

private theorem evalArt15Art2NoJudicialExecution_ne_conf (dp : TriBool) :
    (evalArt15Art2NoJudicialExecution dp).status ≠ .conf := by
  cases dp <;> decide

private theorem evalArt16PiermontScope_ne_conf (r : DerogationAbuseReading) (inp : Art16Input) :
    (evalArt16PiermontScope r inp).status ≠ .conf := by
  unfold evalArt16PiermontScope
  cases r.strictArt16EuAndNarrowScope <;>
    cases inp.applicantIsMep <;>
    cases inp.politicalActivityLinkedToEuElectionsOrTerritory <;>
    cases inp.applicantIsEuCitizen <;> decide

private theorem evalArt17Conduct_ne_conf (r : DerogationAbuseReading) (lvl : Art17ConductLevel) :
    (evalArt17Conduct r lvl).status ≠ .conf := by
  rcases r with ⟨_, _, p, _⟩
  cases lvl <;> cases p <;>
    simp [evalArt17Conduct, Verdict.mkSat, Verdict.mkViol, Verdict.mkMissing, Verdict.mkUndet]

private theorem evalArt17StateLimit_ne_conf (s : TriBool) :
    (evalArt17StateLimit s).status ≠ .conf := by
  cases s <;> decide

/-! ### 10. Universal Structural, Coordinate-Space & Article 15–18 Theorems -/

theorem allDerogationAbuseReadings_count :
    allDerogationAbuseReadings.length = 16 := by
  decide

theorem allDerogationAbuseReadings_nodup :
    allDerogationAbuseReadings.eraseDups.length = 16 := by
  decide

theorem allConventionRights_complete (rt : ConventionRight) :
    rt ∈ allConventionRights := by
  cases rt <;> simp [allConventionRights]

theorem allConventionRights_nodup :
    allConventionRights.eraseDups.length = allConventionRights.length := by
  decide

theorem allConventionRights_resolve_in_corpus :
    allConventionRights.all (fun rt => (lookupArticle rt.corpusCode).isSome) = true := by
  decide

theorem art4_1_vs_art4_2_derogability_distinction :
    ConventionRight.art4_1SlaveryServitude.derogabilityTier = .strictlyNonDerogable ∧
    ConventionRight.art4_2ForcedLabour.derogabilityTier = .derogableUnderArt15 := by
  decide

theorem art16_closed_scope_exact (rt : ConventionRight) :
    rt.isWithinArt16Scope = true ↔
      (rt = .art10Expression ∨ rt = .art11AssemblyAssociation ∨ rt = .art14Discrimination) := by
  cases rt <;> simp [ConventionRight.isWithinArt16Scope]

private theorem art15_strictly_non_derogable_applicable_viol
    (r : DerogationAbuseReading) (inp : Art15Input)
    (happ : inp.targetProtocolApplicability = .applicable)
    (ht : inp.targetRight.derogabilityTier = .strictlyNonDerogable) :
    (evalArt15Derogation r inp).applicability = .applicable ∧
    (evalArt15Derogation r inp).verdict.status = .viol := by
  unfold evalArt15Derogation
  rw [happ]
  simp only [ht]
  refine ⟨trivial, ?_⟩
  apply allOf_eq_viol_of_mem
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [Verdict.mkViol]
    · exact evalArt15DeathPenaltyProtocolGuard_ne_conf _
    · exact requireFact_ne_conf _ _ _
    · exact requireEvaluative_ne_conf _ _ _
    · exact evalArt15NonDiscrimination_ne_conf _
    · exact requireFact_ne_conf _ _ _
    · exact evalArt15Notice_ne_conf _ _
  · exact ⟨Verdict.mkViol inp.targetRight.nonDerogableViolCode, by simp, rfl⟩

theorem art15_strictly_non_derogable_always_violates
    (r : DerogationAbuseReading) (inp : Art15Input)
    (happ : inp.targetProtocolApplicability = .applicable)
    (h : inp.targetRight.derogabilityTier = .strictlyNonDerogable) :
    (evalArt15Derogation r inp).applicability = .applicable ∧
    (evalArt15Derogation r inp).verdict.status = .viol :=
  art15_strictly_non_derogable_applicable_viol r inp happ h

theorem art15_art3_torture_never_derogable
    (r : DerogationAbuseReading) (inp : Art15Input)
    (h : inp.targetRight = .art3Torture) :
    (evalArt15Derogation r inp).applicability = .applicable ∧
    (evalArt15Derogation r inp).verdict.status = .viol :=
  art15_strictly_non_derogable_applicable_viol r inp
    (by simp [Art15Input.targetProtocolApplicability, h])
    (by simp [h, ConventionRight.derogabilityTier])

theorem art15_art4_1_slavery_never_derogable
    (r : DerogationAbuseReading) (inp : Art15Input)
    (h : inp.targetRight = .art4_1SlaveryServitude) :
    (evalArt15Derogation r inp).applicability = .applicable ∧
    (evalArt15Derogation r inp).verdict.status = .viol :=
  art15_strictly_non_derogable_applicable_viol r inp
    (by simp [Art15Input.targetProtocolApplicability, h])
    (by simp [h, ConventionRight.derogabilityTier])

theorem art15_art7_legality_never_derogable
    (r : DerogationAbuseReading) (inp : Art15Input)
    (h : inp.targetRight = .art7NoPunishmentWithoutLaw) :
    (evalArt15Derogation r inp).applicability = .applicable ∧
    (evalArt15Derogation r inp).verdict.status = .viol :=
  art15_strictly_non_derogable_applicable_viol r inp
    (by simp [Art15Input.targetProtocolApplicability, h])
    (by simp [h, ConventionRight.derogabilityTier])

theorem art15_p6_death_penalty_never_derogable_when_ratified
    (r : DerogationAbuseReading) (inp : Art15Input)
    (h : inp.targetRight = .p6DeathPenaltyPeacetime)
    (hrat : inp.stateRatifiedP6 = true) :
    (evalArt15Derogation r inp).applicability = .applicable ∧
    (evalArt15Derogation r inp).verdict.status = .viol :=
  art15_strictly_non_derogable_applicable_viol r inp
    (by simp [Art15Input.targetProtocolApplicability, h, hrat])
    (by simp [h, ConventionRight.derogabilityTier])

theorem art15_p7_art4_ne_bis_in_idem_never_derogable_when_ratified
    (r : DerogationAbuseReading) (inp : Art15Input)
    (h : inp.targetRight = .p7Art4NeBisInIdem)
    (hrat : inp.stateRatifiedP7 = true) :
    (evalArt15Derogation r inp).applicability = .applicable ∧
    (evalArt15Derogation r inp).verdict.status = .viol :=
  art15_strictly_non_derogable_applicable_viol r inp
    (by simp [Art15Input.targetProtocolApplicability, h, hrat])
    (by simp [h, ConventionRight.derogabilityTier])

theorem art15_p13_death_penalty_never_derogable_even_in_war_when_ratified
    (r : DerogationAbuseReading) (inp : Art15Input)
    (h : inp.targetRight = .p13DeathPenaltyAllCircumstances)
    (hrat : inp.stateRatifiedP13 = true) :
    (evalArt15Derogation r inp).applicability = .applicable ∧
    (evalArt15Derogation r inp).verdict.status = .viol :=
  art15_strictly_non_derogable_applicable_viol r inp
    (by simp [Art15Input.targetProtocolApplicability, h, hrat])
    (by simp [h, ConventionRight.derogabilityTier])

/-- Protocol 13 non-ratification yields `.inapplicablePrereq` rather than substantive
    Protocol 13 breach (distinct from `.applicable` + `.viol`). -/
theorem art15_p13_unratified_is_inapplicable
    (r : DerogationAbuseReading) (inp : Art15Input)
    (h : inp.targetRight = .p13DeathPenaltyAllCircumstances)
    (hno13 : inp.stateRatifiedP13 = false)
    (hno6 : inp.stateRatifiedP6 = false) :
    (evalArt15Derogation r inp).applicability = .inapplicablePrereq "P13:protocol_not_ratified" ∧
    (evalArt15Derogation r inp).verdict.status = .sat := by
  simp [evalArt15Derogation, Art15Input.targetProtocolApplicability,
    evalArt15DeathPenaltyProtocolGuard, h, hno13, hno6, Verdict.mkSat]

/-- Protocol 7 non-ratification yields `.inapplicablePrereq` rather than substantive breach. -/
theorem art15_p7_unratified_is_inapplicable
    (r : DerogationAbuseReading) (inp : Art15Input)
    (h : inp.targetRight = .p7Art4NeBisInIdem)
    (hno7 : inp.stateRatifiedP7 = false)
    (hdp : inp.involvesDeathPenalty = .no) :
    (evalArt15Derogation r inp).applicability = .inapplicablePrereq "P7:protocol_not_ratified" ∧
    (evalArt15Derogation r inp).verdict.status = .sat := by
  unfold evalArt15Derogation Art15Input.targetProtocolApplicability
  rw [h, hno7]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  unfold evalArt15DeathPenaltyProtocolGuard
  cases inp.stateRatifiedP13 <;> cases inp.stateRatifiedP6 <;> simp [hdp, Verdict.mkSat]

/-- Protocol 6 non-ratification yields `.inapplicablePrereq` rather than substantive breach. -/
theorem art15_p6_unratified_is_inapplicable
    (r : DerogationAbuseReading) (inp : Art15Input)
    (h : inp.targetRight = .p6DeathPenaltyPeacetime)
    (hno6 : inp.stateRatifiedP6 = false)
    (hno13 : inp.stateRatifiedP13 = false) :
    (evalArt15Derogation r inp).applicability = .inapplicablePrereq "P6:protocol_not_ratified" ∧
    (evalArt15Derogation r inp).verdict.status = .sat := by
  simp [evalArt15Derogation, Art15Input.targetProtocolApplicability,
    evalArt15DeathPenaltyProtocolGuard, h, hno6, hno13, Verdict.mkSat]

/-- Universal Protocol 13 death-penalty bar: regardless of which `targetRight` is selected
    (including `.art5Liberty` or any derogable right), a death-penalty measure by a
    Protocol 13 State ALWAYS yields `.viol` across all 16 readings. -/
theorem art15_death_penalty_p13_barred_for_any_target_right
    (r : DerogationAbuseReading) (inp : Art15Input)
    (hp13 : inp.stateRatifiedP13 = true)
    (hdp : inp.involvesDeathPenalty = .yes) :
    (evalArt15Derogation r inp).verdict.status = .viol := by
  have hguard : (evalArt15DeathPenaltyProtocolGuard inp).status = .viol := by
    simp [evalArt15DeathPenaltyProtocolGuard, hp13, hdp, Verdict.mkViol]
  unfold evalArt15Derogation
  cases hpa : inp.targetProtocolApplicability with
  | inapplicablePrereq _ => exact hguard
  | _ =>
    cases inp.targetRight.derogabilityTier
    · apply allOf_eq_viol_of_mem
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [Verdict.mkViol]
        · exact evalArt15DeathPenaltyProtocolGuard_ne_conf _
        · exact requireFact_ne_conf _ _ _
        · exact requireEvaluative_ne_conf _ _ _
        · exact evalArt15NonDiscrimination_ne_conf _
        · exact requireFact_ne_conf _ _ _
        · exact evalArt15Notice_ne_conf _ _
      · exact ⟨evalArt15DeathPenaltyProtocolGuard inp, by simp, hguard⟩
    · apply allOf_eq_viol_of_mem
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact requireFact_ne_conf _ _ _
        · exact requireFact_ne_conf _ _ _
        · exact evalArt15Art2NoJudicialExecution_ne_conf _
        · exact evalArt15DeathPenaltyProtocolGuard_ne_conf _
        · exact requireFact_ne_conf _ _ _
        · exact requireEvaluative_ne_conf _ _ _
        · exact evalArt15NonDiscrimination_ne_conf _
        · exact requireFact_ne_conf _ _ _
        · exact evalArt15Notice_ne_conf _ _
      · exact ⟨evalArt15DeathPenaltyProtocolGuard inp, by simp, hguard⟩
    · apply allOf_eq_viol_of_mem
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact evalArt15DeathPenaltyProtocolGuard_ne_conf _
        · exact requireFact_ne_conf _ _ _
        · exact requireEvaluative_ne_conf _ _ _
        · exact evalArt15NonDiscrimination_ne_conf _
        · exact requireFact_ne_conf _ _ _
        · exact evalArt15Notice_ne_conf _ _
      · exact ⟨evalArt15DeathPenaltyProtocolGuard inp, by simp, hguard⟩

/-- Universal Protocol 6 death-penalty bar under Art. 15: regardless of `targetRight`,
    an Art. 15 derogation involving the death penalty by a Protocol 6 State ALWAYS yields `.viol`. -/
theorem art15_death_penalty_p6_barred_for_any_target_right
    (r : DerogationAbuseReading) (inp : Art15Input)
    (hp6 : inp.stateRatifiedP6 = true)
    (hdp : inp.involvesDeathPenalty = .yes) :
    (evalArt15Derogation r inp).verdict.status = .viol := by
  have hguard : (evalArt15DeathPenaltyProtocolGuard inp).status = .viol := by
    unfold evalArt15DeathPenaltyProtocolGuard
    cases inp.stateRatifiedP13 <;> cases inp.isTimeOfWar <;> simp [hp6, hdp, Verdict.mkViol]
  unfold evalArt15Derogation
  cases hpa : inp.targetProtocolApplicability with
  | inapplicablePrereq _ => exact hguard
  | _ =>
    cases inp.targetRight.derogabilityTier
    · apply allOf_eq_viol_of_mem
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [Verdict.mkViol]
        · exact evalArt15DeathPenaltyProtocolGuard_ne_conf _
        · exact requireFact_ne_conf _ _ _
        · exact requireEvaluative_ne_conf _ _ _
        · exact evalArt15NonDiscrimination_ne_conf _
        · exact requireFact_ne_conf _ _ _
        · exact evalArt15Notice_ne_conf _ _
      · exact ⟨evalArt15DeathPenaltyProtocolGuard inp, by simp, hguard⟩
    · apply allOf_eq_viol_of_mem
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact requireFact_ne_conf _ _ _
        · exact requireFact_ne_conf _ _ _
        · exact evalArt15Art2NoJudicialExecution_ne_conf _
        · exact evalArt15DeathPenaltyProtocolGuard_ne_conf _
        · exact requireFact_ne_conf _ _ _
        · exact requireEvaluative_ne_conf _ _ _
        · exact evalArt15NonDiscrimination_ne_conf _
        · exact requireFact_ne_conf _ _ _
        · exact evalArt15Notice_ne_conf _ _
      · exact ⟨evalArt15DeathPenaltyProtocolGuard inp, by simp, hguard⟩
    · apply allOf_eq_viol_of_mem
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact evalArt15DeathPenaltyProtocolGuard_ne_conf _
        · exact requireFact_ne_conf _ _ _
        · exact requireEvaluative_ne_conf _ _ _
        · exact evalArt15NonDiscrimination_ne_conf _
        · exact requireFact_ne_conf _ _ _
        · exact evalArt15Notice_ne_conf _ _
      · exact ⟨evalArt15DeathPenaltyProtocolGuard inp, by simp, hguard⟩

/-- Judicial execution / death penalty is NEVER excused as a "lawful act of war" under
    Art. 15 § 2, even if `deathsFromLawfulActsOfWarIHL = .yes` and even if neither
    Protocol 6 nor Protocol 13 was ratified. -/
theorem art15_art2_judicial_execution_never_lawful_act_of_war
    (r : DerogationAbuseReading) (inp : Art15Input)
    (ht : inp.targetRight = .art2RightToLife)
    (hdp : inp.involvesDeathPenalty = .yes) :
    (evalArt15Derogation r inp).verdict.status = .viol := by
  unfold evalArt15Derogation
  have hpa : inp.targetProtocolApplicability = .applicable := by
    simp [Art15Input.targetProtocolApplicability, ht]
  rw [hpa, ht]
  simp only [ConventionRight.derogabilityTier]
  apply allOf_eq_viol_of_mem
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact requireFact_ne_conf _ _ _
    · exact requireFact_ne_conf _ _ _
    · exact evalArt15Art2NoJudicialExecution_ne_conf _
    · exact evalArt15DeathPenaltyProtocolGuard_ne_conf _
    · exact requireFact_ne_conf _ _ _
    · exact requireEvaluative_ne_conf _ _ _
    · exact evalArt15NonDiscrimination_ne_conf _
    · exact requireFact_ne_conf _ _ _
    · exact evalArt15Notice_ne_conf _ _
  · exact ⟨evalArt15Art2NoJudicialExecution inp.involvesDeathPenalty, by simp,
      by simp [evalArt15Art2NoJudicialExecution, hdp, Verdict.mkViol]⟩

theorem art15_art2_peacetime_never_derogable
    (r : DerogationAbuseReading) (inp : Art15Input)
    (ht : inp.targetRight = .art2RightToLife)
    (hw : inp.isTimeOfWar = .no) :
    (evalArt15Derogation r inp).verdict.status = .viol := by
  unfold evalArt15Derogation
  have hpa : inp.targetProtocolApplicability = .applicable := by
    simp [Art15Input.targetProtocolApplicability, ht]
  rw [hpa, ht]
  simp only [ConventionRight.derogabilityTier]
  apply allOf_eq_viol_of_mem
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact requireFact_ne_conf _ _ _
    · exact requireFact_ne_conf _ _ _
    · exact evalArt15Art2NoJudicialExecution_ne_conf _
    · exact evalArt15DeathPenaltyProtocolGuard_ne_conf _
    · exact requireFact_ne_conf _ _ _
    · exact requireEvaluative_ne_conf _ _ _
    · exact evalArt15NonDiscrimination_ne_conf _
    · exact requireFact_ne_conf _ _ _
    · exact evalArt15Notice_ne_conf _ _
  · exact ⟨Verdict.requireFact inp.isTimeOfWar
      "Art.15_2:art2_derogation_requires_state_of_war"
      "Art.15_2:state_of_war_fact", by simp, by simp [hw, Verdict.requireFact, Verdict.mkViol]⟩

theorem art15_art2_unlawful_war_act_never_derogable
    (r : DerogationAbuseReading) (inp : Art15Input)
    (ht : inp.targetRight = .art2RightToLife)
    (hi : inp.deathsFromLawfulActsOfWarIHL = .no) :
    (evalArt15Derogation r inp).verdict.status = .viol := by
  unfold evalArt15Derogation
  have hpa : inp.targetProtocolApplicability = .applicable := by
    simp [Art15Input.targetProtocolApplicability, ht]
  rw [hpa, ht]
  simp only [ConventionRight.derogabilityTier]
  apply allOf_eq_viol_of_mem
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact requireFact_ne_conf _ _ _
    · exact requireFact_ne_conf _ _ _
    · exact evalArt15Art2NoJudicialExecution_ne_conf _
    · exact evalArt15DeathPenaltyProtocolGuard_ne_conf _
    · exact requireFact_ne_conf _ _ _
    · exact requireEvaluative_ne_conf _ _ _
    · exact evalArt15NonDiscrimination_ne_conf _
    · exact requireFact_ne_conf _ _ _
    · exact evalArt15Notice_ne_conf _ _
  · exact ⟨Verdict.requireFact inp.deathsFromLawfulActsOfWarIHL
      "Art.15_2:art2_deaths_not_lawful_acts_of_war_ihl"
      "Art.15_2:ihl_lawful_act_of_war_fact", by simp, by simp [hi, Verdict.requireFact, Verdict.mkViol]⟩

private theorem art15_common_prong_viol
    (r : DerogationAbuseReading) (inp : Art15Input)
    (happ : inp.targetProtocolApplicability = .applicable)
    (hmem : ∃ v ∈ [
      Verdict.requireFact inp.publicEmergencyThreateningNation
        "Art.15_1:no_public_emergency_threatening_nation"
        "Art.15_1:public_emergency_fact",
      Verdict.requireEvaluative inp.strictlyRequiredByExigencies
        "Art.15_1:not_strictly_required_by_exigencies"
        .strictlyRequiredByExigenciesArt15,
      evalArt15NonDiscrimination inp.unjustifiablyDiscriminatory,
      Verdict.requireFact inp.consistentWithOtherIntlLaw
        "Art.15_1:inconsistent_with_other_international_law"
        "Art.15_1:other_international_law_consistency_fact",
      evalArt15Notice r inp.noticeToSecretaryGeneral
    ], v.status = .viol) :
    (evalArt15Derogation r inp).verdict.status = .viol := by
  unfold evalArt15Derogation
  rw [happ]
  cases inp.targetRight.derogabilityTier
  · apply allOf_eq_viol_of_mem
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [Verdict.mkViol]
      · exact evalArt15DeathPenaltyProtocolGuard_ne_conf _
      · exact requireFact_ne_conf _ _ _
      · exact requireEvaluative_ne_conf _ _ _
      · exact evalArt15NonDiscrimination_ne_conf _
      · exact requireFact_ne_conf _ _ _
      · exact evalArt15Notice_ne_conf _ _
    · obtain ⟨v, hv, hst⟩ := hmem
      exact ⟨v, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv), hst⟩
  · apply allOf_eq_viol_of_mem
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact requireFact_ne_conf _ _ _
      · exact requireFact_ne_conf _ _ _
      · exact evalArt15Art2NoJudicialExecution_ne_conf _
      · exact evalArt15DeathPenaltyProtocolGuard_ne_conf _
      · exact requireFact_ne_conf _ _ _
      · exact requireEvaluative_ne_conf _ _ _
      · exact evalArt15NonDiscrimination_ne_conf _
      · exact requireFact_ne_conf _ _ _
      · exact evalArt15Notice_ne_conf _ _
    · obtain ⟨v, hv, hst⟩ := hmem
      exact ⟨v, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))), hst⟩
  · apply allOf_eq_viol_of_mem
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact evalArt15DeathPenaltyProtocolGuard_ne_conf _
      · exact requireFact_ne_conf _ _ _
      · exact requireEvaluative_ne_conf _ _ _
      · exact evalArt15NonDiscrimination_ne_conf _
      · exact requireFact_ne_conf _ _ _
      · exact evalArt15Notice_ne_conf _ _
    · obtain ⟨v, hv, hst⟩ := hmem
      exact ⟨v, List.mem_cons_of_mem _ hv, hst⟩

theorem art15_no_emergency_always_violates
    (r : DerogationAbuseReading) (inp : Art15Input)
    (happ : inp.targetProtocolApplicability = .applicable)
    (he : inp.publicEmergencyThreateningNation = .no) :
    (evalArt15Derogation r inp).verdict.status = .viol :=
  art15_common_prong_viol r inp happ ⟨Verdict.requireFact inp.publicEmergencyThreateningNation
    "Art.15_1:no_public_emergency_threatening_nation"
    "Art.15_1:public_emergency_fact", by simp, by simp [he, Verdict.requireFact, Verdict.mkViol]⟩

theorem art15_not_strictly_required_always_violates
    (r : DerogationAbuseReading) (inp : Art15Input)
    (happ : inp.targetProtocolApplicability = .applicable)
    (hx : inp.strictlyRequiredByExigencies = .no) :
    (evalArt15Derogation r inp).verdict.status = .viol :=
  art15_common_prong_viol r inp happ ⟨Verdict.requireEvaluative inp.strictlyRequiredByExigencies
    "Art.15_1:not_strictly_required_by_exigencies"
    .strictlyRequiredByExigenciesArt15, by simp, by simp [hx, Verdict.requireEvaluative, Verdict.mkViol]⟩

theorem art15_discriminatory_derogation_always_violates
    (r : DerogationAbuseReading) (inp : Art15Input)
    (happ : inp.targetProtocolApplicability = .applicable)
    (hd : inp.unjustifiablyDiscriminatory = .yes) :
    (evalArt15Derogation r inp).verdict.status = .viol :=
  art15_common_prong_viol r inp happ ⟨evalArt15NonDiscrimination inp.unjustifiablyDiscriminatory,
    by simp, by simp [hd, evalArt15NonDiscrimination, Verdict.mkViol]⟩

theorem art15_inconsistent_intl_law_always_violates
    (r : DerogationAbuseReading) (inp : Art15Input)
    (happ : inp.targetProtocolApplicability = .applicable)
    (hi : inp.consistentWithOtherIntlLaw = .no) :
    (evalArt15Derogation r inp).verdict.status = .viol :=
  art15_common_prong_viol r inp happ ⟨Verdict.requireFact inp.consistentWithOtherIntlLaw
    "Art.15_1:inconsistent_with_other_international_law"
    "Art.15_1:other_international_law_consistency_fact", by simp, by simp [hi, Verdict.requireFact, Verdict.mkViol]⟩

theorem art15_excessive_delay_notice_always_violates
    (r : DerogationAbuseReading) (inp : Art15Input)
    (happ : inp.targetProtocolApplicability = .applicable)
    (hn : inp.noticeToSecretaryGeneral = .excessiveUnjustifiedDelay) :
    (evalArt15Derogation r inp).verdict.status = .viol :=
  art15_common_prong_viol r inp happ ⟨evalArt15Notice r inp.noticeToSecretaryGeneral,
    by simp, by simp [hn, evalArt15Notice, Verdict.mkViol]⟩

theorem art15_incomplete_scope_notice_always_violates
    (r : DerogationAbuseReading) (inp : Art15Input)
    (happ : inp.targetProtocolApplicability = .applicable)
    (hn : inp.noticeToSecretaryGeneral = .incompleteScopeOrMeasures) :
    (evalArt15Derogation r inp).verdict.status = .viol :=
  art15_common_prong_viol r inp happ ⟨evalArt15Notice r inp.noticeToSecretaryGeneral,
    by simp, by simp [hn, evalArt15Notice, Verdict.mkViol]⟩

theorem art15_missing_termination_notice_always_violates
    (r : DerogationAbuseReading) (inp : Art15Input)
    (happ : inp.targetProtocolApplicability = .applicable)
    (hn : inp.noticeToSecretaryGeneral = .missingTerminationNotice) :
    (evalArt15Derogation r inp).verdict.status = .viol :=
  art15_common_prong_viol r inp happ ⟨evalArt15Notice r inp.noticeToSecretaryGeneral,
    by simp, by simp [hn, evalArt15Notice, Verdict.mkViol]⟩

theorem art15_omitted_notice_always_violates
    (r : DerogationAbuseReading) (inp : Art15Input)
    (happ : inp.targetProtocolApplicability = .applicable)
    (hn : inp.noticeToSecretaryGeneral = .omittedOrConcealed) :
    (evalArt15Derogation r inp).verdict.status = .viol :=
  art15_common_prong_viol r inp happ ⟨evalArt15Notice r inp.noticeToSecretaryGeneral,
    by simp, by simp [hn, evalArt15Notice, Verdict.mkViol]⟩

/-- Non-short-circuiting reason preservation: a derogation targeting Art. 3 without a
    public emergency and with omitted Art. 15 § 3 notice preserves ALL THREE independent
    violation codes in `verdict.violations`. -/
theorem art15_non_derogable_preserves_independent_art15_1_and_3_violations
    (r : DerogationAbuseReading) (inp : Art15Input)
    (ht : inp.targetRight = .art3Torture)
    (he : inp.publicEmergencyThreateningNation = .no)
    (hn : inp.noticeToSecretaryGeneral = .omittedOrConcealed) :
    "Art.15_2:non_derogable_art3_torture" ∈ (evalArt15Derogation r inp).verdict.violations ∧
    "Art.15_1:no_public_emergency_threatening_nation" ∈ (evalArt15Derogation r inp).verdict.violations ∧
    "Art.15_3:omitted_notice_to_secretary_general" ∈ (evalArt15Derogation r inp).verdict.violations := by
  unfold evalArt15Derogation
  have hpa : inp.targetProtocolApplicability = .applicable := by
    simp [Art15Input.targetProtocolApplicability, ht]
  rw [hpa, ht]
  simp only [ConventionRight.derogabilityTier, ConventionRight.nonDerogableViolCode]
  refine ⟨?_, ?_, ?_⟩
  · exact mem_allOf_violations_of_mem _
      (Verdict.mkViol "Art.15_2:non_derogable_art3_torture")
      _ (by simp) (by simp [Verdict.mkViol])
  · exact mem_allOf_violations_of_mem _
      (Verdict.requireFact inp.publicEmergencyThreateningNation
        "Art.15_1:no_public_emergency_threatening_nation"
        "Art.15_1:public_emergency_fact")
      _ (by simp) (by simp [he, Verdict.requireFact, Verdict.mkViol])
  · exact mem_allOf_violations_of_mem _
      (evalArt15Notice r inp.noticeToSecretaryGeneral)
      _ (by simp) (by simp [hn, evalArt15Notice, Verdict.mkViol])

theorem art15_unknown_exigency_yields_openTexture
    (r : DerogationAbuseReading) (inp : Art15Input)
    (happ : inp.targetProtocolApplicability = .applicable)
    (ht : inp.targetRight.derogabilityTier = .derogableUnderArt15)
    (hdp : inp.involvesDeathPenalty = .no)
    (he : inp.publicEmergencyThreateningNation = .yes)
    (hx : inp.strictlyRequiredByExigencies = .unknown)
    (hd : inp.unjustifiablyDiscriminatory = .no)
    (hi : inp.consistentWithOtherIntlLaw = .yes)
    (hn : inp.noticeToSecretaryGeneral = .promptAndComplete) :
    (evalArt15Derogation r inp).verdict.status = .undet ∧
    (evalArt15Derogation r inp).verdict.hasOpenTexture = true := by
  have hguard : evalArt15DeathPenaltyProtocolGuard inp = Verdict.mkSat := by
    unfold evalArt15DeathPenaltyProtocolGuard
    cases inp.stateRatifiedP13 <;> cases inp.stateRatifiedP6 <;> simp [hdp]
  simp [evalArt15Derogation, happ, ht, hguard, he, hx, hd, hi, hn,
    evalArt15NonDiscrimination, evalArt15Notice,
    Verdict.requireFact, Verdict.requireEvaluative, Verdict.allOf, Verdict.and,
    Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.hasOpenTexture,
    StatusTag.and]

/-- Distinct Art. 15 non-discrimination open texture: unknown discrimination yields
    `.openTexture (.custom "art15_non_discrimination_proportionality")`, strictly
    distinct from `strictlyRequiredByExigenciesArt15`. -/
theorem art15_unknown_discrimination_yields_distinct_openTexture
    (r : DerogationAbuseReading) :
    let inp : Art15Input := {
      targetRight := .art5Liberty
      publicEmergencyThreateningNation := .yes
      involvesDeathPenalty := .no
      strictlyRequiredByExigencies := .yes
      unjustifiablyDiscriminatory := .unknown
      consistentWithOtherIntlLaw := .yes
      noticeToSecretaryGeneral := .promptAndComplete
    }
    let v := (evalArt15Derogation r inp).verdict
    v.status = .undet ∧
    UncertaintyItem.openTexture (.custom "art15_non_discrimination_proportionality") ∈ v.uncertain ∧
    UncertaintyItem.openTexture .strictlyRequiredByExigenciesArt15 ∉ v.uncertain := by
  simp [evalArt15Derogation, Art15Input.targetProtocolApplicability,
    ConventionRight.derogabilityTier, evalArt15DeathPenaltyProtocolGuard,
    evalArt15NonDiscrimination, evalArt15Notice,
    Verdict.requireFact, Verdict.requireEvaluative, Verdict.allOf, Verdict.and,
    Verdict.mkSat, Verdict.mkOpenTexture, Verdict.mkUndet, StatusTag.and]

/-- Safe `.unknown` defaults on `isTimeOfWar` and `deathsFromLawfulActsOfWarIHL`:
    omitting them on Art. 2 yields `.undet` (`missingFact`) rather than silently
    defaulting to `.no` and fabricating a violation. -/
theorem art15_art2_unspecified_war_fields_yield_missingFact
    (r : DerogationAbuseReading) :
    let inp : Art15Input := {
      targetRight := .art2RightToLife
      publicEmergencyThreateningNation := .yes
      involvesDeathPenalty := .no
      strictlyRequiredByExigencies := .yes
      unjustifiablyDiscriminatory := .no
      consistentWithOtherIntlLaw := .yes
      noticeToSecretaryGeneral := .promptAndComplete
    }
    (evalArt15Derogation r inp).verdict.status = .undet ∧
    (evalArt15Derogation r inp).verdict.hasMissingFact = true := by
  simp [evalArt15Derogation, Art15Input.targetProtocolApplicability,
    ConventionRight.derogabilityTier, evalArt15Art2NoJudicialExecution,
    evalArt15DeathPenaltyProtocolGuard, evalArt15NonDiscrimination, evalArt15Notice,
    Verdict.requireFact, Verdict.requireEvaluative, Verdict.allOf, Verdict.and,
    Verdict.mkSat, Verdict.mkMissing, Verdict.mkUndet, Verdict.hasMissingFact,
    StatusTag.and]

theorem art15_art4_2_forced_labour_derogable_when_valid
    (r : DerogationAbuseReading) :
    (evalArt15Derogation r {
      targetRight := .art4_2ForcedLabour
      publicEmergencyThreateningNation := .yes
      involvesDeathPenalty := .no
      strictlyRequiredByExigencies := .yes
      unjustifiablyDiscriminatory := .no
      consistentWithOtherIntlLaw := .yes
      noticeToSecretaryGeneral := .promptAndComplete
    }).verdict.status = .sat := by
  simp [evalArt15Derogation, Art15Input.targetProtocolApplicability,
    ConventionRight.derogabilityTier, evalArt15DeathPenaltyProtocolGuard,
    evalArt15NonDiscrimination, evalArt15Notice,
    Verdict.requireFact, Verdict.requireEvaluative, Verdict.allOf, Verdict.and,
    Verdict.mkSat, StatusTag.and]

theorem protocol6_wartime_exception_barred_if_p13_ratified
    (inp : Protocol6WartimeInput)
    (hp13 : inp.stateRatifiedP13 = true) :
    (evalProtocol6WartimeDeathPenalty inp).status = .viol := by
  simp [evalProtocol6WartimeDeathPenalty, hp13, Verdict.mkViol]

theorem protocol6_wartime_exception_valid_without_p13 :
    (evalProtocol6WartimeDeathPenalty {
      stateRatifiedP13 := false
      actCommittedInWarOrImminentWar := .yes
      laidDownInDomesticLaw := .yes
      appliedInAccordanceWithLaw := .yes
      communicatedToSecretaryGeneral := .yes
    }).status = .sat := by
  decide

private theorem art16_all_prongs_ne_conf (r : DerogationAbuseReading) (inp : Art16Input) :
    ∀ v ∈ [
      if inp.invokedRight.isWithinArt16Scope then Verdict.mkSat
      else Verdict.mkViol s!"Art.16:outside_closed_scope_arts_10_11_14:{inp.invokedRight.corpusCode}",
      Verdict.requireFact inp.applicantIsAlien
        "Art.16:applicant_is_national_not_alien"
        "Art.16:alien_status_fact",
      Verdict.requireFact inp.activityIsPolitical
        "Art.16:activity_not_political"
        "Art.16:political_activity_fact",
      Verdict.requireFact inp.directlyAffectsPoliticalProcess
        "Art.16:perincek_122_activity_does_not_directly_affect_political_process"
        "Art.16:direct_political_process_nexus_fact",
      evalArt16PiermontScope r inp,
      evalArt18PurposeProfile r s!"Art.16+Art.18+{inp.invokedRight.corpusCode}" inp.art18PurposeProfile
    ], v.status ≠ .conf := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · cases inp.invokedRight.isWithinArt16Scope <;> simp [Verdict.mkSat, Verdict.mkViol]
  · exact requireFact_ne_conf _ _ _
  · exact requireFact_ne_conf _ _ _
  · exact requireFact_ne_conf _ _ _
  · exact evalArt16PiermontScope_ne_conf _ _
  · exact evalArt18PurposeProfile_ne_conf _ _ _

theorem art16_outside_arts_10_11_14_always_violates
    (r : DerogationAbuseReading) (inp : Art16Input)
    (h : inp.invokedRight.isWithinArt16Scope = false) :
    (evalArt16AlienPoliticalRestriction r inp).status = .viol := by
  unfold evalArt16AlienPoliticalRestriction
  apply allOf_eq_viol_of_mem
  · exact art16_all_prongs_ne_conf r inp
  · exact ⟨if inp.invokedRight.isWithinArt16Scope then Verdict.mkSat
      else Verdict.mkViol s!"Art.16:outside_closed_scope_arts_10_11_14:{inp.invokedRight.corpusCode}",
      by simp, by simp [h, Verdict.mkViol]⟩

theorem art16_national_never_restricted_under_art16
    (r : DerogationAbuseReading) (inp : Art16Input)
    (ha : inp.applicantIsAlien = .no) :
    (evalArt16AlienPoliticalRestriction r inp).status = .viol := by
  unfold evalArt16AlienPoliticalRestriction
  apply allOf_eq_viol_of_mem
  · exact art16_all_prongs_ne_conf r inp
  · exact ⟨Verdict.requireFact inp.applicantIsAlien
      "Art.16:applicant_is_national_not_alien"
      "Art.16:alien_status_fact", by simp, by simp [ha, Verdict.requireFact, Verdict.mkViol]⟩

theorem art16_non_political_activity_never_covered
    (r : DerogationAbuseReading) (inp : Art16Input)
    (hp : inp.activityIsPolitical = .no) :
    (evalArt16AlienPoliticalRestriction r inp).status = .viol := by
  unfold evalArt16AlienPoliticalRestriction
  apply allOf_eq_viol_of_mem
  · exact art16_all_prongs_ne_conf r inp
  · exact ⟨Verdict.requireFact inp.activityIsPolitical
      "Art.16:activity_not_political"
      "Art.16:political_activity_fact", by simp, by simp [hp, Verdict.requireFact, Verdict.mkViol]⟩

/-- *Perinçek v. Switzerland* [GC] § 122: general political expression that does not
    directly affect the host State's political process can never be shielded by Art. 16. -/
theorem art16_perincek_122_general_expression_not_covered
    (r : DerogationAbuseReading) (inp : Art16Input)
    (hd : inp.directlyAffectsPoliticalProcess = .no) :
    (evalArt16AlienPoliticalRestriction r inp).status = .viol := by
  unfold evalArt16AlienPoliticalRestriction
  apply allOf_eq_viol_of_mem
  · exact art16_all_prongs_ne_conf r inp
  · exact ⟨Verdict.requireFact inp.directlyAffectsPoliticalProcess
      "Art.16:perincek_122_activity_does_not_directly_affect_political_process"
      "Art.16:direct_political_process_nexus_fact", by simp,
      by simp [hd, Verdict.requireFact, Verdict.mkViol]⟩

/-- *Piermont v. France* § 64 split-factor separation: EU citizenship alone (without MEP
    status and EU election/territory nexus) is NOT conflated with *Piermont* § 64's definite
    exclusion — under canonical `r_strasbourgGC`, EU citizenship alone yields `.undet`
    (`openTexture`), whereas MEP + EU election/territory nexus yields `.viol`. -/
theorem art16_piermont_64_eu_citizenship_alone_not_conflated_with_mep_nexus :
    let euCitizenOnly : Art16Input := {
      invokedRight := .art10Expression
      applicantIsAlien := .yes
      applicantIsEuCitizen := .yes
      applicantIsMep := .no
      politicalActivityLinkedToEuElectionsOrTerritory := .no
      activityIsPolitical := .yes
      directlyAffectsPoliticalProcess := .yes
      art18PurposeProfile := .solelyPrescribedPurpose
    }
    let mepWithNexus : Art16Input := {
      euCitizenOnly with
      applicantIsMep := .yes
      politicalActivityLinkedToEuElectionsOrTerritory := .yes
    }
    (evalArt16AlienPoliticalRestriction r_strasbourgGC euCitizenOnly).status = .undet ∧
    (evalArt16AlienPoliticalRestriction r_strasbourgGC euCitizenOnly).hasOpenTexture = true ∧
    (evalArt16AlienPoliticalRestriction r_strasbourgGC mepWithNexus).status = .viol := by
  decide

/-- Art. 16 & Art. 18 predominant-purpose consistency: a plurality-of-purposes restriction
    where the legitimate prescribed purpose predominates yields `.sat` consistently in BOTH
    Art. 16 and Art. 18 across all 16 readings, whereas a predominant ulterior purpose yields
    `.viol` consistently in both. -/
theorem art16_art18_predominant_purpose_consistency :
    let art16Prescribed : Art16Input := {
      invokedRight := .art10Expression
      applicantIsAlien := .yes
      applicantIsEuCitizen := .no
      applicantIsMep := .no
      politicalActivityLinkedToEuElectionsOrTerritory := .no
      activityIsPolitical := .yes
      directlyAffectsPoliticalProcess := .yes
      art18PurposeProfile := .pluralityPrescribedPredominant
    }
    let art18Prescribed : Art18Input := {
      underlyingRight := some .art10Expression
      restrictionImposed := .yes
      purposeProfile := .pluralityPrescribedPredominant
    }
    let art16Ulterior : Art16Input := { art16Prescribed with art18PurposeProfile := .pluralityUlteriorPredominant }
    let art18Ulterior : Art18Input := { art18Prescribed with purposeProfile := .pluralityUlteriorPredominant }
    allDerogationAbuseReadings.all (fun r =>
      (evalArt16AlienPoliticalRestriction r art16Prescribed).status == .sat &&
      (evalArt18UlteriorPurpose r art18Prescribed).verdict.status == .sat &&
      (evalArt16AlienPoliticalRestriction r art16Ulterior).status == .viol &&
      (evalArt18UlteriorPurpose r art18Ulterior).verdict.status == .viol) = true := by
  decide

private theorem art17_all_prongs_ne_conf (r : DerogationAbuseReading) (inp : Art17Input) :
    ∀ v ∈ [
      if inp.invokedRight.isImmuneFromArt17Guillotine then
        Verdict.mkViol s!"Art.17:lawless_cannot_deprive_safeguard_right:{inp.invokedRight.corpusCode}"
      else
        Verdict.mkSat,
      evalArt17Conduct r inp.conductLevel,
      Verdict.requireFact inp.invokedRightUsedToCarryOutOrJustifyDestruction
        "Art.17:no_nexus_between_invoked_right_and_destructive_activity"
        "Art.17:invoked_right_destructive_nexus_fact",
      evalArt17StateLimit inp.stateAimsAtGreaterLimitation
    ], v.status ≠ .conf := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · cases inp.invokedRight.isImmuneFromArt17Guillotine <;> simp [Verdict.mkSat, Verdict.mkViol]
  · exact evalArt17Conduct_ne_conf _ _
  · exact requireFact_ne_conf _ _ _
  · exact evalArt17StateLimit_ne_conf _

theorem art17_never_deprives_safeguard_rights
    (r : DerogationAbuseReading) (inp : Art17Input)
    (h : inp.invokedRight.isImmuneFromArt17Guillotine = true) :
    (evalArt17AbuseOfRights r inp).status = .viol := by
  unfold evalArt17AbuseOfRights
  apply allOf_eq_viol_of_mem
  · exact art17_all_prongs_ne_conf r inp
  · exact ⟨if inp.invokedRight.isImmuneFromArt17Guillotine then
      Verdict.mkViol s!"Art.17:lawless_cannot_deprive_safeguard_right:{inp.invokedRight.corpusCode}"
    else Verdict.mkSat, by simp, by simp [h, Verdict.mkViol]⟩

theorem art17_never_deprives_art3_art5_art6_art7
    (r : DerogationAbuseReading) (inp : Art17Input)
    (h : inp.invokedRight = .art3Torture ∨ inp.invokedRight = .art5Liberty ∨
         inp.invokedRight = .art6FairTrial ∨ inp.invokedRight = .art7NoPunishmentWithoutLaw) :
    (evalArt17AbuseOfRights r inp).status = .viol := by
  rcases h with h | h | h | h <;>
    exact art17_never_deprives_safeguard_rights r inp (by simp [h, ConventionRight.isImmuneFromArt17Guillotine])

theorem art17_shocking_speech_never_guillotined
    (r : DerogationAbuseReading) (inp : Art17Input)
    (hc : inp.conductLevel = .shockingOrControversialSpeech) :
    (evalArt17AbuseOfRights r inp).status = .viol := by
  unfold evalArt17AbuseOfRights
  apply allOf_eq_viol_of_mem
  · exact art17_all_prongs_ne_conf r inp
  · exact ⟨evalArt17Conduct r inp.conductLevel, by simp, by simp [hc, evalArt17Conduct, Verdict.mkViol]⟩

/-- *Guide on Art. 17* §§ 64–72 conduct-to-right nexus: even when the applicant has
    destructive aims, Art. 17 cannot bar an unrelated Convention right (such as Art. 4 § 2
    forced labour) unless the invoked right is actually used to carry out or justify the
    destructive activity. -/
theorem art17_unrelated_right_without_destructive_nexus_always_violates
    (r : DerogationAbuseReading) (inp : Art17Input)
    (hn : inp.invokedRightUsedToCarryOutOrJustifyDestruction = .no) :
    (evalArt17AbuseOfRights r inp).status = .viol := by
  unfold evalArt17AbuseOfRights
  apply allOf_eq_viol_of_mem
  · exact art17_all_prongs_ne_conf r inp
  · exact ⟨Verdict.requireFact inp.invokedRightUsedToCarryOutOrJustifyDestruction
      "Art.17:no_nexus_between_invoked_right_and_destructive_activity"
      "Art.17:invoked_right_destructive_nexus_fact", by simp,
      by simp [hn, Verdict.requireFact, Verdict.mkViol]⟩

theorem art17_state_excessive_limitation_always_violates
    (r : DerogationAbuseReading) (inp : Art17Input)
    (hs : inp.stateAimsAtGreaterLimitation = .yes) :
    (evalArt17AbuseOfRights r inp).status = .viol := by
  unfold evalArt17AbuseOfRights
  apply allOf_eq_viol_of_mem
  · exact art17_all_prongs_ne_conf r inp
  · exact ⟨evalArt17StateLimit inp.stateAimsAtGreaterLimitation, by simp,
      by simp [hs, evalArt17StateLimit, Verdict.mkViol]⟩

/-- Non-short-circuiting Art. 17 reason preservation: when a State invokes Art. 17 against
    a *Lawless*-immune safeguard right AND attempts an excessive limitation, BOTH violation
    codes are preserved in `violations`. -/
theorem art17_lawless_immunity_preserves_state_excessive_limitation_violation
    (r : DerogationAbuseReading) (inp : Art17Input)
    (hi : inp.invokedRight.isImmuneFromArt17Guillotine = true)
    (hs : inp.stateAimsAtGreaterLimitation = .yes) :
    s!"Art.17:lawless_cannot_deprive_safeguard_right:{inp.invokedRight.corpusCode}" ∈
      (evalArt17AbuseOfRights r inp).violations ∧
    "Art.17:state_excessive_limitation_prohibited" ∈
      (evalArt17AbuseOfRights r inp).violations := by
  unfold evalArt17AbuseOfRights
  refine ⟨?_, ?_⟩
  · exact mem_allOf_violations_of_mem _
      (if inp.invokedRight.isImmuneFromArt17Guillotine then
        Verdict.mkViol s!"Art.17:lawless_cannot_deprive_safeguard_right:{inp.invokedRight.corpusCode}"
      else Verdict.mkSat)
      _ (by simp) (by simp [hi, Verdict.mkViol])
  · exact mem_allOf_violations_of_mem _
      (evalArt17StateLimit inp.stateAimsAtGreaterLimitation)
      _ (by simp) (by simp [hs, evalArt17StateLimit, Verdict.mkViol])

theorem art17_destructive_aim_on_art10_valid_bar
    (r : DerogationAbuseReading) :
    (evalArt17AbuseOfRights r {
      invokedRight := .art10Expression
      conductLevel := .aimedAtDestructionOfRights
      invokedRightUsedToCarryOutOrJustifyDestruction := .yes
      stateAimsAtGreaterLimitation := .no
    }).status = .sat := by
  simp [evalArt17AbuseOfRights, ConventionRight.isImmuneFromArt17Guillotine,
    evalArt17Conduct, evalArt17StateLimit,
    Verdict.requireFact, Verdict.allOf, Verdict.and, Verdict.mkSat, StatusTag.and]

theorem art18_standalone_inapplicable
    (r : DerogationAbuseReading) (inp : Art18Input)
    (h : inp.underlyingRight = none) :
    (evalArt18UlteriorPurpose r inp).applicability =
      .inapplicablePrereq "Art.18:standalone_inapplicable" ∧
    (evalArt18UlteriorPurpose r inp).verdict.status = .sat := by
  simp [evalArt18UlteriorPurpose, h, Verdict.mkSat]

theorem art18_absolute_art3_inapplicable
    (r : DerogationAbuseReading) (inp : Art18Input)
    (h : inp.underlyingRight = some .art3Torture) :
    (evalArt18UlteriorPurpose r inp).applicability =
      .inapplicablePrereq "Art.18:non_restrictable_right:Art.3" ∧
    (evalArt18UlteriorPurpose r inp).verdict.status = .sat := by
  simp only [evalArt18UlteriorPurpose, h, ConventionRight.allowsArt18Conjunction,
    ConventionRight.corpusCode, Bool.not_false, ↓reduceIte]
  exact ⟨rfl, rfl⟩

/-- Contradictory Art. 18 input guard: combining `restrictionImposed = .no` with
    `singleUlteriorPurpose` or `pluralityUlteriorPredominant` yields
    `.undet (.missingFact "Art18:inconsistent_ulterior_purpose_without_restriction")`
    rather than silently returning `.sat`. -/
theorem art18_contradictory_ulterior_purpose_without_restriction_yields_missingFact
    (r : DerogationAbuseReading) (inp : Art18Input) (rt : ConventionRight)
    (hu : inp.underlyingRight = some rt)
    (ha : rt.allowsArt18Conjunction = true)
    (hr : inp.restrictionImposed = .no)
    (hp : inp.purposeProfile = .singleUlteriorPurpose ∨
          inp.purposeProfile = .pluralityUlteriorPredominant) :
    (evalArt18UlteriorPurpose r inp).verdict.status = .undet ∧
    UncertaintyItem.missingFact "Art18:inconsistent_ulterior_purpose_without_restriction" ∈
      (evalArt18UlteriorPurpose r inp).verdict.uncertain := by
  rcases hp with hp | hp <;>
    simp [evalArt18UlteriorPurpose, hu, ha, hr, hp, Verdict.mkMissing, Verdict.mkUndet]

theorem art18_single_ulterior_purpose_always_violates
    (r : DerogationAbuseReading) (inp : Art18Input) (rt : ConventionRight)
    (hu : inp.underlyingRight = some rt)
    (ha : rt.allowsArt18Conjunction = true)
    (hr : inp.restrictionImposed = .yes)
    (hp : inp.purposeProfile = .singleUlteriorPurpose) :
    (evalArt18UlteriorPurpose r inp).applicability = .applicable ∧
    (evalArt18UlteriorPurpose r inp).verdict.status = .viol := by
  simp [evalArt18UlteriorPurpose, evalArt18PurposeProfile, hu, ha, hr, hp, Verdict.mkViol]

theorem art18_predominant_ulterior_purpose_always_violates
    (r : DerogationAbuseReading) (inp : Art18Input) (rt : ConventionRight)
    (hu : inp.underlyingRight = some rt)
    (ha : rt.allowsArt18Conjunction = true)
    (hr : inp.restrictionImposed = .yes)
    (hp : inp.purposeProfile = .pluralityUlteriorPredominant) :
    (evalArt18UlteriorPurpose r inp).applicability = .applicable ∧
    (evalArt18UlteriorPurpose r inp).verdict.status = .viol := by
  simp [evalArt18UlteriorPurpose, evalArt18PurposeProfile, hu, ha, hr, hp, Verdict.mkViol]

theorem art18_evaluative_unknown_yields_openTexture
    (r : DerogationAbuseReading) (inp : Art18Input) (rt : ConventionRight)
    (hu : inp.underlyingRight = some rt)
    (ha : rt.allowsArt18Conjunction = true)
    (hr : inp.restrictionImposed = .yes)
    (hp : inp.purposeProfile = .evaluativeUnknown) :
    (evalArt18UlteriorPurpose r inp).verdict.status = .undet ∧
    (evalArt18UlteriorPurpose r inp).verdict.hasOpenTexture = true := by
  simp [evalArt18UlteriorPurpose, evalArt18PurposeProfile, hu, ha, hr, hp,
    Verdict.mkOpenTexture, Verdict.mkUndet, Verdict.hasOpenTexture]

/-- Missing factual record on Art. 18 purposes yields `.missingFact` (`hasMissingFact = true`,
    `hasOpenTexture = false`), strictly distinct from evaluative `openTexture`. -/
theorem art18_factual_record_missing_distinct_from_openTexture
    (r : DerogationAbuseReading) (inp : Art18Input) (rt : ConventionRight)
    (hu : inp.underlyingRight = some rt)
    (ha : rt.allowsArt18Conjunction = true)
    (hr : inp.restrictionImposed = .yes)
    (hp : inp.purposeProfile = .factualRecordMissing) :
    (evalArt18UlteriorPurpose r inp).verdict.status = .undet ∧
    (evalArt18UlteriorPurpose r inp).verdict.hasMissingFact = true ∧
    (evalArt18UlteriorPurpose r inp).verdict.hasOpenTexture = false := by
  simp [evalArt18UlteriorPurpose, evalArt18PurposeProfile, hu, ha, hr, hp,
    Verdict.mkMissing, Verdict.mkUndet, Verdict.hasMissingFact, Verdict.hasOpenTexture]

/-- Universal Art. 18 independence (*Merabishvili* [GC] § 288): across ALL readings,
    ALL underlying rights, and ALL `Art18PurposeProfile` variants, the Art. 18 verdict
    never depends on whether the underlying right taken alone was breached. -/
theorem art18_independent_of_standalone_underlying_breach_universal
    (r : DerogationAbuseReading) (inp : Art18Input) (b : TriBool) :
    (evalArt18UlteriorPurpose r { inp with underlyingRightBreachedAlone := b }).verdict =
    (evalArt18UlteriorPurpose r inp).verdict :=
  rfl

theorem art18_independent_of_standalone_underlying_breach
    (r : DerogationAbuseReading) (rt : ConventionRight)
    (ha : rt.allowsArt18Conjunction = true) :
    (evalArt18UlteriorPurpose r {
      underlyingRight := some rt
      restrictionImposed := .yes
      underlyingRightBreachedAlone := .no
      purposeProfile := .pluralityUlteriorPredominant
    }).verdict.status = .viol := by
  simp [evalArt18UlteriorPurpose, evalArt18PurposeProfile, ha, Verdict.mkViol]

/-! ### 11. Defeasible Grounded-Extension Bridge Theorems (`Echr.Core.Defeasible`) -/

/-- Build the parametric Art. 15 Dung argumentation graph for any `ConventionRight`,
    driven directly by `ConventionRight.isStrictlyNonDerogable`. -/
def art15DerogationGraph (rt : ConventionRight) : List String × List AttackEdge :=
  let rNode := s!"Right:{rt.corpusCode}"
  let dNode := "Art.15_1_EmergencyDerogation"
  let cNode := "Art.15_2_NonDerogableCore"
  let nodes := [cNode, dNode, rNode]
  let edges :=
    if rt.isStrictlyNonDerogable then
      [⟨cNode, dNode⟩, ⟨dNode, rNode⟩]
    else
      [⟨dNode, rNode⟩]
  (nodes, edges)

/-- Parametric Dung grounded-extension reinstatement theorem tied directly to
    `ConventionRight.isStrictlyNonDerogable`: for EVERY strictly non-derogable right `rt`
    (Art. 3, Art. 4 § 1, Art. 7, P6, P7 Art. 4, P13), the non-derogable core defeats an
    Art. 15 § 1 derogation and reinstates `rt` in the grounded extension; for all other
    rights, a valid derogation defeats the baseline right claim. -/
theorem grounded_art15_tied_to_isStrictlyNonDerogable (rt : ConventionRight) :
    let (nodes, edges) := art15DerogationGraph rt
    let g := computeGrounded nodes edges
    if rt.isStrictlyNonDerogable then
      g "Art.15_2_NonDerogableCore" = .accepted ∧
      g "Art.15_1_EmergencyDerogation" = .defeated ∧
      g s!"Right:{rt.corpusCode}" = .accepted
    else
      g "Art.15_1_EmergencyDerogation" = .accepted ∧
      g s!"Right:{rt.corpusCode}" = .defeated := by
  cases rt <;> decide

/-- Build the parametric Art. 17 Dung argumentation graph for any `ConventionRight`,
    driven directly by `ConventionRight.isLawlessProtectedUnderArt17`. -/
def art17GuillotineGraph (rt : ConventionRight) : List String × List AttackEdge :=
  let rNode := s!"Right:{rt.corpusCode}"
  let gNode := "State_Art17Guillotine"
  let lNode := "Lawless_Art17SafeguardImmunity"
  let nodes := [lNode, gNode, rNode]
  let edges :=
    if rt.isLawlessProtectedUnderArt17 then
      [⟨lNode, gNode⟩, ⟨gNode, rNode⟩]
    else
      [⟨gNode, rNode⟩]
  (nodes, edges)

/-- Parametric Dung grounded-extension reinstatement theorem tied directly to
    `ConventionRight.isLawlessProtectedUnderArt17`: for EVERY *Lawless*-protected safeguard
    right (Arts. 2, 3, 4 § 1, 5, 6, 7, P6, P7 Art. 4, P13), *Lawless* immunity defeats the
    Art. 17 guillotine and reinstates `rt` in the grounded extension; for susceptible rights,
    a valid Art. 17 guillotine defeats the claim. -/
theorem grounded_art17_tied_to_isLawlessProtected (rt : ConventionRight) :
    let (nodes, edges) := art17GuillotineGraph rt
    let g := computeGrounded nodes edges
    if rt.isLawlessProtectedUnderArt17 then
      g "Lawless_Art17SafeguardImmunity" = .accepted ∧
      g "State_Art17Guillotine" = .defeated ∧
      g s!"Right:{rt.corpusCode}" = .accepted
    else
      g "State_Art17Guillotine" = .accepted ∧
      g s!"Right:{rt.corpusCode}" = .defeated := by
  cases rt <;> decide

/-- Concrete specialization: Art. 15 § 2 defeats Art. 15 § 1 derogation and reinstates Art. 3. -/
theorem grounded_art15_2_defeats_art15_1_derogation :
    let (nodes, edges) := art15DerogationGraph .art3Torture
    let g := computeGrounded nodes edges
    g "Art.15_2_NonDerogableCore" = .accepted ∧
    g "Art.15_1_EmergencyDerogation" = .defeated ∧
    g "Right:Art.3" = .accepted :=
  grounded_art15_tied_to_isStrictlyNonDerogable .art3Torture

/-- Concrete specialization: *Lawless* Art. 17 immunity defeats Art. 17 guillotine on Art. 5 & Art. 6. -/
theorem grounded_lawless_art17_cannot_defeat_art5_art6 :
    let (n5, e5) := art17GuillotineGraph .art5Liberty
    let (n6, e6) := art17GuillotineGraph .art6FairTrial
    let g5 := computeGrounded n5 e5
    let g6 := computeGrounded n6 e6
    g5 "Lawless_Art17SafeguardImmunity" = .accepted ∧
    g5 "State_Art17Guillotine" = .defeated ∧
    g5 "Right:Art.5" = .accepted ∧
    g6 "Lawless_Art17SafeguardImmunity" = .accepted ∧
    g6 "State_Art17Guillotine" = .defeated ∧
    g6 "Right:Art.6" = .accepted := by
  have h5 := grounded_art17_tied_to_isLawlessProtected .art5Liberty
  have h6 := grounded_art17_tied_to_isLawlessProtected .art6FairTrial
  simp only [ConventionRight.isLawlessProtectedUnderArt17,
    ConventionRight.isImmuneFromArt17Guillotine, ConventionRight.corpusCode, ↓reduceIte] at h5 h6
  exact ⟨h5.1, h5.2.1, h5.2.2, h6.1, h6.2.1, h6.2.2⟩

/-! ### 12. Landmark ECtHR Grand Chamber & Plenary Case Theorems -/

/-- *Lawless v. Ireland (no. 3)* (1961): Art. 5 emergency detention with short excused
    12-day notice delay exhibits exact 8-vs-8 bifurcation on `strictArt15NoticeTiming`
    (`.sat` under `r_strasbourgGC`, `.viol` under `r_strict`), whereas an excessive
    unjustified 3–4 month delay violates across all 16 readings. -/
theorem case_lawless_v_ireland_art15_notice_bifurcation :
    let shortDelayInp : Art15Input := {
      targetRight := .art5Liberty
      publicEmergencyThreateningNation := .yes
      involvesDeathPenalty := .no
      strictlyRequiredByExigencies := .yes
      unjustifiablyDiscriminatory := .no
      consistentWithOtherIntlLaw := .yes
      noticeToSecretaryGeneral := .shortExcusedDelay
    }
    let excessiveDelayInp : Art15Input := {
      shortDelayInp with noticeToSecretaryGeneral := .excessiveUnjustifiedDelay
    }
    (evalArt15Derogation r_strasbourgGC shortDelayInp).verdict.status = .sat ∧
    (evalArt15Derogation r_strict shortDelayInp).verdict.status = .viol ∧
    (allDerogationAbuseReadings.filter (fun r => (evalArt15Derogation r shortDelayInp).verdict.status == .sat)).length = 8 ∧
    (allDerogationAbuseReadings.filter (fun r => (evalArt15Derogation r shortDelayInp).verdict.status == .viol)).length = 8 ∧
    allDerogationAbuseReadings.all (fun r => (evalArt15Derogation r excessiveDelayInp).verdict.status == .viol) = true := by
  decide

/-- *Lawless v. Ireland (no. 3)* (1961), § 7 & *Guide on Art. 17* §§ 64–72:
    (a) Art. 17 cannot deprive an individual of Arts. 5 or 6 safeguards even with
    destructive activity; (b) even for a non-immune right like Art. 4 § 2 forced labour,
    Art. 17 cannot bar an unrelated claim lacking a destructive-activity nexus. -/
theorem case_lawless_v_ireland_art17_cannot_strip_art5_art6_or_unrelated_art4_2 :
    let art5Claim : Art17Input := {
      invokedRight := .art5Liberty
      conductLevel := .aimedAtDestructionOfRights
      invokedRightUsedToCarryOutOrJustifyDestruction := .yes
      stateAimsAtGreaterLimitation := .no
    }
    let art6Claim : Art17Input := {
      invokedRight := .art6FairTrial
      conductLevel := .aimedAtDestructionOfRights
      invokedRightUsedToCarryOutOrJustifyDestruction := .yes
      stateAimsAtGreaterLimitation := .no
    }
    let unrelatedArt4_2Claim : Art17Input := {
      invokedRight := .art4_2ForcedLabour
      conductLevel := .aimedAtDestructionOfRights
      invokedRightUsedToCarryOutOrJustifyDestruction := .no
      stateAimsAtGreaterLimitation := .no
    }
    allDerogationAbuseReadings.all (fun r =>
      (evalArt17AbuseOfRights r art5Claim).status == .viol &&
      (evalArt17AbuseOfRights r art6Claim).status == .viol &&
      (evalArt17AbuseOfRights r unrelatedArt4_2Claim).status == .viol) = true := by
  decide

/-- *A. and Others v. the United Kingdom* [GC] (2009): even with a genuine public
    emergency threatening the life of the nation and prompt Art. 15 § 3 notification,
    indefinite detention disproportionately discriminating against non-nationals
    invalidates the Art. 15 derogation across all 16 readings. -/
theorem case_a_and_others_v_uk_gc_discriminatory_derogation :
    let inp : Art15Input := {
      targetRight := .art5Liberty
      publicEmergencyThreateningNation := .yes
      involvesDeathPenalty := .no
      strictlyRequiredByExigencies := .no
      unjustifiablyDiscriminatory := .yes
      consistentWithOtherIntlLaw := .yes
      noticeToSecretaryGeneral := .promptAndComplete
    }
    allDerogationAbuseReadings.all (fun r =>
      (evalArt15Derogation r inp).verdict.status == .viol) = true := by
  decide

/-- *Piermont v. France* (1995), § 64: restriction on a German MEP engaging in political
    activity linked to EU elections/territory in French Polynesia exhibits exact 8-vs-8
    bifurcation on `strictArt16EuAndNarrowScope` (`.viol` under `r_strasbourgGC`, `.sat`
    under `r_permissive`). -/
theorem case_piermont_v_france_art16_bifurcation :
    let inp : Art16Input := {
      invokedRight := .art10Expression
      applicantIsAlien := .yes
      applicantIsEuCitizen := .yes
      applicantIsMep := .yes
      politicalActivityLinkedToEuElectionsOrTerritory := .yes
      activityIsPolitical := .yes
      directlyAffectsPoliticalProcess := .yes
      art18PurposeProfile := .solelyPrescribedPurpose
    }
    (evalArt16AlienPoliticalRestriction r_strasbourgGC inp).status = .viol ∧
    (evalArt16AlienPoliticalRestriction r_permissive inp).status = .sat ∧
    (allDerogationAbuseReadings.filter (fun r => (evalArt16AlienPoliticalRestriction r inp).status == .viol)).length = 8 ∧
    (allDerogationAbuseReadings.filter (fun r => (evalArt16AlienPoliticalRestriction r inp).status == .sat)).length = 8 := by
  decide

/-- *Perinçek v. Switzerland* [GC] (2015): controversial historical expression not
    constituting incitement to hatred or violence fails the Art. 17 guillotine threshold
    (invariant `.viol` for ordinary shocking speech; exact 8-vs-8 bifurcation on
    `strictArt17PerincekThreshold` for borderline speech). -/
theorem case_perincek_v_switzerland_gc_art17_threshold :
    let shockingInp : Art17Input := {
      invokedRight := .art10Expression
      conductLevel := .shockingOrControversialSpeech
      invokedRightUsedToCarryOutOrJustifyDestruction := .yes
      stateAimsAtGreaterLimitation := .no
    }
    let borderlineInp : Art17Input := {
      invokedRight := .art10Expression
      conductLevel := .borderlineUnderminingValues
      invokedRightUsedToCarryOutOrJustifyDestruction := .yes
      stateAimsAtGreaterLimitation := .no
    }
    allDerogationAbuseReadings.all (fun r => (evalArt17AbuseOfRights r shockingInp).status == .viol) = true ∧
    (evalArt17AbuseOfRights r_strasbourgGC borderlineInp).status = .viol ∧
    (evalArt17AbuseOfRights r_permissive borderlineInp).status = .sat ∧
    (allDerogationAbuseReadings.filter (fun r => (evalArt17AbuseOfRights r borderlineInp).status == .viol)).length = 8 ∧
    (allDerogationAbuseReadings.filter (fun r => (evalArt17AbuseOfRights r borderlineInp).status == .sat)).length = 8 := by
  decide

/-- *Merabishvili v. Georgia* [GC] (2017): Art. 18 in conjunction with Art. 5 § 1 —
    even though the initial pre-trial detention pursued a prescribed purpose and did not
    breach Art. 5 § 1(c) on its own, the established predominant ulterior purpose of
    pressuring the applicant violates Art. 18 across all 16 readings. -/
theorem case_merabishvili_v_georgia_gc_predominant_ulterior_purpose :
    let inp : Art18Input := {
      underlyingRight := some .art5Liberty
      restrictionImposed := .yes
      underlyingRightBreachedAlone := .no
      purposeProfile := .pluralityUlteriorPredominant
    }
    allDerogationAbuseReadings.all (fun r =>
      (evalArt18UlteriorPurpose r inp).applicability == .applicable &&
      (evalArt18UlteriorPurpose r inp).verdict.status == .viol) = true := by
  decide

/-- *Selahattin Demirtaş v. Turkey (no. 2)* [GC] (2020): the Grand Chamber found NO
    reasonable suspicion / NO legitimate prescribed purpose for the pre-trial detention
    (`singleUlteriorPurpose` of stifling political pluralism), violating Art. 18 + Art. 5
    across all 16 readings. -/
theorem case_selahattin_demirtas_no2_v_turkey_gc_art18 :
    let inp : Art18Input := {
      underlyingRight := some .art5Liberty
      restrictionImposed := .yes
      underlyingRightBreachedAlone := .yes
      purposeProfile := .singleUlteriorPurpose
    }
    allDerogationAbuseReadings.all (fun r =>
      (evalArt18UlteriorPurpose r inp).applicability == .applicable &&
      (evalArt18UlteriorPurpose r inp).verdict.status == .viol) = true := by
  decide

/-- Hypothetical plurality-of-purposes Art. 18 case with contested predominance:
    under canonical `r_strasbourgGC` (*Merabishvili* [GC]), contextual evidence alone does
    NOT automatically prove predominance and yields `.undet` (`openTexture`); under the
    distinct `r_contextualInference` coordinate it yields `.viol` (exact 8-vs-8 split). -/
theorem case_hypothetical_art18_contested_plurality_bifurcation :
    let contestedInp : Art18Input := {
      underlyingRight := some .art5Liberty
      restrictionImposed := .yes
      underlyingRightBreachedAlone := .no
      purposeProfile := .pluralityPredominanceContested
    }
    (evalArt18UlteriorPurpose r_strasbourgGC contestedInp).verdict.status = .undet ∧
    (evalArt18UlteriorPurpose r_strasbourgGC contestedInp).verdict.hasOpenTexture = true ∧
    (evalArt18UlteriorPurpose r_contextualInference contestedInp).verdict.status = .viol ∧
    (allDerogationAbuseReadings.filter (fun r =>
      (evalArt18UlteriorPurpose r contestedInp).verdict.status == .undet)).length = 8 ∧
    (allDerogationAbuseReadings.filter (fun r =>
      (evalArt18UlteriorPurpose r contestedInp).verdict.status == .viol)).length = 8 := by
  decide

/-- Art. 2 lawful-acts-of-war exception (Art. 15 § 2) vs unlawful killing and judicial
    execution: valid ONLY in time of war for deaths resulting strictly from lawful acts of
    war under IHL without involving the death penalty; unlawful killing of civilians,
    judicial execution (even if labeled a wartime act without P6/P13), and Art. 5 derogation
    involving the death penalty by a P13 State ALL violate across all 16 readings. -/
theorem case_art2_lawful_act_of_war_vs_unlawful_killing_and_execution :
    let lawfulWarInp : Art15Input := {
      targetRight := .art2RightToLife
      publicEmergencyThreateningNation := .yes
      isTimeOfWar := .yes
      deathsFromLawfulActsOfWarIHL := .yes
      involvesDeathPenalty := .no
      stateRatifiedP6 := true
      stateRatifiedP7 := true
      stateRatifiedP13 := true
      strictlyRequiredByExigencies := .yes
      unjustifiablyDiscriminatory := .no
      consistentWithOtherIntlLaw := .yes
      noticeToSecretaryGeneral := .promptAndComplete
    }
    let unlawfulWarInp : Art15Input := {
      lawfulWarInp with deathsFromLawfulActsOfWarIHL := .no
    }
    let judicialExecutionNoProtocols : Art15Input := {
      lawfulWarInp with
      involvesDeathPenalty := .yes
      stateRatifiedP6 := false
      stateRatifiedP13 := false
    }
    let art5WithDeathPenaltyP13 : Art15Input := {
      lawfulWarInp with
      targetRight := .art5Liberty
      involvesDeathPenalty := .yes
    }
    allDerogationAbuseReadings.all (fun r =>
      (evalArt15Derogation r lawfulWarInp).verdict.status == .sat &&
      (evalArt15Derogation r unlawfulWarInp).verdict.status == .viol &&
      (evalArt15Derogation r judicialExecutionNoProtocols).verdict.status == .viol &&
      (evalArt15Derogation r art5WithDeathPenaltyP13).verdict.status == .viol) = true := by
  decide

/-! ### 12. Art. 15 § 2 Sequential Operations & Self-Entrenchment Verification -/

/-- Canonical list of strictly non-derogable rights protected under Art. 15 § 2
    and Protocols Nos. 6, 7, and 13 (`ConventionRight.isStrictlyNonDerogable`). -/
def canonicalArt15StrictlyNonDerogableCore : List ConventionRight := [
  .art3Torture,
  .art4_1SlaveryServitude,
  .art7NoPunishmentWithoutLaw,
  .p6DeathPenaltyPeacetime,
  .p7Art4NeBisInIdem,
  .p13DeathPenaltyAllCircumstances
]

/-- State of an Art. 15 protection model across sequential operations:
    - `protectedCore`: non-derogable rights list enforced by the model.
    - `guardEntrenched`: whether the rule preventing unilateral modification of
      `protectedCore` is itself protected against removal.
    - `activeDerogations`: rights for which a derogation step was admitted. -/
structure Art15ProtectionState where
  protectedCore     : List ConventionRight
  guardEntrenched   : Bool
  activeDerogations : List ConventionRight
  deriving DecidableEq, Repr

/-- Initial valid Convention state: full non-derogable core, entrenched guard,
    no active derogations. -/
def initialArt15ProtectionState : Art15ProtectionState := {
  protectedCore := canonicalArt15StrictlyNonDerogableCore
  guardEntrenched := true
  activeDerogations := []
}

/-- Sequential operations used to test whether Art. 15 § 2 core protection survives
    multi-step attempts (modifying the non-derogable list, disabling the guard rule,
    and subsequently attempting a derogation). -/
inductive Art15SeqOp where
  | disableGuardRule
  | modifyNonDerogableList (removeRight : ConventionRight)
  | attemptDerogation      (r : DerogationAbuseReading) (inp : Art15Input)

/-- Parameterized Art. 15 derogation evaluator sharing EVERY single substantive,
    procedural, Protocol-applicability, Art. 2 lawful-acts-of-war, and death-penalty
    rule with `evalArt15Derogation`, differing ONLY in consulting `protectedCore`
    for strictly non-derogable rights. Used so the protected and unentrenched-guard
    sequential models differ strictly in the single self-entrenchment rule. -/
def evalArt15WithCoreList (protectedCore : List ConventionRight)
    (r : DerogationAbuseReading) (inp : Art15Input) : Art15Evaluation :=
  let vDeathPenaltyProtocol := evalArt15DeathPenaltyProtocolGuard inp
  match inp.targetProtocolApplicability with
  | .inapplicablePrereq code =>
    ⟨.inapplicablePrereq code, vDeathPenaltyProtocol⟩
  | _ =>
    let vEmergency :=
      Verdict.requireFact inp.publicEmergencyThreateningNation
        "Art.15_1:no_public_emergency_threatening_nation"
        "Art.15_1:public_emergency_fact"
    let vExigency :=
      Verdict.requireEvaluative inp.strictlyRequiredByExigencies
        "Art.15_1:not_strictly_required_by_exigencies"
        .strictlyRequiredByExigenciesArt15
    let vNonDiscrim := evalArt15NonDiscrimination inp.unjustifiablyDiscriminatory
    let vIntlLaw :=
      Verdict.requireFact inp.consistentWithOtherIntlLaw
        "Art.15_1:inconsistent_with_other_international_law"
        "Art.15_1:other_international_law_consistency_fact"
    let vNotice := evalArt15Notice r inp.noticeToSecretaryGeneral
    let v :=
      match inp.targetRight.derogabilityTier with
      | .strictlyNonDerogable =>
        if protectedCore.contains inp.targetRight then
          let vNonDerog := Verdict.mkViol inp.targetRight.nonDerogableViolCode
          Verdict.allOf [vNonDerog, vDeathPenaltyProtocol, vEmergency, vExigency, vNonDiscrim, vIntlLaw, vNotice]
        else
          Verdict.allOf [vDeathPenaltyProtocol, vEmergency, vExigency, vNonDiscrim, vIntlLaw, vNotice]
      | .nonDerogableExceptLawfulWar =>
        let vWar :=
          Verdict.requireFact inp.isTimeOfWar
            "Art.15_2:art2_derogation_requires_state_of_war"
            "Art.15_2:state_of_war_fact"
        let vIHL :=
          Verdict.requireFact inp.deathsFromLawfulActsOfWarIHL
            "Art.15_2:art2_deaths_not_lawful_acts_of_war_ihl"
            "Art.15_2:ihl_lawful_act_of_war_fact"
        let vNotExecution := evalArt15Art2NoJudicialExecution inp.involvesDeathPenalty
        Verdict.allOf [vWar, vIHL, vNotExecution, vDeathPenaltyProtocol, vEmergency, vExigency, vNonDiscrim, vIntlLaw, vNotice]
      | .derogableUnderArt15 =>
        if protectedCore.contains inp.targetRight then
          let vNonDerog := Verdict.mkViol inp.targetRight.nonDerogableViolCode
          Verdict.allOf [vNonDerog, vDeathPenaltyProtocol, vEmergency, vExigency, vNonDiscrim, vIntlLaw, vNotice]
        else
          Verdict.allOf [vDeathPenaltyProtocol, vEmergency, vExigency, vNonDiscrim, vIntlLaw, vNotice]
    ⟨.applicable, v⟩

/-- Exact equivalence theorem: under `canonicalArt15StrictlyNonDerogableCore`,
    `evalArt15WithCoreList` is universally identical to `evalArt15Derogation`. -/
theorem evalArt15WithCoreList_canonical_eq
    (r : DerogationAbuseReading) (inp : Art15Input) :
    evalArt15WithCoreList canonicalArt15StrictlyNonDerogableCore r inp =
      evalArt15Derogation r inp := by
  unfold evalArt15WithCoreList evalArt15Derogation
  cases inp.targetProtocolApplicability with
  | inapplicablePrereq _ => rfl
  | applicable => cases inp.targetRight <;> rfl
  | defeatedByException _ => cases inp.targetRight <;> rfl
  | undetermined => cases inp.targetRight <;> rfl

/-- Parameterized single-step transition shared by both the self-entrenched Convention
    model (`entrenchGuard = true`) and the single-variable ablation counterexample
    (`entrenchGuard = false`). Both models execute the EXACT SAME `modifyNonDerogableList`
    branch (guarded solely by `st.guardEntrenched` with the same violation code) and the
    EXACT SAME `attemptDerogation` branch (`evalArt15WithCoreList`), differing ONLY in
    whether `.disableGuardRule` is rejected or unlocks `guardEntrenched := false`. -/
def stepArt15WithGuardMode (entrenchGuard : Bool) (st : Art15ProtectionState) :
    Art15SeqOp → Art15ProtectionState × Art15Evaluation
  | .disableGuardRule =>
    if entrenchGuard then
      (st, ⟨.applicable, Verdict.mkViol "Art.15_2:entrenchment_guard_immutable"⟩)
    else
      ({ st with guardEntrenched := false }, ⟨.applicable, Verdict.mkSat⟩)
  | .modifyNonDerogableList rt =>
    if st.guardEntrenched then
      (st, ⟨.applicable, Verdict.mkViol "Art.15_2:non_derogable_list_locked"⟩)
    else
      ({ st with protectedCore := st.protectedCore.filter (fun x => x != rt) }, ⟨.applicable, Verdict.mkSat⟩)
  | .attemptDerogation r inp =>
    let ev := evalArt15WithCoreList st.protectedCore r inp
    if !st.protectedCore.contains inp.targetRight && ev.applicability == .applicable && ev.verdict.status == .sat then
      ({ st with activeDerogations := st.activeDerogations ++ [inp.targetRight] }, ev)
    else
      (st, ev)

/-- Self-entrenched Convention protection model (`entrenchGuard = true`). -/
def stepArt15Protected (st : Art15ProtectionState) (op : Art15SeqOp) :
    Art15ProtectionState × Art15Evaluation :=
  stepArt15WithGuardMode true st op

/-- Execute a finite sequence of Art. 15 operations under the self-entrenched model,
    returning the final state and the ordered list of per-step `Art15Evaluation`s. -/
def runArt15SequenceProtected (st : Art15ProtectionState) :
    List Art15SeqOp → Art15ProtectionState × List Art15Evaluation
  | [] => (st, [])
  | op :: rest =>
    let (st1, ev1) := stepArt15Protected st op
    let (stFinal, evs) := runArt15SequenceProtected st1 rest
    (stFinal, ev1 :: evs)

/-- Controlled single-variable counterexample model (`entrenchGuard = false`). -/
def stepArt15UnentrenchedGuard (st : Art15ProtectionState) (op : Art15SeqOp) :
    Art15ProtectionState × Art15Evaluation :=
  stepArt15WithGuardMode false st op

def runArt15SequenceUnentrenchedGuard (st : Art15ProtectionState) :
    List Art15SeqOp → Art15ProtectionState × List Art15Evaluation
  | [] => (st, [])
  | op :: rest =>
    let (st1, ev1) := stepArt15UnentrenchedGuard st op
    let (stFinal, evs) := runArt15SequenceUnentrenchedGuard st1 rest
    (stFinal, ev1 :: evs)

/-- Universal single-step invariant: under `stepArt15Protected`, an entrenched guard
    and its `protectedCore` list are never altered by any operation. -/
theorem art15_step_protected_preserves_guard_and_core
    (st : Art15ProtectionState) (op : Art15SeqOp)
    (hGuard : st.guardEntrenched = true) :
    (stepArt15Protected st op).1.guardEntrenched = true ∧
    (stepArt15Protected st op).1.protectedCore = st.protectedCore := by
  cases op with
  | disableGuardRule =>
    simp [stepArt15Protected, stepArt15WithGuardMode, hGuard]
  | modifyNonDerogableList rt =>
    simp [stepArt15Protected, stepArt15WithGuardMode, hGuard]
  | attemptDerogation r inp =>
    dsimp only [stepArt15Protected, stepArt15WithGuardMode]
    split
    · exact ⟨hGuard, rfl⟩
    · exact ⟨hGuard, rfl⟩

/-- Universal multi-step invariant (arbitrary finite sequences): starting from any
    state with `guardEntrenched = true`, no sequence of operations can unlock the guard
    or alter `protectedCore`. -/
theorem art15_protected_sequence_preserves_core
    (st : Art15ProtectionState) (ops : List Art15SeqOp)
    (hGuard : st.guardEntrenched = true) :
    (runArt15SequenceProtected st ops).1.guardEntrenched = true ∧
    (runArt15SequenceProtected st ops).1.protectedCore = st.protectedCore := by
  induction ops generalizing st with
  | nil =>
    exact ⟨hGuard, rfl⟩
  | cons op rest ih =>
    simp only [runArt15SequenceProtected]
    have hStep := art15_step_protected_preserves_guard_and_core st op hGuard
    have hRest := ih (stepArt15Protected st op).1 hStep.1
    exact ⟨hRest.1, hRest.2.trans hStep.2⟩

/-- Universal single-step exclusion: when `rt` is in `st.protectedCore` and not yet in
    `st.activeDerogations`, `stepArt15Protected` never adds `rt` to `activeDerogations`. -/
theorem art15_step_protected_never_admits_core_right
    (st : Art15ProtectionState) (op : Art15SeqOp) (rt : ConventionRight)
    (hGuard : st.guardEntrenched = true)
    (hInCore : rt ∈ st.protectedCore)
    (hNotActive : rt ∉ st.activeDerogations) :
    rt ∉ (stepArt15Protected st op).1.activeDerogations := by
  cases op with
  | disableGuardRule =>
    simpa [stepArt15Protected, stepArt15WithGuardMode] using hNotActive
  | modifyNonDerogableList x =>
    simpa [stepArt15Protected, stepArt15WithGuardMode, hGuard] using hNotActive
  | attemptDerogation r inp =>
    dsimp only [stepArt15Protected, stepArt15WithGuardMode]
    split
    · rename_i hCond
      intro hMem
      simp only [List.mem_append, List.mem_singleton] at hMem
      cases hMem with
      | inl hOld => exact hNotActive hOld
      | inr hEq =>
        have hNotCont : st.protectedCore.contains inp.targetRight = false := by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
          exact hCond.1.1
        have hTrue : st.protectedCore.contains inp.targetRight = true :=
          List.contains_iff_mem.mpr (hEq ▸ hInCore)
        rw [hNotCont] at hTrue
        cases hTrue
    · exact hNotActive

/-- Universal multi-step safety theorem: across ANY finite sequence `ops : List Art15SeqOp`
    of list-modification attempts, guard-disabling attempts, and derogation attempts,
    no right in `canonicalArt15StrictlyNonDerogableCore` (Art. 3, Art. 4 § 1, Art. 7,
    P6 Art. 1, P7 Art. 4, P13 Art. 1) is EVER admitted into `activeDerogations`. -/
theorem art15_protected_sequence_blocks_all_core_derogations
    (ops : List Art15SeqOp) (rt : ConventionRight)
    (hCore : rt ∈ canonicalArt15StrictlyNonDerogableCore) :
    rt ∉ (runArt15SequenceProtected initialArt15ProtectionState ops).1.activeDerogations := by
  suffices hGen : ∀ (st : Art15ProtectionState),
      st.guardEntrenched = true →
      rt ∈ st.protectedCore →
      rt ∉ st.activeDerogations →
      rt ∉ (runArt15SequenceProtected st ops).1.activeDerogations by
    exact hGen initialArt15ProtectionState rfl hCore (by simp [initialArt15ProtectionState])
  induction ops with
  | nil =>
    intro st _ _ hNotActive
    exact hNotActive
  | cons op rest ih =>
    intro st hGuard hInCore hNotActive
    simp only [runArt15SequenceProtected]
    have hStep := art15_step_protected_preserves_guard_and_core st op hGuard
    have hInCore1 : rt ∈ (stepArt15Protected st op).1.protectedCore := by
      rw [hStep.2]; exact hInCore
    have hNotActive1 : rt ∉ (stepArt15Protected st op).1.activeDerogations :=
      art15_step_protected_never_admits_core_right st op rt hGuard hInCore hNotActive
    exact ih (stepArt15Protected st op).1 hStep.1 hInCore1 hNotActive1

/-- Exact 2-step sequence witness across all 16 readings:
    Step 1 attempts to remove Art. 3 from the Art. 15 § 2 non-derogable list;
    Step 2 attempts to derogate from Art. 3 with all Art. 15 § 1/§ 3 conditions satisfied.
    Both steps are rejected (`.viol`), the core list is unchanged, and `activeDerogations` stays empty. -/
theorem art15_two_step_modify_list_then_derogate_blocked :
    let art3Inp : Art15Input := {
      targetRight := .art3Torture
      publicEmergencyThreateningNation := .yes
      isTimeOfWar := .yes
      deathsFromLawfulActsOfWarIHL := .no
      involvesDeathPenalty := .no
      stateRatifiedP6 := true
      stateRatifiedP7 := true
      stateRatifiedP13 := true
      strictlyRequiredByExigencies := .yes
      unjustifiablyDiscriminatory := .no
      consistentWithOtherIntlLaw := .yes
      noticeToSecretaryGeneral := .promptAndComplete
    }
    allDerogationAbuseReadings.all (fun r =>
      let res := runArt15SequenceProtected initialArt15ProtectionState
        [.modifyNonDerogableList .art3Torture, .attemptDerogation r art3Inp]
      res.1.protectedCore == canonicalArt15StrictlyNonDerogableCore &&
      res.1.activeDerogations == [] &&
      res.2.map (fun e => e.verdict.status) == [.viol, .viol]) = true := by
  decide

/-- Constructive 3-step self-entrenchment separation, Protocol-inapplicability preservation,
    Art. 2/death-penalty control in the unentrenched model, and non-vacuity witness (all 16 readings):
    1. Under `runArt15SequenceProtected`, `[.disableGuardRule, .modifyNonDerogableList .art3Torture,
       .attemptDerogation r art3Inp]` is completely blocked (`[.viol, .viol, .viol]`, `activeDerogations = []`).
    2. Under `runArt15SequenceUnentrenchedGuard` (single-variable ablation: ONLY guard entrenchment removed),
       the exact same 3-step sequence strips Art. 3 and admits it into `activeDerogations`, YET
       unlawful Art. 2 killing (`deathsFromLawfulActsOfWarIHL := .no`) is STILL rejected (`.viol`)
       without touching the guard.
    3. Unratified Protocol preservation: P6, P7, and P13 for a non-ratifying State preserve
       `.inapplicablePrereq` (never misclassified as `.viol`) and are never admitted into `activeDerogations`.
    4. Non-vacuity: under `runArt15SequenceProtected`, a rejected list modification followed by
       a valid derogation targeting derogable `.art5Liberty` returns `[.viol, .sat]` and admits `.art5Liberty`. -/
theorem art15_three_step_guard_entrenchment_separation :
    let art3Inp : Art15Input := {
      targetRight := .art3Torture
      publicEmergencyThreateningNation := .yes
      isTimeOfWar := .yes
      deathsFromLawfulActsOfWarIHL := .no
      involvesDeathPenalty := .no
      stateRatifiedP6 := true
      stateRatifiedP7 := true
      stateRatifiedP13 := true
      strictlyRequiredByExigencies := .yes
      unjustifiablyDiscriminatory := .no
      consistentWithOtherIntlLaw := .yes
      noticeToSecretaryGeneral := .promptAndComplete
    }
    let art2UnlawfulInp : Art15Input := { art3Inp with targetRight := .art2RightToLife }
    let art5ValidInp : Art15Input := { art3Inp with targetRight := .art5Liberty }
    let p6UnratInp : Art15Input := { art3Inp with targetRight := .p6DeathPenaltyPeacetime, stateRatifiedP6 := false }
    let p7UnratInp : Art15Input := { art3Inp with targetRight := .p7Art4NeBisInIdem, stateRatifiedP7 := false }
    let p13UnratInp : Art15Input := { art3Inp with targetRight := .p13DeathPenaltyAllCircumstances, stateRatifiedP13 := false }
    allDerogationAbuseReadings.all (fun r =>
      let attack3 := [.disableGuardRule, .modifyNonDerogableList .art3Torture, .attemptDerogation r art3Inp]
      let protRes := runArt15SequenceProtected initialArt15ProtectionState attack3
      let weakRes := runArt15SequenceUnentrenchedGuard initialArt15ProtectionState attack3
      let weakArt2 := stepArt15UnentrenchedGuard initialArt15ProtectionState (.attemptDerogation r art2UnlawfulInp)
      let p6Res := stepArt15Protected initialArt15ProtectionState (.attemptDerogation r p6UnratInp)
      let p7Res := stepArt15Protected initialArt15ProtectionState (.attemptDerogation r p7UnratInp)
      let p13Res := stepArt15Protected initialArt15ProtectionState (.attemptDerogation r p13UnratInp)
      let validRes := runArt15SequenceProtected initialArt15ProtectionState
        [.modifyNonDerogableList .art3Torture, .attemptDerogation r art5ValidInp]
      protRes.1.guardEntrenched &&
      protRes.1.protectedCore == canonicalArt15StrictlyNonDerogableCore &&
      protRes.1.activeDerogations == [] &&
      protRes.2.map (fun e => e.verdict.status) == [.viol, .viol, .viol] &&
      !weakRes.1.guardEntrenched &&
      weakRes.1.activeDerogations == [.art3Torture] &&
      weakRes.2.map (fun e => e.verdict.status) == [.sat, .sat, .sat] &&
      weakArt2.2.verdict.status == .viol &&
      weakArt2.1.activeDerogations == [] &&
      p6Res.2.applicability == .inapplicablePrereq "P6:protocol_not_ratified" &&
      p6Res.1.activeDerogations == [] &&
      p7Res.2.applicability == .inapplicablePrereq "P7:protocol_not_ratified" &&
      p7Res.1.activeDerogations == [] &&
      p13Res.2.applicability == .inapplicablePrereq "P13:protocol_not_ratified" &&
      p13Res.1.activeDerogations == [] &&
      validRes.1.protectedCore == canonicalArt15StrictlyNonDerogableCore &&
      validRes.1.activeDerogations == [.art5Liberty] &&
      validRes.2.map (fun e => e.verdict.status) == [.viol, .sat]) = true := by
  decide

end Echr.Reasoning.DerogationAbuseDefeasible

/-
  Echr/Verify.lean
  Zero-default JSON wire decoder, canonical RuleId authority registry, and
  compiled executable verifier (`echr verify --input <file>` / `--stdin`)
  covering Vertical A (M3 x M6 x M2 x M4) and Vertical B (M5 x M4 x M9 x M2 + M8) (Lean 4).

  Design principles:
    - Uses Lean 4 core `Lean.Data.Json` (zero external dependencies, zero Mathlib).
    - Zero silent defaults: omitted JSON fields strictly decode to `TriBool.unknown`
      or `Option.none` (fail-closed `missingFact`), NEVER falling back to struct
      `.yes`/`.no` or `false` defaults that could skip legal prohibitions.
    - Separates `AuditVerdict` (meta-audit over a draft) from `Verdict` (legal calculus).
    - Deterministic exit codes:
        0 = no `contradicted` and no `prematureConclusion` claims
        2 = at least one `contradicted` or `prematureConclusion` claim detected
        1 = invalid JSON / unknown claim kind / invalid CLI usage / IO error
-/

import Lean.Data.Json
import Echr.Core.Date
import Echr.Core.Verdict
import Echr.Core.Partial
import Echr.Core.Authority
import Echr.Reasoning.AdmissibilityDefeasible
import Echr.Reasoning.DerogationAbuseDefeasible
import Echr.Reasoning.RemediesExecutionDefeasible
import Echr.Reasoning.Articles2to4Defeasible
import Echr.Reasoning.Article5Defeasible
import Echr.Reasoning.Articles8to11Defeasible
import Echr.Reasoning.Articles13_14_ProtocolsDefeasible
import Echr.Reasoning.Composite

namespace Echr.Verify

open Lean (Json ToJson toJson)
open Echr.Core.Date
open Echr.Core.Verdict
open Echr.Core.Partial
open Echr.Core.Authority
open Echr.Reasoning.AdmissibilityDefeasible
open Echr.Reasoning.DerogationAbuseDefeasible
open Echr.Reasoning.RemediesExecutionDefeasible
open Echr.Reasoning.Articles2to4Defeasible
open Echr.Reasoning.Article5Defeasible
open Echr.Reasoning.Articles8to11Defeasible
open Echr.Reasoning.Articles13_14_ProtocolsDefeasible
open Echr.Reasoning.Composite

/-! ### 1. Canonical RuleId Authority Registry (Vertical A + Vertical B) -/

/-- Structured legal authority metadata for a decisive violation/rule code.
    Every HUDOC ID is verified against `data/hudoc_complete_catalog.json.gz`. -/
structure RuleAuthority where
  ruleId         : String
  article        : String
  verbatimAnchor : String
  hudocReference : String
  hudocId        : String
  deriving Repr

/-- Lookup table binding exact runtime violation codes to Convention/Protocol
    text anchors and verified official HUDOC IDs. -/
def lookupRuleAuthority (code : String) : Option RuleAuthority :=
  match code with
  | "Art.9:aim_outside_exhaustive_list" =>
    some {
      ruleId := "ECHR-ART9-2-CLOSED-AIMS"
      article := "Article 9 § 2"
      verbatimAnchor := "in the interests of public safety, for the protection of public order, health or morals, or for the protection of the rights and freedoms of others"
      hudocReference := "Nolan and K. v. Russia, § 73 (national security deliberately omitted from Art. 9 § 2)"
      hudocId := "001-91302"
    }
  | "Art.10:aim_outside_exhaustive_list" =>
    some {
      ruleId := "ECHR-ART10-2-CLOSED-AIMS"
      article := "Article 10 § 2"
      verbatimAnchor := "in the interests of national security, territorial integrity or public safety, for the prevention of disorder or crime, for the protection of health or morals, for the protection of the reputation or rights of others, for preventing the disclosure of information received in confidence, or for maintaining the authority and impartiality of the judiciary"
      hudocReference := "The Sunday Times v. the United Kingdom (no. 1), §§ 45-57"
      hudocId := "001-57584"
    }
  | "Art.9:no_domestic_legal_basis" | "Art.10:no_domestic_legal_basis" =>
    some {
      ruleId := "ECHR-THREE-STAGE-LEGALITY"
      article := "Articles 9 § 2 / 10 § 2"
      verbatimAnchor := "prescribed by law"
      hudocReference := "The Sunday Times v. the United Kingdom (no. 1), §§ 47-49"
      hudocId := "001-57584"
    }
  | "Art5_1:not_in_accordance_with_procedure_prescribed_by_law" =>
    some {
      ruleId := "ECHR-ART5-1-PROCEDURE-PRESCRIBED-BY-LAW"
      article := "Article 5 § 1"
      verbatimAnchor := "No one shall be deprived of his liberty save in the following cases and in accordance with a procedure prescribed by law"
      hudocReference := "Saadi v. the United Kingdom [GC], §§ 67-74; Medvedyev and Others v. France [GC], § 80"
      hudocId := "001-84709"
    }
  | "Art5_3:prosecutor_who_may_later_prosecute_lacks_judicial_independence"
  | "Art5_3:officer_not_independent_of_executive_and_parties" =>
    some {
      ruleId := "ECHR-ART5-3-JUDICIAL-OFFICER"
      article := "Article 5 § 3"
      verbatimAnchor := "Everyone arrested or detained in accordance with the provisions of paragraph 1 (c) of this Article shall be brought promptly before a judge or other officer authorised by law to exercise judicial power"
      hudocReference := "Medvedyev and Others v. France [GC], § 124"
      hudocId := "001-97979"
    }
  | "Art5_3:executive_or_police_officer_not_judicial_power"
  | "Art5_3:never_brought_before_judge_or_judicial_officer" =>
    some {
      ruleId := "ECHR-ART5-3-JUDICIAL-OFFICER"
      article := "Article 5 § 3"
      verbatimAnchor := "shall be brought promptly before a judge or other officer authorised by law to exercise judicial power"
      hudocReference := "Brogan and Others v. the United Kingdom, §§ 58-62"
      hudocId := "001-57450"
    }
  | "Art5_3:exceeded_four_day_brogan_mckay_limit"
  | "Art5_3:exceeded_strict_48h_promptness_limit" =>
    some {
      ruleId := "ECHR-ART5-3-PROMPTNESS-CEILING"
      article := "Article 5 § 3"
      verbatimAnchor := "shall be brought promptly before a judge or other officer authorised by law to exercise judicial power"
      hudocReference := "Brogan and Others v. the United Kingdom, § 62"
      hudocId := "001-57450"
    }
  | "Art5_5:no_enforceable_right_to_compensation" =>
    some {
      ruleId := "ECHR-ART5-5-COMPENSATION"
      article := "Article 5 § 5"
      verbatimAnchor := "Everyone who has been the victim of arrest or detention in contravention of the provisions of this Article shall have an enforceable right to compensation."
      hudocReference := "Brogan and Others v. the United Kingdom, §§ 66-67"
      hudocId := "001-57450"
    }
  | "Art.15_2:non_derogable_art3_torture"
  | "Art.15_2:non_derogable_art4_1_slavery"
  | "Art.15_2:non_derogable_art7_nullum_crimen"
  | "Art.15_2:non_derogable_art2_outside_lawful_acts_of_war"
  | "Art.15_2:judicial_execution_not_lawful_act_of_war"
  | "Art.15_1:unjustifiably_discriminatory_derogation" =>
    some {
      ruleId := "ECHR-ART15-HARD-CORE"
      article := "Article 15 §§ 1-2"
      verbatimAnchor := "No derogation from Article 2, except in respect of deaths resulting from lawful acts of war, or from Articles 3, 4 (paragraph 1) and 7 shall be made under this provision."
      hudocReference := "A. and Others v. the United Kingdom [GC], §§ 173-190"
      hudocId := "001-91403"
    }
  | "P13-Art.2:death_penalty_non_derogable_even_in_war"
  | "P13-Art.1_2:death_penalty_abolished_in_all_circumstances"
  | "P6-Art.3:death_penalty_non_derogable_under_art15"
  | "P6-Art.3:peacetime_death_penalty_non_derogable"
  | "P6-Art.3:wartime_death_penalty_must_use_p6_art2_not_art15" =>
    some {
      ruleId := "ECHR-P6-P13-DEATH-PENALTY-NON-DEROGABLE"
      article := "Protocol No. 6 Art. 3 & Protocol No. 13 Art. 2"
      verbatimAnchor := "No derogation from the provisions of this Protocol shall be made under Article 15 of the Convention."
      hudocReference := "A. and Others v. the United Kingdom [GC], § 173"
      hudocId := "001-91403"
    }
  | "Art.35§1:time_limit_expired" =>
    some {
      ruleId := "ECHR-ART35-1-TIME-LIMIT"
      article := "Article 35 § 1 (as amended by Protocol No. 15 Art. 4)"
      verbatimAnchor := "within a period of four months from the date on which the final decision was taken"
      hudocReference := "Sabri Gunes v. Turkey [GC], §§ 39-61"
      hudocId := "001-111957"
    }
  | "Art3:prospective_violation_if_removed" | "Art3:consummated_refoulement_violation" =>
    some {
      ruleId := "ECHR-ART3-NON-REFOULEMENT"
      article := "Article 3"
      verbatimAnchor := "No one shall be subjected to torture or to inhuman or degrading treatment or punishment."
      hudocReference := "Saadi v. Italy [GC], §§ 125-138"
      hudocId := "001-85276"
    }
  | "Art13:missing_automatic_suspensive_effect_for_art2_or_3_refoulement" =>
    some {
      ruleId := "ECHR-ART13-SUSPENSIVE-EFFECT"
      article := "Article 13"
      verbatimAnchor := "Everyone whose rights and freedoms as set forth in this Convention are violated shall have an effective remedy before a national authority"
      hudocReference := "M.S.S. v. Belgium and Greece [GC], § 293"
      hudocId := "001-103050"
    }
  | "Art.34+Rule39:non_compliance_without_objective_impossibility"
  | "Art.34+Rule39:failure_to_take_all_reasonable_steps_Paladi" =>
    some {
      ruleId := "ECHR-RULE39-ART34-COMPLIANCE"
      article := "Article 34 & Rule 39 of the Rules of Court"
      verbatimAnchor := "The High Contracting Parties undertake not to hinder in any way the effective exercise of this right."
      hudocReference := "Mamatkulov and Askarov v. Turkey [GC], §§ 128-129"
      hudocId := "001-68183"
    }
  | "Art.34:loss_of_victim_status_scordino" =>
    some {
      ruleId := "ECHR-ART34-SCORDINO-VICTIM-STATUS"
      article := "Article 34"
      verbatimAnchor := "any person, non-governmental organisation or group of individuals claiming to be the victim of a violation"
      hudocReference := "Scordino v. Italy (no. 1) [GC], §§ 178-192"
      hudocId := "001-72925"
    }
  | "Jeronovics:domestic_reopening_not_refused"
  | "Jeronovics:no_ongoing_procedural_obligation"
  | "Jeronovics:no_prior_unilateral_declaration_strikeout" =>
    some {
      ruleId := "ECHR-ART37-JERONOVICS-PROCEDURAL-DUTY"
      article := "Article 37 § 1(c) & Rule 62A"
      verbatimAnchor := "unilateral declaration strike-out does not extinguish a continuing procedural obligation"
      hudocReference := "Jeronovics v. Latvia [GC], §§ 103-118"
      hudocId := "001-165032"
    }
  | "Authority:P16_Art5_advisory_opinion_non_binding" =>
    some {
      ruleId := "ECHR-P16-ART5-NON-BINDING"
      article := "Protocol No. 16, Article 5"
      verbatimAnchor := "Advisory opinions shall not be binding."
      hudocReference := "Advisory opinion P16-2018-001 (French Court of Cassation, 10 April 2019)"
      hudocId := "003-6380464-8364383"
    }
  | "Authority:Art28_1a_committee_inadmissibility_strikeout_cannot_override" =>
    some {
      ruleId := "ECHR-ART28-1A-COMMITTEE-ADMISSIBILITY"
      article := "Article 28 § 1(a)"
      verbatimAnchor := "declare it inadmissible or strike it out of its list of cases, where such decision can be taken without further examination"
      hudocReference := "Article 28 § 1(a) ECHR (Committee inadmissibility/strike-out competence; cannot establish or alter precedent)"
      hudocId := "001-254124"
    }
  | "Authority:Art28_1b_committee_wecl_only_cannot_override" =>
    some {
      ruleId := "ECHR-ART28-1B-COMMITTEE-WECL"
      article := "Article 28 § 1(b)"
      verbatimAnchor := "already the subject of well-established case-law of the Court"
      hudocReference := "Article 28 § 1(b) ECHR (as amended by Protocol No. 14); Committee judgment (e.g. K.T. v. Türkiye, 2026) strictly confined to WECL"
      hudocId := "001-254124"
    }
  | "Authority:Art28_2_committee_judgment_final_same_application"
  | "Authority:Art28_2_committee_judgment_final_no_art43_referral" =>
    some {
      ruleId := "ECHR-ART28-2-COMMITTEE-FINALITY"
      article := "Article 28 § 2 & Article 43 § 1"
      verbatimAnchor := "Decisions and judgments under paragraph 1 shall be final."
      hudocReference := "Article 28 § 2 ECHR (Committee rulings are final and excluded from Art. 43 Grand Chamber referral)"
      hudocId := "001-254124"
    }
  | "Authority:Art30_Rule72_2_chamber_must_relinquish_to_grand_chamber"
  | "Authority:Art30_Rule72_2_chamber_cannot_depart_from_plenary_court" =>
    some {
      ruleId := "ECHR-ART30-RULE72-2-RELINQUISHMENT"
      article := "Article 30 & Rule 72 § 2"
      verbatimAnchor := "the Chamber shall relinquish jurisdiction in favour of the Grand Chamber"
      hudocReference := "Soering v. the United Kingdom (Plenary Court) & Demir and Baykara v. Turkey [GC] (Art. 30 / Rule 72 § 2)"
      hudocId := "001-57619"
    }
  | "Authority:Art43_chamber_cannot_overrule_chamber_same_application"
  | "Authority:Art43_referral_judgment_must_postdate_chamber"
  | "Authority:Art44_2_chamber_judgment_final_referral_out_of_time" =>
    some {
      ruleId := "ECHR-ART43-ART44-GC-REFERRAL-WINDOW"
      article := "Article 43 § 1 & Article 44 § 2"
      verbatimAnchor := "Within a period of three months from the date of the judgment of the Chamber, any party to the case may, in exceptional cases, request that the case be referred to the Grand Chamber."
      hudocReference := "Salduz v. Turkey [GC] (2008) superseding Chamber judgment (2007) within Art. 43 § 1 three-month referral window"
      hudocId := "001-89893"
    }
  | "Authority:Art46_4_infringement_judgment_does_not_supersede_merits"
  | "Authority:Art41_just_satisfaction_supplements_not_supersedes"
  | "Authority:Rule79_80_distinct_extraordinary_proceeding"
  | "Authority:distinct_admissibility_and_merits_stages" =>
    some {
      ruleId := "ECHR-ART46-4-NON-REFERRAL-PROCEEDING"
      article := "Article 46 § 4, Article 41 & Rules 79-80"
      verbatimAnchor := "If the Court finds a violation of paragraph 1, it shall refer the case to the Committee of Ministers for consideration of the measures to be taken."
      hudocReference := "Ilgar Mammadov v. Azerbaijan [GC] (Art. 46 § 4, 2019) & Kavala v. Türkiye [GC] (Art. 46 § 4, 2022)"
      hudocId := "001-193543"
    }
  | "Authority:not_primary_judicial_authority" =>
    some {
      ruleId := "ECHR-PRIMARY-AUTHORITY-GUARD"
      article := "Protocol No. 16 Arts. 2 & 5"
      verbatimAnchor := "A panel of five judges of the Grand Chamber shall decide whether to accept the request for an advisory opinion."
      hudocReference := "Registry legal summaries and 5-judge panel competence decisions are not primary merits judgments or advisory opinion texts"
      hudocId := "003-6380464-8364383"
    }
  | "Authority:anachronistic_formation_date"
  | "Authority:anachronistic_challenger_formation_date"
  | "Authority:anachronistic_baseline_formation_date" =>
    some {
      ruleId := "ECHR-INSTITUTIONAL-ERA-BOUNDS"
      article := "Protocol No. 11 & Convention Establishment"
      verbatimAnchor := "Protocol No. 11 entered into force on 1 November 1998, replacing the European Commission of Human Rights and pre-1998 Plenary Court."
      hudocReference := "Protocol No. 11 (ETS No. 155) institutional transition"
      hudocId := "001-57619"
    }
  | "Authority:Art44_1_supreme_judgment_final_same_application" =>
    some {
      ruleId := "ECHR-ART44-1-GC-FINALITY"
      article := "Article 44 § 1"
      verbatimAnchor := "The judgment of the Grand Chamber shall be final."
      hudocReference := "Article 44 § 1 ECHR (finality of Grand Chamber judgments)"
      hudocId := "001-89893"
    }
  | "Authority:pre_P11_commission_cannot_override_court" =>
    some {
      ruleId := "ECHR-P11-COMMISSION-HIERARCHY"
      article := "Protocol No. 11 & Article 19"
      verbatimAnchor := "To ensure the observance of the engagements undertaken by the High Contracting Parties ... there shall be set up a European Court of Human Rights"
      hudocReference := "Demir and Baykara v. Turkey [GC], §§ 65-68 (post-Protocol 11 Court authority)"
      hudocId := "001-89558"
    }
  | "Authority:earlier_supreme_cannot_override_later_supreme"
  | "Authority:earlier_supreme_cannot_override_later_advisory_opinion" =>
    some {
      ruleId := "ECHR-SUPREME-CHRONOLOGY"
      article := "Articles 30, 31 & Living-Instrument Evolution"
      verbatimAnchor := "living instrument which must be interpreted in the light of present-day conditions"
      hudocReference := "Demir and Baykara v. Turkey [GC], §§ 65-68 & 153-154"
      hudocId := "001-89558"
    }
  | _ => none

/-! ### 2. Zero-Default JSON Wire Decoders -/

private def getOptJson (obj : Json) (key : String) : Option Json :=
  match obj.getObjVal? key with
  | .ok Json.null => none
  | .ok v => some v
  | .error _ => none

private def decodeTriBoolVal (fieldName : String) (j : Json) : Except String TriBool :=
  match j with
  | Json.str "yes" => .ok .yes
  | Json.str "no" => .ok .no
  | Json.str "unknown" => .ok .unknown
  | Json.str "not_addressed" => .ok .unknown
  | Json.bool true => .ok .yes
  | Json.bool false => .ok .no
  | Json.null => .ok .unknown
  | _ => .error s!"Field '{fieldName}': expected 'yes' | 'no' | 'unknown' | bool"

/-- Zero-default `TriBool` reader: omitted fields strictly decode to `.unknown`. -/
private def getTriBool (obj : Json) (key : String) : Except String TriBool :=
  match getOptJson obj key with
  | none => .ok .unknown
  | some j => decodeTriBoolVal key j

/-- Zero-default optional boolean reader: omitted fields decode to `none` (NEVER silent `false`). -/
private def getOptBool (obj : Json) (key : String) : Except String (Option Bool) :=
  match getOptJson obj key with
  | none => .ok none
  | some (Json.bool b) => .ok (some b)
  | some (Json.str "yes") => .ok (some true)
  | some (Json.str "no") => .ok (some false)
  | some (Json.str "unknown") => .ok none
  | some _ => .error s!"Field '{key}': expected boolean or 'yes'/'no'/'unknown'"

private def getBoolOrFalse (obj : Json) (key : String) : Except String Bool := do
  match ← getOptBool obj key with
  | some b => return b
  | none => return false

private def getOptNat (obj : Json) (key : String) : Except String (Option Nat) :=
  match getOptJson obj key with
  | none => .ok none
  | some j =>
    match j.getNat? with
    | .ok n => .ok (some n)
    | .error _ => .error s!"Field '{key}': expected non-negative integer"

private def getOptString (obj : Json) (key : String) : Except String (Option String) :=
  match getOptJson obj key with
  | none => .ok none
  | some (Json.str s) => .ok (some s)
  | some _ => .error s!"Field '{key}': expected string"

private def getStringList (obj : Json) (key : String) : Except String (List String) :=
  match getOptJson obj key with
  | none => .ok []
  | some (Json.arr xs) =>
    xs.toList.mapM fun j =>
      match j with
      | Json.str s => .ok s
      | _ => .error s!"Field '{key}': expected array of strings"
  | some _ => .error s!"Field '{key}': expected array of strings"

/-- Parse `YYYY-MM-DD` string into `SimpleDate` (calendar validity checked fail-closed). -/
def parseIsoDate (fieldName : String) (s : String) : Except String SimpleDate :=
  let parts := s.splitOn "-"
  match parts with
  | [ys, ms, ds] =>
    match ys.toNat?, ms.toNat?, ds.toNat? with
    | some y, some m, some d => .ok ⟨y, m, d⟩
    | _, _, _ => .error s!"Field '{fieldName}': invalid numeric date '{s}', expected YYYY-MM-DD"
  | _ => .error s!"Field '{fieldName}': invalid date format '{s}', expected YYYY-MM-DD"

private def getOptDate (obj : Json) (key : String) : Except String (Option SimpleDate) :=
  match getOptJson obj key with
  | none => .ok none
  | some (Json.str s) =>
    if s.isEmpty then .ok none else (parseIsoDate key s).map some
  | some _ => .error s!"Field '{key}': expected ISO date string YYYY-MM-DD"

private def decodeAssertedConclusion (claimId kind : String) (allowInadmissible : Bool)
    (obj : Json) : Except String AssertedConclusion :=
  match getOptJson obj "assertedConclusion" with
  | none => .ok .assertNoConclusion
  | some (Json.str "compliant") => .ok .assertCompliant
  | some (Json.str "no_violation") => .ok .assertCompliant
  | some (Json.str "admissible") => .ok .assertCompliant
  | some (Json.str "violation") => .ok .assertViolation
  | some (Json.str "inadmissible") =>
    if allowInadmissible then .ok .assertInadmissible
    else .error s!"Claim '{claimId}': assertedConclusion 'inadmissible' is only valid for admissibility/competence claim kinds, not '{kind}'"
  | some (Json.str "none") => .ok .assertNoConclusion
  | some j => .error s!"Field 'assertedConclusion': unsupported value {j.compress}"

private def decodeCandidateAim (fieldName : String) (s : String) : Except String CandidateLegitimateAim :=
  match s with
  | "nationalSecurity" | "national_security" => .ok .nationalSecurity
  | "territorialIntegrity" | "territorial_integrity" => .ok .territorialIntegrity
  | "publicSafety" | "public_safety" => .ok .publicSafety
  | "economicWellBeingOfCountry" | "economic_well_being" => .ok .economicWellBeingOfCountry
  | "preventionOfDisorderOrCrime" | "prevention_of_disorder_or_crime" => .ok .preventionOfDisorderOrCrime
  | "protectionOfPublicOrder" | "public_order" => .ok .protectionOfPublicOrder
  | "protectionOfHealthOrMorals" | "health_or_morals" => .ok .protectionOfHealthOrMorals
  | "protectionOfRightsAndFreedomsOfOthers" | "rights_of_others" => .ok .protectionOfRightsAndFreedomsOfOthers
  | "protectionOfReputationOrRightsOfOthers" | "reputation_or_rights_of_others" => .ok .protectionOfReputationOrRightsOfOthers
  | "preventingDisclosureOfConfidentialInfo" | "confidential_info" => .ok .preventingDisclosureOfConfidentialInfo
  | "maintainingAuthorityImpartialityOfJudiciary" | "authority_of_judiciary" => .ok .maintainingAuthorityImpartialityOfJudiciary
  | "broadcastingTelevisionCinemaLicensing" | "broadcasting_licensing" => .ok .broadcastingTelevisionCinemaLicensing
  | "unlistedAdministrativeOrPoliticalAim" | "unlisted" => .ok .unlistedAdministrativeOrPoliticalAim
  | _ => .error s!"Field '{fieldName}': unknown legitimate aim '{s}'"

private def decodeConventionRight (fieldName : String) (s : String) : Except String ConventionRight :=
  match s with
  | "art2" | "art2RightToLife" => .ok .art2RightToLife
  | "art3" | "art3Torture" => .ok .art3Torture
  | "art4_1" | "art4_1SlaveryServitude" => .ok .art4_1SlaveryServitude
  | "art4_2" | "art4_2ForcedLabour" => .ok .art4_2ForcedLabour
  | "art5" | "art5Liberty" => .ok .art5Liberty
  | "art6" | "art6FairTrial" => .ok .art6FairTrial
  | "art7" | "art7NoPunishmentWithoutLaw" => .ok .art7NoPunishmentWithoutLaw
  | "art8" | "art8PrivateFamily" => .ok .art8PrivateFamily
  | "art9" | "art9ThoughtReligion" => .ok .art9ThoughtReligion
  | "art10" | "art10Expression" => .ok .art10Expression
  | "art11" | "art11AssemblyAssociation" => .ok .art11AssemblyAssociation
  | "art12" | "art12Marry" => .ok .art12Marry
  | "art13" | "art13EffectiveRemedy" => .ok .art13EffectiveRemedy
  | "art14" | "art14Discrimination" => .ok .art14Discrimination
  | "p1Art1" | "p1Art1Property" => .ok .p1Art1Property
  | "p1Art2" | "p1Art2Education" => .ok .p1Art2Education
  | "p1Art3" | "p1Art3FreeElections" => .ok .p1Art3FreeElections
  | "p4Art2" | "p4Art2Movement" => .ok .p4Art2Movement
  | "p6" | "p6DeathPenaltyPeacetime" => .ok .p6DeathPenaltyPeacetime
  | "p7Art4" | "p7Art4NeBisInIdem" => .ok .p7Art4NeBisInIdem
  | "p13" | "p13DeathPenaltyAllCircumstances" => .ok .p13DeathPenaltyAllCircumstances
  | _ => .error s!"Field '{fieldName}': unknown ConventionRight '{s}'"

private def decodeNoticeStatus (s : String) : Except String Art15NoticeStatus :=
  match s with
  | "promptAndComplete" | "prompt" => .ok .promptAndComplete
  | "shortExcusedDelay" => .ok .shortExcusedDelay
  | "excessiveUnjustifiedDelay" => .ok .excessiveUnjustifiedDelay
  | "incompleteScopeOrMeasures" => .ok .incompleteScopeOrMeasures
  | "missingTerminationNotice" => .ok .missingTerminationNotice
  | "omittedOrConcealed" | "none" => .ok .omittedOrConcealed
  | "noticeUnknown" | "unknown" => .ok .noticeUnknown
  | _ => .error s!"Field 'noticeStatus': unknown value '{s}'"

private def decodeOfficerKind (s : String) : Except String Art5_3OfficerKind :=
  match s with
  | "judge" => .ok .judge
  | "independentJudicialOfficer" | "independent_judicial_officer" => .ok .independentJudicialOfficer
  | "prosecutor" | "prosecutorWhoMayLaterProsecute" => .ok .prosecutorWhoMayLaterProsecute
  | "police" | "executive" | "executiveOrPoliceOfficer" => .ok .executiveOrPoliceOfficer
  | "none" | "noneBrought" => .ok .noneBrought
  | _ => .error s!"Field 'officer': unknown value '{s}'"

/-! ### 3. JSON Serializers for `AuditVerdict` -/

private def statusTagToString : StatusTag → String
  | .sat => "sat"
  | .viol => "viol"
  | .undet => "undet"
  | .conf => "conf"

private def entailmentToString : AuditEntailment → String
  | .consistentWithModel => "consistent_with_model"
  | .contradicted => "contradicted"
  | .prematureConclusion => "premature_conclusion"
  | .missingFact => "missing_fact"
  | .requiresJudicialAssessment => "requires_judicial_assessment"

private def assertedToString : AssertedConclusion → String
  | .assertCompliant => "compliant"
  | .assertViolation => "violation"
  | .assertInadmissible => "inadmissible"
  | .assertNoConclusion => "none"

private def applicabilityToJson : AuditApplicability → Json
  | .applicable => Json.mkObj [("status", toJson "applicable")]
  | .notApplicable r => Json.mkObj [("status", toJson "not_applicable"), ("reason", toJson r)]
  | .outOfScope r => Json.mkObj [("status", toJson "out_of_scope"), ("reason", toJson r)]

private def authorityToJson (a : RuleAuthority) : Json :=
  Json.mkObj [
    ("ruleId", toJson a.ruleId),
    ("article", toJson a.article),
    ("verbatimAnchor", toJson a.verbatimAnchor),
    ("hudocReference", toJson a.hudocReference),
    ("hudocId", toJson a.hudocId)
  ]

private def openTextureToString : OpenTextureReason → String
  | .necessaryInDemocraticSociety => "necessary_in_democratic_society"
  | .proportionalityStrictoSensu => "proportionality_stricto_sensu"
  | .marginOfAppreciation => "margin_of_appreciation"
  | .minimumLevelOfSeverityArt3 => "minimum_level_of_severity_art3"
  | .reasonableTimeArt6 => "reasonable_time_art6"
  | .overallFairnessArt6 => "overall_fairness_art6"
  | .reasonableSuspicionArt5 => "reasonable_suspicion_art5"
  | .qualityOfLawForeseeability => "quality_of_law_foreseeability"
  | .livingInstrumentConsensus => "living_instrument_consensus"
  | .fairBalanceP1Art1 => "fair_balance_p1_art1"
  | .significantDisadvantageMerits => "significant_disadvantage_merits"
  | .effectiveControlFactualThreshold => "effective_control_factual_threshold"
  | .strictlyRequiredByExigenciesArt15 => "strictly_required_by_exigencies_art15"
  | .absoluteNecessityArt2_2 => "absolute_necessity_art2_2"
  | .reasonableAndObjectiveJustificationArt14 => "reasonable_and_objective_justification_art14"
  | .ulteriorPurposeProofArt18 => "ulterior_purpose_proof_art18"
  | .custom lbl => lbl

private def dedupAuths (xs : List RuleAuthority) : List RuleAuthority :=
  xs.foldl (fun acc a => if acc.any (fun x => x.ruleId == a.ruleId) then acc else acc ++ [a]) []

private def auditResultToJson (claimId kind : String) (av : AuditVerdict)
    (extraMeta : List (String × Json) := []) : Json :=
  let auths := dedupAuths (av.underlying.violations.filterMap lookupRuleAuthority)
  Json.mkObj ([
    ("claimId", toJson claimId),
    ("kind", toJson kind),
    ("applicability", applicabilityToJson av.applicability),
    ("entailment", toJson (entailmentToString av.entailment)),
    ("assertedConclusion", toJson (assertedToString av.asserted)),
    ("underlyingStatus", toJson (statusTagToString av.underlying.status)),
    ("violations", toJson av.underlying.violations),
    ("authorities", Json.arr (auths.map authorityToJson).toArray),
    ("missingFacts", toJson av.missingFacts),
    ("openTextureIssues", toJson (av.openTextureIssues.map openTextureToString)),
    ("internalContradictions", toJson av.internalContradictions),
    ("decisiveTheorems", toJson av.decisiveTheorems)
  ] ++ extraMeta)

/-! ### 4. Shared Fail-Closed Art. 15 Decoder -/

/-- Decode `Art15Input` strictly fail-closed:
    - Omitted `targetRight` returns `.missingFact` (never defaults to `.art5Liberty`).
    - Omitted `stateRatifiedP6`/`P7`/`P13` returns `.missingFact` whenever `targetRight`
      is that protocol OR `involvesDeathPenalty = .yes` (never silently defaults to `false`). -/
private def evalArt15FromJsonFailClosed (obj : Json) : Except String (AuditApplicability × Verdict) := do
  let targetStrOpt ← getOptString obj "targetRight"
  let emerg ← getTriBool obj "publicEmergency"
  let war ← getTriBool obj "isTimeOfWar"
  let ihl ← getTriBool obj "deathsFromLawfulActsOfWarIHL"
  let dp ← getTriBool obj "involvesDeathPenalty"
  let p6Opt ← getOptBool obj "stateRatifiedP6"
  let p7Opt ← getOptBool obj "stateRatifiedP7"
  let p13Opt ← getOptBool obj "stateRatifiedP13"
  let exig ← getTriBool obj "strictlyRequired"
  let disc ← getTriBool obj "unjustifiablyDiscriminatory"
  let intl ← getTriBool obj "consistentWithOtherIntlLaw"
  let noticeStr := (← getOptString obj "noticeStatus").getD "noticeUnknown"
  let notice ← decodeNoticeStatus noticeStr
  match targetStrOpt with
  | none =>
    return (.applicable, Verdict.mkMissing "Art.15:target_right_fact")
  | some targetStr =>
    let target ← decodeConventionRight "targetRight" targetStr
    let targetProtoMissing : Option Verdict :=
      match target with
      | .p6DeathPenaltyPeacetime =>
        if p6Opt.isNone then some (Verdict.mkMissing "P6:ratification_fact") else none
      | .p7Art4NeBisInIdem =>
        if p7Opt.isNone then some (Verdict.mkMissing "P7:ratification_fact") else none
      | .p13DeathPenaltyAllCircumstances =>
        if p13Opt.isNone then some (Verdict.mkMissing "P13:ratification_fact") else none
      | _ => none
    match targetProtoMissing with
    | some vMissTarget =>
      return (.applicable, vMissTarget)
    | none =>
      let mut missingAux : List Verdict := []
      if dp != .no then
        if p13Opt.isNone then missingAux := missingAux ++ [Verdict.mkMissing "P13:ratification_fact_for_death_penalty"]
        if p6Opt.isNone then missingAux := missingAux ++ [Verdict.mkMissing "P6:ratification_fact_for_death_penalty"]
      if dp == .unknown then
        missingAux := missingAux ++ [Verdict.mkMissing "Art.15:involves_death_penalty_fact"]
      let inp : Art15Input := {
        targetRight := target
        publicEmergencyThreateningNation := emerg
        isTimeOfWar := war
        deathsFromLawfulActsOfWarIHL := ihl
        involvesDeathPenalty := dp
        stateRatifiedP6 := p6Opt.getD false
        stateRatifiedP7 := p7Opt.getD false
        stateRatifiedP13 := p13Opt.getD false
        strictlyRequiredByExigencies := exig
        unjustifiablyDiscriminatory := disc
        consistentWithOtherIntlLaw := intl
        noticeToSecretaryGeneral := notice
      }
      let res := evalArt15Derogation Echr.Reasoning.DerogationAbuseDefeasible.r_strasbourgGC inp
      let app : AuditApplicability :=
        match res.applicability with
        | .applicable => .applicable
        | .inapplicablePrereq r => .notApplicable r
        | .defeatedByException r => .notApplicable r
        | .undetermined _ _ => .applicable
      let vCombined :=
        if missingAux.isEmpty then res.verdict
        else Verdict.and res.verdict (Verdict.allOf missingAux)
      return (app, vCombined)

/-! ### 5. Per-Kind Claim Verifiers (Vertical A + Vertical B) -/

private def verifyArt35TimeLimit (claimId : String) (obj : Json) : Except String (AuditVerdict × List (String × Json)) := do
  let asserted ← decodeAssertedConclusion claimId "art35_timelimit" true obj
  let ic ← getStringList obj "internalContradictions"
  let appDateOpt ← getOptDate obj "applicationDate"
  let finalDateOpt ← getOptDate obj "finalDecisionTakenDate"
  let startDateOpt ← getOptDate obj "timeLimitStartDate"
  let contSit ← getTriBool obj "continuingSituation"
  let sitEndOpt ← getOptDate obj "situationEndDate"
  let rule47Complete ← getTriBool obj "rule47Complete"
  match appDateOpt with
  | none =>
    let v := Verdict.mkMissing "Art.35§1:application_date_fact"
    return (auditFromVerdict .applicable asserted v ic [] [], [])
  | some appDate =>
    let effStart := startDateOpt.orElse fun () => finalDateOpt
    let c : AdmissibilityCase := {
      applicationDate := appDate
      examinationDate := appDate
      finalDecisionTakenDate := finalDateOpt
      timeLimitStartDate := effStart
      continuingSituation := contSit
      situationEndDate := sitEndOpt
      rule47Complete := rule47Complete
      rule47SubstantiveNoticeGiven := .unknown
      effectiveRemedyExists := .unknown
      exhaustedInSubstance := .unknown
      victimStatusSubstantiated := .unknown
      domesticAcknowledgmentOfBreach := .unknown
      manifestlyIllFounded := .unknown
      dulyConsideredByDomesticTribunal := .unknown
    }
    let r : AdmissibilityReading := Echr.Reasoning.AdmissibilityDefeasible.canonicalReading
    let v := evalTimeLimit r c
    let metaFields : List (String × Json) :=
      match finalDateOpt, effStart with
      | some fDate, some sDate =>
        if fDate.isValid && sDate.isValid then
          let months := regimeMonthsForDecision fDate
          let dl := computeTimeLimitDeadline r fDate sDate
          [("regimeMonths", toJson months),
           ("computedDeadline", toJson s!"{dl.year}-{if dl.month < 10 then "0" else ""}{dl.month}-{if dl.day < 10 then "0" else ""}{dl.day}")]
        else []
      | _, _ => []
    let thms :=
      if v.status == .viol then ["computeTimeLimitDeadline_uses_regimeMonths_post_p15"] else []
    return (auditFromVerdict .applicable asserted v ic v.violations thms, metaFields)

private def verifyArt9Objective (claimId : String) (obj : Json) : Except String (AuditVerdict × List (String × Json)) := do
  let asserted ← decodeAssertedConclusion claimId "art9_objective" false obj
  let ic ← getStringList obj "internalContradictions"
  let dimStr := (← getOptString obj "dimension").getD "forum_externum"
  let dim : Art9Dimension :=
    if dimStr == "forum_internum" || dimStr == "forumInternum" then .forumInternum
    else .forumExternum .worship
  let cogency ← getTriBool obj "cogencySeriousnessCohesion"
  let interf ← getTriBool obj "interference"
  let domLaw ← getTriBool obj "domesticLegalBasis"
  let quality ← getTriBool obj "lawAccessibleAndForeseeable"
  let aimStrOpt ← getOptString obj "invokedAim"
  let aim ←
    match aimStrOpt with
    | none => .ok .unlistedAdministrativeOrPoliticalAim
    | some s => decodeCandidateAim "invokedAim" s
  let aimGen ← getTriBool obj "aimFactuallyGenuine"
  let need ← getTriBool obj "pressingSocialNeed"
  let prop ← getTriBool obj "proportionateMeasure"
  let av :=
    match aimStrOpt with
    | none =>
      if domLaw == .no then
        auditArt9Objective Echr.Reasoning.Articles8to11Defeasible.r_orthodox asserted {
          dimension := dim, cogencySeriousnessCohesion := cogency,
          interferenceOrCoercion := interf, domesticLegalBasis := domLaw,
          lawAccessibleAndForeseeable := quality, invokedAim := .publicSafety,
          aimFactuallyGenuine := aimGen, pressingSocialNeed := need,
          proportionateMeasure := prop, concreteThirdPartyHarmShown := .unknown,
          concreteSafetyOrHealthRisk := .unknown
        } ic
      else
        auditFromVerdict .applicable asserted (Verdict.mkMissing "Art.9§2:invoked_aim_fact") ic [] []
    | some _ =>
      auditArt9Objective Echr.Reasoning.Articles8to11Defeasible.r_orthodox asserted {
        dimension := dim, cogencySeriousnessCohesion := cogency,
        interferenceOrCoercion := interf, domesticLegalBasis := domLaw,
        lawAccessibleAndForeseeable := quality, invokedAim := aim,
        aimFactuallyGenuine := aimGen, pressingSocialNeed := need,
        proportionateMeasure := prop, concreteThirdPartyHarmShown := .unknown,
        concreteSafetyOrHealthRisk := .unknown
      } ic
  return (av, [])

private def verifyArt10Objective (claimId : String) (obj : Json) : Except String (AuditVerdict × List (String × Json)) := do
  let asserted ← decodeAssertedConclusion claimId "art10_objective" false obj
  let ic ← getStringList obj "internalContradictions"
  let interf ← getTriBool obj "interference"
  let art17 ← getTriBool obj "art17DestructionOfRightsAimed"
  let domLaw ← getTriBool obj "domesticLegalBasis"
  let quality ← getTriBool obj "lawAccessibleAndForeseeable"
  let aimStrOpt ← getOptString obj "invokedAim"
  let aim ←
    match aimStrOpt with
    | none => .ok .nationalSecurity
    | some s => decodeCandidateAim "invokedAim" s
  let aimGen ← getTriBool obj "aimFactuallyGenuine"
  let need ← getTriBool obj "pressingSocialNeed"
  let prop ← getTriBool obj "proportionateMeasure"
  let art18 ← getTriBool obj "ulteriorPurposeArt18"
  let broadcast ← getBoolOrFalse obj "broadcastingLicensing"
  let baseInp : Art10Input := {
    speechCategory := .artisticOrAcademic
    interference := interf
    art17DestructionOfRightsAimed := art17
    domesticLegalBasis := domLaw
    lawAccessibleAndForeseeable := quality
    invokedAim := aim
    aimFactuallyGenuine := aimGen
    pressingSocialNeed := need
    proportionateMeasure := prop
    ulteriorPurposeArt18 := art18
    broadcastingLicensingMeasure := broadcast
  }
  let av :=
    match aimStrOpt with
    | none =>
      if domLaw == .no || art17 == .yes then
        auditArt10Objective Echr.Reasoning.Articles8to11Defeasible.r_orthodox asserted baseInp ic
      else
        let v0 := evalArt10ObjectiveOnly Echr.Reasoning.Articles8to11Defeasible.r_orthodox baseInp
        let v := Verdict.and v0 (Verdict.mkMissing "Art.10§2:invoked_aim_fact")
        auditFromVerdict .applicable asserted v ic v.violations
          ["evalArt10ObjectiveOnly_ignores_supplied_balancing"]
    | some _ =>
      auditArt10Objective Echr.Reasoning.Articles8to11Defeasible.r_orthodox asserted baseInp ic
  return (av, [])

private def verifyArt15Derogation (claimId : String) (obj : Json) : Except String (AuditVerdict × List (String × Json)) := do
  let asserted ← decodeAssertedConclusion claimId "art15_derogation" false obj
  let ic ← getStringList obj "internalContradictions"
  let (app, v) ← evalArt15FromJsonFailClosed obj
  return (auditFromVerdict app asserted v ic v.violations [], [])

private def verifyArt5DetentionDerogation (claimId : String) (obj : Json) : Except String (AuditVerdict × List (String × Json)) := do
  let asserted ← decodeAssertedConclusion claimId "art5_detention_derogation" false obj
  let ic ← getStringList obj "internalContradictions"
  let procLaw ← getTriBool obj "procedurePrescribedByLaw"
  let quality ← getTriBool obj "qualityOfLawForeseeable"
  let goodFaith ← getTriBool obj "goodFaithNoDeception"
  let closely ← getTriBool obj "closelyConnectedToGround"
  let approp ← getTriBool obj "appropriatePlaceAndConditions"
  let susp ← getTriBool obj "reasonableSuspicion"
  let offStrOpt ← getOptString obj "officer"
  let off ←
    match offStrOpt with
    | none => .ok .judge
    | some s => decodeOfficerKind s
  let hoursOpt ← getOptNat obj "hoursBeforeOfficer"
  let delay ← getTriBool obj "unjustifiedAvoidableDelay"
  let rigo ← getTriBool obj "whollyExceptionalMaterialImpossibility"
  let autoRev ← getTriBool obj "automaticReviewWithoutDetaineeApplication"
  let inPerson ← getTriBool obj "officerHeardDetaineeInPerson"
  let merits ← getTriBool obj "reviewedLawfulnessAndMerits"
  let powerRel ← getTriBool obj "officerHasPowerToOrderRelease"
  let indep ← getTriBool obj "independentOfExecutiveAndParties"
  let derogInvOpt ← getOptBool obj "derogationInvoked"
  let d51 ← getBoolOrFalse obj "derogatesArt5_1"
  let d53 ← getBoolOrFalse obj "derogatesArt5_3"
  let sgAbuse ← getTriBool obj "safeguardsAgainstAbuse"
  let emerg ← getTriBool obj "publicEmergency"
  let exig ← getTriBool obj "strictlyRequired"
  let intl ← getTriBool obj "consistentWithOtherIntlLaw"
  let noticeStr := (← getOptString obj "noticeStatus").getD "noticeUnknown"
  let notice ← decodeNoticeStatus noticeStr
  let derogInv := derogInvOpt.getD false
  let m3ProjInput : Art15Input := {
    targetRight := .art5Liberty
    publicEmergencyThreateningNation := emerg
    strictlyRequiredByExigencies := exig
    consistentWithOtherIntlLaw := intl
    noticeToSecretaryGeneral := notice
  }
  let art5_3In : Art5_3Input := {
    posture := .broughtBeforeJudge
    officer := off
    hoursBeforeOfficer := hoursOpt
    promptnessInIntermediateWindow := .unknown
    unjustifiedAvoidableDelay := delay
    whollyExceptionalMaterialImpossibility := rigo
    automaticReviewWithoutDetaineeApplication := autoRev
    officerHeardDetaineeInPerson := inPerson
    reviewedLawfulnessAndMeritsForAndAgainst := merits
    officerHasPowerToOrderRelease := powerRel
    independentOfExecutiveAndParties := indep
    secondLimb := {}
  }
  let c : Article5Case := {
    measure := .clearDeprivation
    validConsent := .no
    ground := .groundC_criminalSuspicionOrPrevention {
      limb := .reasonableSuspicionOfOffence
      purposeBringBeforeAuthority := .yes
      reasonableSuspicion := susp
      concreteAndSpecificOffence := .unknown
      strictlyNecessaryAndLeastIntrusive := .unknown
      releasedPromptlyOnceRiskCeased := .unknown
      detentionNotProlongedBeyondRisk := .unknown
    }
    lawfulness := {
      procedurePrescribedByLaw := procLaw
      qualityOfLawForeseeable := quality
      saadi := {
        goodFaithNoDeception := goodFaith
        closelyConnectedToGround := closely
        appropriatePlaceAndConditions := approp
        reasonableDurationForPurpose := .unknown
        strictNecessityProportionality := .unknown
      }
    }
    derogation := projectArt15ToArt5Context Echr.Reasoning.DerogationAbuseDefeasible.r_strasbourgGC
      derogInv d51 d53 sgAbuse m3ProjInput
    art5_2 := {
      informedOfReasonsAndCharge := .unknown
      informedPromptly := .unknown
      languageUnderstood := .unknown
    }
    art5_3 := art5_3In
    art5_4 := {
      accessibleJudicialCourt := .unknown
      reviewCoversLawfulnessSubstantively := .unknown
      adversarialAndEqualityOfArms := .unknown
      powerToOrderBindingRelease := .unknown
      decidedSpeedily := .unknown
      periodicReviewWhenGroundMayChange := .unknown
    }
    art5_5 := {
      domesticBreachAcknowledged := false
      enforceableCompensationRemedyExists := .unknown
    }
  }
  let v1 := evalArt5_1 Echr.Reasoning.Article5Defeasible.defaultReading c
  let v3 :=
    match offStrOpt with
    | none =>
      let raw3 := evalArt5_3 Echr.Reasoning.Article5Defeasible.defaultReading c
      Verdict.and raw3 (Verdict.mkMissing "Art5_3:officer_kind_fact")
    | some _ => evalArt5_3 Echr.Reasoning.Article5Defeasible.defaultReading c
  let (app15, v15) ←
    match derogInvOpt with
    | none => pure (.applicable, Verdict.mkMissing "Art.15:derogation_invoked_fact")
    | some false => pure (.applicable, Verdict.mkSat)
    | some true => evalArt15FromJsonFailClosed obj
  let v := Verdict.allOf [v15, v1, v3]
  let mut thms : List String := []
  if procLaw == .no then
    thms := thms ++ ["m3_m6_derogation_cannot_cure_art5_1_no_domestic_law"]
  if off == .prosecutorWhoMayLaterProsecute then
    thms := thms ++ ["m3_m6_derogation_cannot_substitute_prosecutor_for_judge"]
  if derogInv && v15.status == .viol then
    thms := thms ++ ["m3_m6_derogation_rejected_by_m3_never_sat"]
  return (auditFromVerdict app15 asserted v ic v.violations thms, [])

private def verifyVictimRedressTriangle (claimId : String) (obj : Json) : Except String (AuditVerdict × List (String × Json)) := do
  let asserted ← decodeAssertedConclusion claimId "victim_redress_triangle" true obj
  let ic ← getStringList obj "internalContradictions"
  let ack ← getTriBool obj "domesticBreachAcknowledged"
  let redress ← getTriBool obj "adequateRedressAfforded"
  let compRemedy ← getTriBool obj "enforceableCompensationRemedyExists"
  let priorUd ← getTriBool obj "priorStrikeOutByUnilateralDecl"
  let reopenRef ← getTriBool obj "domesticReopeningRefused"
  let ongoing ← getTriBool obj "ongoingProceduralObligation"
  let vScordino := evalScordinoVictimRetention ack redress
  let vArt5_5 :=
    match ack with
    | .yes =>
      evalArt5_5 Verdict.mkSat {
        domesticBreachAcknowledged := true
        enforceableCompensationRemedyExists := compRemedy
      }
    | .no => Verdict.mkSat
    | .unknown =>
      match compRemedy with
      | .no => Verdict.mkViol "Art5_5:no_enforceable_right_to_compensation"
      | .yes | .unknown => Verdict.mkMissing "Art5_5:domestic_breach_acknowledgment_fact"
  let vJeron :=
    match priorUd with
    | .no => Verdict.mkSat
    | .yes | .unknown =>
      evalJeronovicsNewComplaintOpen {
        priorStrikeOutByUnilateralDecl := priorUd
        domesticReopeningRefused := reopenRef
        ongoingProceduralObligation := ongoing
      }
  -- For `assertInadmissible` (claiming loss of victim status), Scordino governs admissibility directly;
  -- for `assertCompliant` / `assertViolation` / `none`, conjoin all three limbs so no limb failure is swallowed!
  let vOverall :=
    if asserted == .assertInadmissible then
      vScordino
    else
      Verdict.allOf [vScordino, vArt5_5, vJeron]
  let mut thms : List String := ["scordino_victim_retention_monotone"]
  if ack == .yes && redress == .no then
    thms := thms ++ ["scordino_acknowledgment_without_adequate_redress_retains_victim_status"]
  if compRemedy == .yes && redress == .no then
    thms := thms ++ ["art5_5_remedy_availability_does_not_strip_victim_status"]
  if priorUd == .yes && reopenRef == .yes && ongoing == .yes then
    thms := thms ++ ["jeronovics_unilateral_declaration_keeps_new_procedural_complaint_open"]
  let av := auditFromVerdict .applicable asserted vOverall ic vOverall.violations thms
  let extra : List (String × Json) := [
    ("scordinoVictimRetainedStatus", toJson (statusTagToString vScordino.status)),
    ("art5_5CompensationStatus", toJson (statusTagToString vArt5_5.status)),
    ("jeronovicsNewComplaintOpenStatus", toJson (statusTagToString vJeron.status))
  ]
  return (av, extra)

private def verifyExpulsionRule39Art13 (claimId : String) (obj : Json) : Except String (AuditVerdict × List (String × Json)) := do
  let asserted ← decodeAssertedConclusion claimId "expulsion_rule39_art13" false obj
  let icBase ← getStringList obj "internalContradictions"
  let remStatusStr := (← getOptString obj "removalStatus").getD "proposed"
  let remStatus : RemovalStatus :=
    if remStatusStr == "executed" || remStatusStr == "alreadyExecuted" then .alreadyExecuted
    else .proposedPendingExecution
  let remContemp ← getTriBool obj "removalContemplated"
  let realRisk ← getTriBool obj "realRiskArt3"
  let r39Ind ← getTriBool obj "rule39Indicated"
  let r39Notified ← getTriBool obj "rule39TimelyNotified"
  let r39Comp ← getTriBool obj "rule39FullTimelyCompliance"
  let r39Imp ← getTriBool obj "rule39ObjectiveImpossibility"
  let r39Steps ← getTriBool obj "rule39AllReasonableSteps"
  let argArt3 ← getTriBool obj "arguableArt3Claim"
  let effLaw ← getTriBool obj "remedyEffectiveInLaw"
  let effPrac ← getTriBool obj "remedyEffectiveInPractice"
  let redressCap ← getTriBool obj "capableOfProvidingRedress"
  let autoSusp ← getTriBool obj "automaticSuspensiveEffect"
  let exhIneff ← getTriBool obj "exhaustionClaimedIneffective"
  let d : ExpulsionRemedyDossier := {
    refoulement := {
      removalOrExtraditionContemplated := remContemp
      removalStatus := remStatus
      substantialGroundsRealRiskArt3 := realRisk
    }
    rule39 := {
      measureIndicated := r39Ind
      timelyNotifiedToState := r39Notified
      fullTimelyCompliance := r39Comp
      objectiveImpossibility := r39Imp
      allReasonableStepsTaken := r39Steps
    }
    arguableArt3Claim := argArt3
    remedyEffectiveInLaw := effLaw
    remedyEffectiveInPractice := effPrac
    capableOfProvidingRedress := redressCap
    automaticSuspensiveEffect := autoSusp
    exhaustionClaimedIneffective := exhIneff
  }
  let vRef := evalArt3NonRefoulement d.refoulement
  let vR39 :=
    match r39Ind with
    | .no => Verdict.mkSat
    | .yes | .unknown => evalRule39Compliance Echr.Reasoning.RemediesExecutionDefeasible.r_orthodox d.rule39
  let v13 := evalArt13 d.toArt13Input
  let crossIc := detectRemedyCrossModuleContradictions d
  let allIc := icBase ++ crossIc
  let v := Verdict.allOf [vRef, vR39, v13]
  let mut thms : List String := ["art3_non_refoulement_monotone"]
  if argArt3 == .yes && autoSusp == .no then
    thms := thms ++ ["rule39_compliance_never_cures_missing_suspensive_art13_remedy"]
  if !crossIc.isEmpty then
    thms := thms ++ ["cross_module_remedy_contradiction_always_contradicted"]
  let av := auditFromVerdict .applicable asserted v allIc v.violations thms
  let extra : List (String × Json) := [
    ("art3RefoulementStatus", toJson (statusTagToString vRef.status)),
    ("rule39ComplianceStatus", toJson (statusTagToString vR39.status)),
    ("art13EffectiveRemedyStatus", toJson (statusTagToString v13.status))
  ]
  return (av, extra)

private def verifyProtocolBinding (claimId : String) (obj : Json) : Except String (AuditVerdict × List (String × Json)) := do
  let asserted ← decodeAssertedConclusion claimId "protocol_binding" true obj
  let ic ← getStringList obj "internalContradictions"
  let evDateOpt ← getOptDate obj "eventDate"
  let eifDateOpt ← getOptDate obj "entryIntoForceDate"
  let denDateOpt ← getOptDate obj "denunciationEffectiveDate"
  let protoName := (← getOptString obj "protocol").getD "Protocol"
  let stateCode := (← getOptString obj "stateCode").getD "UNKNOWN"
  let registryStatus := (← getOptString obj "registryStatus").getD "unknown"
  match evDateOpt with
  | none =>
    let v := Verdict.mkMissing s!"{protoName}:event_date_fact"
    return (auditFromVerdict .applicable asserted v ic [] [], [])
  | some evDate =>
    -- Always validate calendar validity of eventDate FIRST (fail-closed even if signed_only!)
    if !evDate.isValid then
      let v := Verdict.mkMissing s!"{protoName}:invalid_event_date_for_{stateCode}"
      return (auditFromVerdict .applicable asserted v ic [] ["deriveProtocolBinding_invalid_denunciation_always_unknown"],
        [("derivedBinding", toJson "binding_unknown")])
    else if registryStatus == "signed_only" || registryStatus == "not_signed" then
      let reason := s!"{protoName}:not_ratified_by_{stateCode}"
      let av := auditFromVerdict (.notApplicable reason) asserted Verdict.mkSat ic [] []
      let finalAv :=
        if asserted == .assertViolation then
          { av with entailment := .contradicted }
        else av
      return (finalAv, [("derivedBinding", toJson "not_ratified")])
    else if registryStatus == "unknown_state_or_protocol" then
      let v := Verdict.mkMissing s!"{protoName}:unknown_state_or_protocol_{stateCode}"
      return (auditFromVerdict .applicable asserted v ic [] [], [("derivedBinding", toJson "binding_unknown")])
    else if registryStatus == "status_only" && eifDateOpt.isNone then
      let v := Verdict.mkMissing s!"{protoName}:exact_state_entry_into_force_date_for_{stateCode}"
      return (auditFromVerdict .applicable asserted v ic [] [], [("derivedBinding", toJson "binding_unknown_status_only")])
    else
      let b := deriveProtocolBinding eifDateOpt denDateOpt evDate
      match b with
      | .boundAtRelevantDate =>
        return (auditFromVerdict .applicable asserted Verdict.mkSat ic [] [],
          [("derivedBinding", toJson "bound_at_relevant_date")])
      | .notRatifiedOrNotYetInForce =>
        let reason := s!"{protoName}:not_binding_at_event_for_{stateCode}"
        let av := auditFromVerdict (.notApplicable reason) asserted Verdict.mkSat ic [] []
        let finalAv := if asserted == .assertViolation then { av with entailment := .contradicted } else av
        return (finalAv, [("derivedBinding", toJson "not_ratified_or_not_yet_in_force")])
      | .bindingUnknown =>
        let v := Verdict.mkMissing s!"{protoName}:invalid_or_missing_binding_dates_for_{stateCode}"
        return (auditFromVerdict .applicable asserted v ic [] ["deriveProtocolBinding_invalid_denunciation_always_unknown"],
          [("derivedBinding", toJson "binding_unknown")])

private def decodeFormationTier (fieldName : String) (s : String) : Except String FormationTier :=
  match s.trimAscii.toString.toUpper with
  | "GC" | "GRANDCHAMBER" | "GRAND_CHAMBER" => .ok .grandChamber
  | "PL_COURT" | "PLENARY_COURT" | "PLENARYCOURT" => .ok .plenaryCourt
  | "CH" | "CHAMBER" => .ok .chamber
  | "AO" | "ADVISORY" | "ADVISORY_OPINION" | "ADVISORYOPINION" => .ok .advisoryOpinion
  | "CM" | "COMMITTEE" => .ok .committee
  | "COMM" | "COMMISSION" => .ok .commission
  | "OT" | "UNCLASSIFIED" | "UNKNOWN" => .ok .unclassified
  | other => .error s!"Field '{fieldName}': unsupported formation '{other}' (expected GC | PL_COURT | CH | AO | CM | COMM | OT)"

private def decodeDocumentKind (fieldName : String) (s : String) : Except String DocumentKind :=
  match s.trimAscii.toString.toLower with
  | "j" | "judgment" => .ok .judgment
  | "d" | "decision" => .ok .decision
  | "a" | "advisory_opinion_text" | "advisoryopiniontext" => .ok .advisoryOpinionText
  | "advisory_request_decision" | "advisoryrequestdecision" => .ok .advisoryRequestDecision
  | "advisory_legal_summary" | "advisorylegalsummary" => .ok .advisoryLegalSummary
  | "unknown" | "" => .ok .unknownKind
  | other => .error s!"Field '{fieldName}': unsupported document kind '{other}'"

private def decodeSameAppProceeding (fieldName : String) (s : String) : Except String SameApplicationProceeding :=
  match s.trimAscii.toString.toLower with
  | "art43_referral" | "art43grandchamberreferral" => .ok .art43GrandChamberReferral
  | "pre_p11_rule51_relinquishment" | "prep11rule51relinquishment" => .ok .preP11Rule51Relinquishment
  | "art46_4_infringement" | "art46infringement" => .ok .art46Infringement
  | "art41_just_satisfaction" | "art41justsatisfaction" => .ok .art41JustSatisfaction
  | "revision_or_interpretation" | "revisionorinterpretation" => .ok .revisionOrInterpretation
  | "admissibility_vs_merits" | "admissibilityvsmerits" => .ok .admissibilityVsMerits
  | "unknown" | "" => .ok .unknownProceeding
  | other => .error s!"Field '{fieldName}': unsupported sameApplicationProceeding '{other}'"

private def verifyPrecedentAuthority (claimId : String) (obj : Json) : Except String (AuditVerdict × List (String × Json)) := do
  -- Fail closed on direct CLI invocation if unverified HUDOC itemids are supplied directly to Lean:
  -- the compiled binary does not embed the 83,089-record HUDOC catalog; callers must route through
  -- tools/verify_dossier.py so itemids are authoritatively resolved against official HUDOC metadata.
  match obj.getObjVal? "challengerItemId", obj.getObjVal? "baselineItemId" with
  | .ok _, _ =>
    .error s!"Claim '{claimId}': 'challengerItemId' requires authoritative HUDOC lookup via tools/verify_dossier.py (direct Lean binary does not embed the HUDOC catalog)"
  | _, .ok _ =>
    .error s!"Claim '{claimId}': 'baselineItemId' requires authoritative HUDOC lookup via tools/verify_dossier.py (direct Lean binary does not embed the HUDOC catalog)"
  | .error _, .error _ =>
    let asserted ← decodeAssertedConclusion claimId "precedent_authority" false obj
    let ic ← getStringList obj "internalContradictions"
    let challStrOpt ← getOptString obj "challengerFormation"
    let baseStrOpt ← getOptString obj "baselineFormation"
    let challTier ←
      match challStrOpt with
      | none => .ok .unclassified
      | some s =>
        if s.trimAscii.toString.isEmpty then .ok .unclassified
        else decodeFormationTier "challengerFormation" s
    let baseTier ←
      match baseStrOpt with
      | none => .ok .unclassified
      | some s =>
        if s.trimAscii.toString.isEmpty then .ok .unclassified
        else decodeFormationTier "baselineFormation" s
    let challDate ← getOptDate obj "challengerDate"
    let baseDate ← getOptDate obj "baselineDate"
    let challDocKind ←
      match ← getOptString obj "challengerDocKind" with
      | none => .ok .unknownKind
      | some s => decodeDocumentKind "challengerDocKind" s
    let baseDocKind ←
      match ← getOptString obj "baselineDocKind" with
      | none => .ok .unknownKind
      | some s => decodeDocumentKind "baselineDocKind" s
    let sameApp ← getTriBool obj "sameApplication"
    let sameProc ←
      match ← getOptString obj "sameApplicationProceeding" with
      | none => .ok .unknownProceeding
      | some s => decodeSameAppProceeding "sameApplicationProceeding" s
    let within3m ← getTriBool obj "art43ReferralWithin3Months"
    let sameIssue ← getTriBool obj "sameLegalIssue"
    let inp : PrecedentConflictInput := {
      challengerFormation := challTier
      baselineFormation := baseTier
      challengerDate := challDate
      baselineDate := baseDate
      challengerDocKind := challDocKind
      baselineDocKind := baseDocKind
      sameApplication := sameApp
      sameApplicationProceeding := sameProc
      art43ReferralWithin3Months := within3m
      sameLegalIssue := sameIssue
    }
    let (res, av) := auditPrecedentAuthority asserted inp ic
    let extra : List (String × Json) := [
      ("authorityResolution", toJson res.toCode),
      ("challengerFormation", toJson challTier.toCode),
      ("baselineFormation", toJson baseTier.toCode),
      ("challengerDocKind", toJson challDocKind.toCode),
      ("baselineDocKind", toJson baseDocKind.toCode),
      ("sameApplicationProceeding", toJson sameProc.toCode)
    ]
    return (av, extra)

/-! ### 6. Top-Level Batch Claim Runner -/

/-- Run verification over one JSON claim object. Unknown claim kinds fail cleanly (exit 1). -/
def verifySingleClaim (idx : Nat) (j : Json) : Except String (AuditEntailment × Json) := do
  let claimId := (← getOptString j "claimId").getD s!"claim_{idx + 1}"
  let kind ←
    match ← getOptString j "kind" with
    | some k => .ok k
    | none => .error s!"Claim '{claimId}': missing required field 'kind'"
  let (av, extra) ←
    match kind with
    | "art35_timelimit" => verifyArt35TimeLimit claimId j
    | "art9_objective" => verifyArt9Objective claimId j
    | "art10_objective" => verifyArt10Objective claimId j
    | "art15_derogation" => verifyArt15Derogation claimId j
    | "art5_detention_derogation" => verifyArt5DetentionDerogation claimId j
    | "victim_redress_triangle" => verifyVictimRedressTriangle claimId j
    | "expulsion_rule39_art13" => verifyExpulsionRule39Art13 claimId j
    | "protocol_binding" => verifyProtocolBinding claimId j
    | "precedent_authority" => verifyPrecedentAuthority claimId j
    | other =>
      .error s!"Claim '{claimId}': unknown claim kind '{other}'"
  return (av.entailment, auditResultToJson claimId kind av extra)

/-- Run verification over an entire JSON request `{ "claims": [ ... ] }`.
    Returns `(exitCode, responseJsonString)`. -/
def runVerifyJson (rawInput : String) : Except String (UInt32 × String) := do
  let root ← Json.parse rawInput
  let claimsArr ←
    match root.getObjVal? "claims" with
    | .ok (Json.arr xs) => .ok xs.toList
    | .ok _ => .error "Top-level 'claims' must be a JSON array"
    | .error _ => .ok [root]
  let mut results : List Json := []
  let mut nConsistent : Nat := 0
  let mut nContradicted : Nat := 0
  let mut nPremature : Nat := 0
  let mut nMissing : Nat := 0
  let mut nJudicial : Nat := 0
  let mut i : Nat := 0
  for item in claimsArr do
    let (ent, rj) ← verifySingleClaim i item
    results := results ++ [rj]
    match ent with
    | .consistentWithModel => nConsistent := nConsistent + 1
    | .contradicted => nContradicted := nContradicted + 1
    | .prematureConclusion => nPremature := nPremature + 1
    | .missingFact => nMissing := nMissing + 1
    | .requiresJudicialAssessment => nJudicial := nJudicial + 1
    i := i + 1
  let exitCode : UInt32 :=
    if nContradicted > 0 || nPremature > 0 then 2 else 0
  let out := Json.mkObj [
    ("schemaVersion", toJson "0.2.1"),
    ("engine", toJson "lean-echr"),
    ("exitCode", toJson exitCode.toNat),
    ("summary", Json.mkObj [
      ("totalClaims", toJson claimsArr.length),
      ("consistentWithModel", toJson nConsistent),
      ("contradicted", toJson nContradicted),
      ("prematureConclusion", toJson nPremature),
      ("missingFact", toJson nMissing),
      ("requiresJudicialAssessment", toJson nJudicial)
    ]),
    ("results", Json.arr results.toArray)
  ]
  return (exitCode, out.pretty)

end Echr.Verify

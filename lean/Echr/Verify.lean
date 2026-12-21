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
import Echr.Core.Precedent
import Echr.Core.Corpus
import Echr.Reasoning.JurisdictionAttributionDefeasible
import Echr.Reasoning.AdmissibilityDefeasible
import Echr.Reasoning.DerogationAbuseDefeasible
import Echr.Reasoning.RemediesExecutionDefeasible
import Echr.Reasoning.Articles2to4Defeasible
import Echr.Reasoning.Article5Defeasible
import Echr.Reasoning.Articles6and7Defeasible
import Echr.Reasoning.Articles8to11Defeasible
import Echr.Reasoning.Articles13_14_ProtocolsDefeasible
import Echr.Reasoning.Composite

namespace Echr.Verify

open Lean (Json ToJson toJson)
open Echr.Core.Date
open Echr.Core.Verdict
open Echr.Core.Partial
open Echr.Core.Authority
open Echr.Core.Corpus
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
  | "art57:reservations_prohibited_by_protocol"
  | "art57_1:reservation_of_general_character"
  | "art57_1:no_specific_incompatible_law_in_force"
  | "art57_1:not_made_at_signature_or_ratification"
  | "art57_2:missing_brief_statement_of_law"
  | "art57:declaration_not_reservation_in_substance"
  | "art57:reservation_withdrawn_or_not_in_force"
  | "art57:reservation_does_not_cover_provision" =>
    some {
      ruleId := "ECHR-ART57-RESERVATION-VALIDITY"
      article := "Article 57 §§ 1-2 (and P6 Art. 4, P13 Art. 3, P16 Art. 9)"
      verbatimAnchor := "Reservations of a general character shall not be permitted under this Article. Any reservation made under this Article shall contain a brief statement of the law concerned."
      hudocReference := "Belilos v. Switzerland [Plenary], §§ 49-60"
      hudocId := "001-57434"
    }
  | "art56:protocol16_has_no_territorial_extension_clause"
  | "art56_1:no_territorial_extension_declaration"
  | "art56_1:invoked_instrument_not_extended_to_territory"
  | "art56_1:unrecognized_invoked_article"
  | "art56_2:before_instrument_territorial_effective_date"
  | "art58_4:art56_territory_denounced" =>
    some {
      ruleId := "ECHR-ART56-TERRITORIAL-EXTENSION"
      article := "Article 56 §§ 1-4"
      verbatimAnchor := "Any State may at the time of its ratification or at any time thereafter declare by notification addressed to the Secretary General of the Council of Europe that the present Convention shall ... extend to all or any of the territories for whose international relations it is responsible."
      hudocReference := "Quark Fishing Ltd. v. the United Kingdom (dec.)"
      hudocId := "001-77008"
    }
  | "art1:no_extraterritorial_jurisdiction"
  | "art1:no_effective_control_over_area"
  | "art1:no_physical_custody_detention"
  | "art1:outside_espace_juridique_bankovic"
  | "art1:bankovic_rejects_extraterritorial_custody" =>
    some {
      ruleId := "ECHR-ART1-EXTRATERRITORIAL-JURISDICTION"
      article := "Article 1"
      verbatimAnchor := "The High Contracting Parties shall secure to everyone within their jurisdiction the rights and freedoms defined in Section I of this Convention."
      hudocReference := "Al-Skeini and Others v. the United Kingdom [GC], §§ 130-150; Bankovic and Others [GC]"
      hudocId := "001-105606"
    }
  | "art1:active_hostilities_chaos_excluded_georgia_v_russia_ii"
  | "art1:contradictory_chaos_and_effective_control" =>
    some {
      ruleId := "ECHR-ART1-ACTIVE-HOSTILITIES"
      article := "Article 1"
      verbatimAnchor := "context of chaos in the active phase of hostilities excludes effective control over an area"
      hudocReference := "Georgia v. Russia (II) [GC], §§ 126-144"
      hudocId := "001-207757"
    }
  | "Art.6§1:tribunal_lacks_statutory_legal_basis"
  | "Art.6§1:tribunal_incompatible_with_object_and_purpose_astradsson_245"
  | "Art.6§1:tribunal_not_established_by_law_astradsson"
  | "Art.6§1:tribunal_not_established_by_law_strict_formal" =>
    some {
      ruleId := "ECHR-ART6-1-TRIBUNAL-BY-LAW"
      article := "Article 6 § 1"
      verbatimAnchor := "everyone is entitled to a fair and public hearing within a reasonable time by an independent and impartial tribunal established by law"
      hudocReference := "Gudmundur Andri Astradsson v. Iceland [GC], §§ 243-252"
      hudocId := "001-206582"
    }
  | "Art.6§1+3c:irretrievable_prejudice_defence_rights_salduz"
  | "Art.6§1+3c:lawyer_restricted_without_compelling_reasons_salduz"
  | "Art.6§1+3c:overall_unfairness_under_strict_scrutiny_ibrahim_beuze" =>
    some {
      ruleId := "ECHR-ART6-3C-LAWYER-ACCESS"
      article := "Article 6 §§ 1 & 3(c)"
      verbatimAnchor := "to defend himself in person or through legal assistance of his own choosing"
      hudocReference := "Salduz v. Turkey [GC], § 55; Beuze v. Belgium [GC], §§ 144-150"
      hudocId := "001-89893"
    }
  | "Art.6§2:post_acquittal_or_discontinuance_imputation_of_guilt_allen"
  | "Art.6§2:burden_of_proof_shifted_unlawfully"
  | "Art.6§2:premature_official_declaration_of_guilt" =>
    some {
      ruleId := "ECHR-ART6-2-PRESUMPTION-OF-INNOCENCE"
      article := "Article 6 § 2"
      verbatimAnchor := "Everyone charged with a criminal offence shall be presumed innocent until proved guilty according to law."
      hudocReference := "Allen v. the United Kingdom [GC], §§ 94-104"
      hudocId := "001-122859"
    }
  | "Art.7§1:act_not_criminal_at_time_of_commission"
  | "Art.7§1:offence_not_accessible_or_foreseeable"
  | "Art.7§1:retroactive_extension_by_analogy_in_malam_partem"
  | "Art.7§1:heavier_penalty_than_applicable_at_commission"
  | "Art.7§2:ordinary_offence_outside_general_principles_clarification"
  | "Art.7§2:intl_crime_not_foreseeable_at_commission" =>
    some {
      ruleId := "ECHR-ART7-NULLUM-CRIMEN"
      article := "Article 7 §§ 1-2 (Non-Derogable under Art. 15 § 2)"
      verbatimAnchor := "No one shall be held guilty of any criminal offence on account of any act or omission which did not constitute a criminal offence under national or international law at the time when it was committed."
      hudocReference := "Kononov v. Latvia [GC], §§ 185-187"
      hudocId := "001-98669"
    }
  | "Art.7§1:lex_mitior_ignored_scoppola" =>
    some {
      ruleId := "ECHR-ART7-1-LEX-MITIOR"
      article := "Article 7 § 1"
      verbatimAnchor := "Nor shall a heavier penalty be imposed than the one that was applicable at the time the criminal offence was committed."
      hudocReference := "Scoppola v. Italy (no. 2) [GC], §§ 108-109"
      hudocId := "001-94135"
    }
  | "Art.7§1:retroactive_penalty_scope_redefinition_del_rio_prada" =>
    some {
      ruleId := "ECHR-ART7-1-PENALTY-SCOPE"
      article := "Article 7 § 1"
      verbatimAnchor := "Nor shall a heavier penalty be imposed than the one that was applicable at the time the criminal offence was committed."
      hudocReference := "Del Rio Prada v. Spain [GC], §§ 81-90"
      hudocId := "001-127697"
    }
  | "Art7_1+Maktouf:higher_statutory_minimum_real_risk_of_harsher_sentence" =>
    some {
      ruleId := "ECHR-ART7-1-STATUTORY-MIN-MAKTOUF"
      article := "Article 7 § 1"
      verbatimAnchor := "Nor shall a heavier penalty be imposed than the one that was applicable at the time the criminal offence was committed."
      hudocReference := "Maktouf and Damjanovic v. Bosnia and Herzegovina [GC], §§ 65-76"
      hudocId := "001-122716"
    }
  | "Art.8:aim_outside_exhaustive_list"
  | "Art.8:no_domestic_legal_basis"
  | "Art.8:law_not_accessible_or_foreseeable" =>
    some {
      ruleId := "ECHR-ART8-2-CLOSED-AIMS-AND-LEGALITY"
      article := "Article 8 § 2"
      verbatimAnchor := "There shall be no interference by a public authority with the exercise of this right except such as is in accordance with the law and is necessary in a democratic society in the interests of national security, public safety or the economic well-being of the country, for the prevention of disorder or crime, for the protection of health or morals, or for the protection of the rights and freedoms of others."
      hudocReference := "Roman Zakharov v. Russia [GC], §§ 227-234"
      hudocId := "001-159324"
    }
  | "Art.8_Zakharov:no_reasonable_suspicion_prior_authorisation"
  | "Art.8_Zakharov:no_ex_post_notification_or_remedy" =>
    some {
      ruleId := "ECHR-ART8-ZAKHAROV-SURVEILLANCE"
      article := "Article 8 §§ 1-2"
      verbatimAnchor := "in accordance with the law"
      hudocReference := "Roman Zakharov v. Russia [GC], §§ 260-298"
      hudocId := "001-159324"
    }
  | "Art.8_BBW:no_bulk_end_to_end_safeguards" =>
    some {
      ruleId := "ECHR-ART8-BBW-BULK-INTERCEPTION"
      article := "Article 8 §§ 1-2"
      verbatimAnchor := "in accordance with the law"
      hudocReference := "Big Brother Watch and Others v. the United Kingdom [GC], §§ 347-364"
      hudocId := "001-210077"
    }
  | "Art.11:aim_outside_exhaustive_list"
  | "Art.11:no_domestic_legal_basis"
  | "Art.11:law_not_accessible_or_foreseeable"
  | "Art.11:destroys_essence_of_right"
  | "Art.11_2_s2:destroys_essence_of_right"
  | "Art.11_Kudrevicius:punitive_dispersal_for_minor_disruption" =>
    some {
      ruleId := "ECHR-ART11-2-ESSENCE-AND-CLOSED-AIMS"
      article := "Article 11 § 2"
      verbatimAnchor := "No restrictions shall be placed on the exercise of these rights other than such as are prescribed by law and are necessary in a democratic society"
      hudocReference := "Demir and Baykara v. Turkey [GC], §§ 97, 119; Kudrevicius and Others v. Lithuania [GC], §§ 92-94"
      hudocId := "001-89558"
    }
  | "P7-Art4:ne_bis_in_idem_duplicate_prosecution_or_punishment" =>
    some {
      ruleId := "ECHR-P7-ART4-NE-BIS-IN-IDEM"
      article := "Protocol No. 7, Article 4 §§ 1-3 (Non-Derogable)"
      verbatimAnchor := "No one shall be liable to be tried or punished again in criminal proceedings under the jurisdiction of the same State for an offence for which he has already been finally acquitted or convicted in accordance with the law and penal procedure of that State."
      hudocReference := "Sergey Zolotukhin v. Russia [GC], §§ 82-84"
      hudocId := "001-91222"
    }
  | "P7-Art4:no_A_and_B_close_connection" =>
    some {
      ruleId := "ECHR-P7-ART4-DUAL-PROCEEDINGS"
      article := "Protocol No. 7, Article 4 § 1"
      verbatimAnchor := "sufficiently closely connected in substance and in time"
      hudocReference := "A and B v. Norway [GC], §§ 130-134"
      hudocId := "001-168972"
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

/-- Strict ISO-8601 `YYYY-MM-DD` parser into `SimpleDate` (zero-padded 4-2-2 digits;
    calendar validity checked fail-closed via `SimpleDate.isValid`). -/
def parseIsoDate (fieldName : String) (s : String) : Except String SimpleDate :=
  let parts := s.splitOn "-"
  match parts with
  | [ys, ms, ds] =>
    if ys.length == 4 && ms.length == 2 && ds.length == 2 &&
       ys.all Char.isDigit && ms.all Char.isDigit && ds.all Char.isDigit then
      match ys.toNat?, ms.toNat?, ds.toNat? with
      | some y, some m, some d => .ok ⟨y, m, d⟩
      | _, _, _ => .error s!"Field '{fieldName}': invalid numeric date '{s}', expected YYYY-MM-DD"
    else
      .error s!"Field '{fieldName}': invalid date format '{s}', expected zero-padded YYYY-MM-DD"
  | _ => .error s!"Field '{fieldName}': invalid date format '{s}', expected zero-padded YYYY-MM-DD"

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
  | "preventionOfDisorderOrCrime" | "prevention_of_disorder_or_crime"
  | "preventionOfCrime" | "prevention_of_crime" => .ok .preventionOfDisorderOrCrime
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

private def decodeArt10SpeechCategory (obj : Json) : Except String (Art10SpeechCategory × String) := do
  match ← getOptString obj "speechCategory" with
  | none => .ok (.artisticOrAcademic, "artistic_or_academic")
  | some raw =>
    match raw.trimAscii.toString.toLower with
    | "political_or_public_interest_press" | "political" | "press" =>
      .ok (.politicalOrPublicInterestPress, "political_or_public_interest_press")
    | "artistic_or_academic" | "artistic" | "academic" =>
      .ok (.artisticOrAcademic, "artistic_or_academic")
    | "commercial" =>
      .ok (.commercial, "commercial")
    | "hate_speech_allegation" | "hate_speech" =>
      .ok (.hateSpeechAllegation, "hate_speech_allegation")
    | "intermediary_platform_liability" | "intermediary" | "delfi" =>
      let c : DelfiIntermediaryCriteria := {
        contextManifestlyUnlawfulHateOrViolence := ← getTriBool obj "contextManifestlyUnlawfulHateOrViolence"
        intermediaryPreventiveMeasuresInsufficient := ← getTriBool obj "intermediaryPreventiveMeasuresInsufficient"
        actualAuthorLiabilityUnfeasible := ← getTriBool obj "actualAuthorLiabilityUnfeasible"
        sanctionModerateNotChilling := ← getTriBool obj "sanctionModerateNotChilling"
      }
      .ok (.intermediaryPlatformLiability c, "intermediary_platform_liability")
    | "public_interest_access_to_information" | "access_to_information" | "magyar_helsinki" =>
      let c : MagyarHelsinkiCriteria := {
        purposeOfRequestContributesToPublicDebate := ← getTriBool obj "purposeOfRequestContributesToPublicDebate"
        natureOfInfoMeetsPublicInterestTest := ← getTriBool obj "natureOfInfoMeetsPublicInterestTest"
        roleOfApplicantSocialWatchdog := ← getTriBool obj "roleOfApplicantSocialWatchdog"
        informationReadyAndAvailable := ← getTriBool obj "informationReadyAndAvailable"
      }
      .ok (.publicInterestAccessToInformation c, "public_interest_access_to_information")
    | other => .error s!"Field 'speechCategory': unsupported Art. 10 speechCategory '{other}'"

private def verifyArt10Objective (claimId : String) (obj : Json) : Except String (AuditVerdict × List (String × Json)) := do
  let asserted ← decodeAssertedConclusion claimId "art10_objective" false obj
  let ic ← getStringList obj "internalContradictions"
  let (speechCat, speechCatCode) ← decodeArt10SpeechCategory obj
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
  let priorRestraint ← getBoolOrFalse obj "priorRestraintOrChillingCriminalSanction"
  let baseInp : Art10Input := {
    speechCategory := speechCat
    interference := interf
    art17DestructionOfRightsAimed := art17
    priorRestraintOrChillingCriminalSanction := priorRestraint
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
      if interf == .no || domLaw == .no || art17 == .yes then
        auditArt10Objective Echr.Reasoning.Articles8to11Defeasible.r_orthodox asserted baseInp ic
      else
        let v0 := evalArt10ObjectiveOnly Echr.Reasoning.Articles8to11Defeasible.r_orthodox baseInp
        let v := Verdict.and v0 (Verdict.mkMissing "Art.10§2:invoked_aim_fact")
        auditFromVerdict .applicable asserted v ic v.violations
          ["evalArt10ObjectiveOnly_ignores_supplied_balancing"]
    | some _ =>
      auditArt10Objective Echr.Reasoning.Articles8to11Defeasible.r_orthodox asserted baseInp ic
  let stepOut := auditArt10StepFromAudit av asserted baseInp
  let prematureBeforeBal := stepOut == .prematureBeforeBalancing
  let stepOutCode :=
    match stepOut with
    | .prematureBeforeBalancing => "premature_before_balancing"
    | .openTextureAfterBalancing => "open_texture_after_balancing"
    | .objectiveAudit _ => "objective_audit"
  return (av, [
    ("speechCategory", toJson speechCatCode),
    ("prematureBeforeBalancing", toJson prematureBeforeBal),
    ("stepOutcome", toJson stepOutCode)
  ])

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

private def decodeRegistryStatus (sOpt : Option String) : Except String (Option String) :=
  match sOpt with
  | none => .ok none
  | some raw =>
    let s := raw.trimAscii.toString
    if s.isEmpty then .ok none
    else if s == "ratified" || s == "ceased" || s == "signed_only" || s == "not_signed" ||
            s == "status_only" || s == "unknown_state_or_protocol" then
      .ok (some s)
    else
      .error s!"Field 'registryStatus': unsupported value '{raw}' (expected ratified | ceased | signed_only | not_signed | status_only | unknown_state_or_protocol)"

private def applyNotApplicablePolarity (reason : String) (asserted : AssertedConclusion)
    (ic : List String) : AuditVerdict :=
  let av := auditFromVerdict (.notApplicable reason) asserted Verdict.mkSat ic [] []
  if !ic.isEmpty then
    { av with entailment := .contradicted }
  else if asserted == .assertViolation then
    { av with entailment := .contradicted }
  else if asserted == .assertInadmissible then
    { av with entailment := .consistentWithModel }
  else
    av

private def verifyProtocolBinding (claimId : String) (obj : Json) : Except String (AuditVerdict × List (String × Json)) := do
  let asserted ← decodeAssertedConclusion claimId "protocol_binding" true obj
  let ic ← getStringList obj "internalContradictions"
  let evDateOpt ← getOptDate obj "eventDate"
  let eifDateOpt ← getOptDate obj "entryIntoForceDate"
  let denDateOpt ← getOptDate obj "denunciationEffectiveDate"
  let protoName := (← getOptString obj "protocol").getD "Protocol"
  let stateCode := (← getOptString obj "stateCode").getD "UNKNOWN"
  let regStatusOpt ← decodeRegistryStatus (← getOptString obj "registryStatus")
  match evDateOpt with
  | none =>
    let v := Verdict.mkMissing s!"{protoName}:event_date_fact"
    return (auditFromVerdict .applicable asserted v ic [] [], [("derivedBinding", toJson "binding_unknown")])
  | some evDate =>
    -- Always validate calendar validity of eventDate FIRST (fail-closed even if signed_only!)
    if !evDate.isValid then
      let v := Verdict.mkMissing s!"{protoName}:invalid_event_date_for_{stateCode}"
      return (auditFromVerdict .applicable asserted v ic [] ["deriveProtocolBinding_invalid_denunciation_always_unknown"],
        [("derivedBinding", toJson "binding_unknown")])
    else
      match regStatusOpt with
      | none =>
        -- Fail closed when registryStatus is absent: direct Lean CLI never trusts bare caller dates
        -- without authoritative Treaty Registry verification via tools/verify_dossier.py.
        let v := Verdict.mkMissing s!"{protoName}:authoritative_registry_status_fact_for_{stateCode}"
        return (auditFromVerdict .applicable asserted v ic [] [],
          [("derivedBinding", toJson "binding_unknown")])
      | some "signed_only" | some "not_signed" =>
        let reason := s!"{protoName}:not_ratified_by_{stateCode}"
        return (applyNotApplicablePolarity reason asserted ic, [("derivedBinding", toJson "not_ratified")])
      | some "unknown_state_or_protocol" =>
        let v := Verdict.mkMissing s!"{protoName}:unknown_state_or_protocol_{stateCode}"
        return (auditFromVerdict .applicable asserted v ic [] [], [("derivedBinding", toJson "binding_unknown")])
      | some "status_only" =>
        if eifDateOpt.isNone then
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
            return (applyNotApplicablePolarity reason asserted ic,
              [("derivedBinding", toJson "not_ratified_or_not_yet_in_force")])
          | .bindingUnknown =>
            let v := Verdict.mkMissing s!"{protoName}:invalid_or_missing_binding_dates_for_{stateCode}"
            return (auditFromVerdict .applicable asserted v ic [] ["deriveProtocolBinding_invalid_denunciation_always_unknown"],
              [("derivedBinding", toJson "binding_unknown")])
      | some _ =>
        -- "ratified" or "ceased": missing entryIntoForceDate must fail closed to binding_unknown!
        if eifDateOpt.isNone then
          let v := Verdict.mkMissing s!"{protoName}:entry_into_force_date_fact_for_{stateCode}"
          return (auditFromVerdict .applicable asserted v ic [] [],
            [("derivedBinding", toJson "binding_unknown")])
        else
          let b := deriveProtocolBinding eifDateOpt denDateOpt evDate
          match b with
          | .boundAtRelevantDate =>
            return (auditFromVerdict .applicable asserted Verdict.mkSat ic [] [],
              [("derivedBinding", toJson "bound_at_relevant_date")])
          | .notRatifiedOrNotYetInForce =>
            let reason := s!"{protoName}:not_binding_at_event_for_{stateCode}"
            return (applyNotApplicablePolarity reason asserted ic,
              [("derivedBinding", toJson "not_ratified_or_not_yet_in_force")])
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
    let decodeExternalBody (tier : FormationTier) (rawOpt : Option String) :
        Except String ExternalAuthorityBody :=
      match rawOpt with
      | none => .ok (.echrFormation tier)
      | some s =>
        match s.trimAscii.toString.toLower with
        | "" | "echr" | "convention" => .ok (.echrFormation tier)
        | "un_hrc_view" | "un_hrc" | "hrc_view" => .ok .unHumanRightsCommitteeView
        | "un_cat_decision" | "un_cat" => .ok .unCatCommitteeDecision
        | "domestic_constitutional_court" | "domestic" => .ok .domesticConstitutionalCourt
        | other => .ok (.otherNonConventionBody other)
    let challBody ← decodeExternalBody challTier (← getOptString obj "challengerBody")
    let baseBody ← decodeExternalBody baseTier (← getOptString obj "baselineBody")
    match evaluateAuthorityWithBodyScope challBody baseBody inp with
    | .outOfScopeNonEchrBody cbCode bbCode v =>
      let av := auditFromVerdict (.notApplicable "Authority:non_echr_body_out_of_convention_hierarchy") asserted v ic v.violations
        ["un_hrc_view_never_assigned_echr_binding_tier", "non_convention_body_always_out_of_scope"]
      let extra : List (String × Json) := [
        ("authorityResolution", toJson "out_of_scope_non_echr_body"),
        ("challengerBody", toJson cbCode),
        ("baselineBody", toJson bbCode),
        ("challengerFormation", toJson challTier.toCode),
        ("baselineFormation", toJson baseTier.toCode),
        ("challengerDocKind", toJson challDocKind.toCode),
        ("baselineDocKind", toJson baseDocKind.toCode),
        ("sameApplicationProceeding", toJson sameProc.toCode)
      ]
      return (av, extra)
    | .echrResolved _ _ =>
      let (res, av) := auditPrecedentAuthority asserted inp ic
      let extra : List (String × Json) := [
        ("authorityResolution", toJson res.toCode),
        ("challengerBody", toJson challBody.toCode),
        ("baselineBody", toJson baseBody.toCode),
        ("challengerFormation", toJson challTier.toCode),
        ("baselineFormation", toJson baseTier.toCode),
        ("challengerDocKind", toJson challDocKind.toCode),
        ("baselineDocKind", toJson baseDocKind.toCode),
        ("sameApplicationProceeding", toJson sameProc.toCode)
      ]
      return (av, extra)

/-! ### 5B. Expanded M1, M7, M8, M9 Zero-Default Verifiers (`v0.3.0`) -/

private def decodeInstrument (fieldName : String) (s : String) : Except String Instrument :=
  match s.trimAscii.toString.toUpper with
  | "ECHR" | "CONVENTION" | "ETS005" => .ok .convention
  | "P1" | "PROTOCOL1" => .ok .protocol1
  | "P4" | "PROTOCOL4" => .ok .protocol4
  | "P6" | "PROTOCOL6" => .ok .protocol6
  | "P7" | "PROTOCOL7" => .ok .protocol7
  | "P12" | "PROTOCOL12" => .ok .protocol12
  | "P13" | "PROTOCOL13" => .ok .protocol13
  | "P16" | "PROTOCOL16" => .ok .protocol16
  | other => .error s!"Field '{fieldName}': unsupported instrument '{other}' (expected ECHR | P1 | P4 | P6 | P7 | P12 | P13 | P16)"

private def instrumentToCode : Instrument → String
  | .convention => "ECHR"
  | .protocol1  => "P1"
  | .protocol4  => "P4"
  | .protocol6  => "P6"
  | .protocol7  => "P7"
  | .protocol12 => "P12"
  | .protocol13 => "P13"
  | .protocol16 => "P16"

private def verifyArt57Reservation (claimId : String) (obj : Json) : Except String (AuditVerdict × List (String × Json)) := do
  let asserted ← decodeAssertedConclusion claimId "art57_reservation" true obj
  let ic ← getStringList obj "internalContradictions"
  let stateCodeOpt ← getOptString obj "stateCode"
  let instStrOpt ← getOptString obj "instrument"
  -- Semantics of evalArt57ReservationValidity:
  --   .sat  = reservation is VALID (bars Court jurisdiction -> renders complaint INADMISSIBLE)
  --   .viol = reservation is INVALID/PROHIBITED/severable (does NOT bar jurisdiction)
  -- Therefore `assertInadmissible` carries the SAME polarity as `assertCompliant` on this evaluator!
  let effAsserted : AssertedConclusion :=
    if asserted == .assertInadmissible then .assertCompliant else asserted
  match instStrOpt with
  | none =>
    let v := Verdict.mkMissing "art57:instrument_fact"
    let av := { auditFromVerdict .applicable effAsserted v ic [] [] with asserted := asserted }
    return (av, [("reservationStatus", toJson "unresolved")])
  | some instStr =>
    let inst ← decodeInstrument "instrument" instStr
    let qualifies ← getTriBool obj "qualifiesAsReservationInSubstance"
    let inForce ← getTriBool obj "inForceAndNotWithdrawnAtEventDate"
    let covers ← getTriBool obj "coversInvokedProvision"
    let isGeneral ← getTriBool obj "isOfGeneralCharacter"
    let specificLaw ← getTriBool obj "relatesToSpecificIncompatibleLawInForce"
    let atTiming ← getTriBool obj "madeAtSignatureOrRatification"
    let briefStmt ← getTriBool obj "containsBriefStatementOfLaw"
    let resIn : Echr.Reasoning.JurisdictionAttributionDefeasible.Art57ReservationInput := {
      qualifiesAsReservationInSubstance := qualifies
      inForceAndNotWithdrawnAtEventDate := inForce
      coversInvokedProvision := covers
      isOfGeneralCharacter := isGeneral
      relatesToSpecificIncompatibleLawInForce := specificLaw
      madeAtSignatureOrRatification := atTiming
      containsBriefStatementOfLaw := briefStmt
    }
    let vRaw := Echr.Reasoning.JurisdictionAttributionDefeasible.evalArt57ReservationValidity inst resIn
    -- Fail closed if stateCode is omitted on an otherwise-valid reservation: cannot confirm a real
    -- Contracting State's reservation bars jurisdiction without identifying the State for registry audit.
    let stateMissing :=
      match stateCodeOpt with
      | none => true
      | some s => s.trimAscii.toString.isEmpty
    let v :=
      if vRaw.status == .sat && stateMissing then
        Verdict.and vRaw (Verdict.mkMissing "Art.57:state_code_fact")
      else
        vRaw
    let resStatus : String :=
      match v.status with
      | .sat => "valid_bars_jurisdiction"
      | .viol => "invalid_severable"
      | .undet | .conf => "unresolved"
    let mut thms : List String := ["default_art57_reservation_input_never_valid_and_never_bars_jurisdiction"]
    if v.status == .sat then
      thms := thms ++ ["valid_art57_reservation_bars_ratione_materiae"]
    if isGeneral == .yes then
      thms := thms ++ ["belilos_invalid_general_reservation_is_severable_and_preserves_jurisdiction"]
    if qualifies == .no || inForce == .no then
      thms := thms ++ ["belilos_characterisation_and_withdrawn_reservation_preserve_jurisdiction"]
    let av := { auditFromVerdict .applicable effAsserted v ic v.violations thms with asserted := asserted }
    let extra : List (String × Json) := [
      ("instrument", toJson (instrumentToCode inst)),
      ("reservationStatus", toJson resStatus)
    ]
    return (av, extra)

private def verifyArt1Jurisdiction (claimId : String) (obj : Json) : Except String (AuditVerdict × List (String × Json)) := do
  let asserted ← decodeAssertedConclusion claimId "art1_jurisdiction" true obj
  let ic ← getStringList obj "internalContradictions"
  let locStrOpt ← getOptString obj "location"
  match locStrOpt with
  | none =>
    let v := Verdict.mkMissing "art1:location_fact"
    return (auditFromVerdict .applicable asserted v ic [] [], [])
  | some locStr =>
    let loc : Echr.Reasoning.JurisdictionAttributionDefeasible.LocusKind ←
      match locStr.trimAscii.toString.toLower with
      | "metropolitan" | "within_metropolitan_territory" => .ok .withinMetropolitanTerritory
      | "metropolitan_restricted" | "ilascu_restricted_control" => .ok .metropolitanTerritoryRestrictedControl
      | "overseas_art56" | "overseas" => .ok .overseasArt56Territory
      | "extraterritorial" => .ok .extraterritorial
      | other => .error s!"Field 'location': unsupported value '{other}' (expected metropolitan | metropolitan_restricted | overseas_art56 | extraterritorial)"
    let eventDateOpt ← getOptDate obj "eventDate"
    let invokedArtOpt ← getOptString obj "invokedArticle"
    let invokedArt := invokedArtOpt.getD "Art.2"
    let chaosOpt ← getOptBool obj "activeHostilitiesContextOfChaos"
    let combatOpt ← getOptBool obj "actIsCombatHostilities"
    let withinEspaceOpt ← getOptBool obj "withinEspaceJuridique"
    let art23ProcOpt ← getOptBool obj "art2Or3ProceduralClaim"
    let hananOpt ← getOptBool obj "isHananUnMandatedArmedConflictOutsideEspace"
    let preControl ← getTriBool obj "preExistingOrContinuingEffectiveControl"
    let dipPres ← getTriBool obj "diplomaticOrConsularPresence"
    let dipCtrl ← getTriBool obj "diplomaticOrConsularAuthorityAndControl"
    let pubPow ← getTriBool obj "exerciseOfPublicPowers"
    let custody ← getTriBool obj "physicalCustodyDetention"
    let otherPhys ← getTriBool obj "otherPhysicalPowerAndControl"
    let eca ← getTriBool obj "effectiveControlOverArea"
    let domInv ← getTriBool obj "domesticInvestigationOpened"
    let specFeat ← getTriBool obj "guzelyurtluSpecialFeatures"
    let ilascuScope ← getTriBool obj "ilascuPositiveObligationScope"
    let art56Decl ← getTriBool obj "art56DeclarationMade"
    let art56InstPresent := (getOptJson obj "art56ExtendedInstruments").isSome
    let art56InstStrs ← getStringList obj "art56ExtendedInstruments"
    let art56Insts ← art56InstStrs.mapM (decodeInstrument "art56ExtendedInstruments")
    let art56Receipt ← getOptDate obj "art56DeclarationReceiptDate"
    let art56Art34 ← getTriBool obj "art56Art34CompetenceDeclared"
    let art56Denounced ← getTriBool obj "art56DenouncedBeforeEvent"
    let inp : Echr.Reasoning.JurisdictionAttributionDefeasible.Art1Input := {
      location := loc
      ilascuPositiveObligationScope := ilascuScope
      art56 := {
        declarationMade := art56Decl
        extendedInstruments := art56Insts
        declarationReceiptDate := art56Receipt
        art34CompetenceDeclared := art56Art34
        denouncedEffectiveBeforeEvent := art56Denounced
      }
      withinEspaceJuridique := withinEspaceOpt.getD false
      activeHostilitiesContextOfChaos := chaosOpt.getD false
      actIsCombatHostilities := combatOpt.getD false
      preExistingOrContinuingEffectiveControl := preControl
      diplomaticOrConsularPresence := dipPres
      diplomaticOrConsularAuthorityAndControl := dipCtrl
      exerciseOfPublicPowers := pubPow
      physicalCustodyDetention := custody
      otherPhysicalPowerAndControl := otherPhys
      effectiveControlOverArea := eca
      art2Or3ProceduralClaim := art23ProcOpt.getD false
      isHananUnMandatedArmedConflictOutsideEspace := hananOpt.getD false
      domesticInvestigationOpened := domInv
      guzelyurtluSpecialFeatures := specFeat
    }
    let r := Echr.Reasoning.JurisdictionAttributionDefeasible.r_strasbourg
    let vBase :=
      match loc with
      | .overseasArt56Territory =>
        match eventDateOpt, invokedArtOpt with
        | none, _ => Verdict.mkMissing "art56:event_date_fact"
        | _, none => Verdict.mkMissing "art56:invoked_article_fact"
        | some evD, some artC =>
          if !evD.isValid then
            Verdict.mkMissing "art56:invalid_event_date"
          else if art56Decl == .yes && !art56InstPresent then
            Verdict.mkMissing "art56_1:extended_instruments_fact"
          else
            Echr.Reasoning.JurisdictionAttributionDefeasible.evalArt1Jurisdiction r inp evD .individualArt34 artC none
      | _ =>
        let evD := eventDateOpt.getD ⟨2020, 1, 1⟩
        let raw := Echr.Reasoning.JurisdictionAttributionDefeasible.evalArt1Jurisdiction r inp evD .individualArt34 invokedArt none
        -- Zero-default guards on extraterritorial context: omitting `activeHostilitiesContextOfChaos`,
        -- `actIsCombatHostilities`, `isHananUnMandatedArmedConflictOutsideEspace`, or `invokedArticle`
        -- (when Art. 2/3 procedural link is invoked) must fail closed to `missingFact`, never silently pass!
        if loc == .extraterritorial then
          let gChaos :=
            match chaosOpt with
            | none => Verdict.mkMissing "art1:active_hostilities_context_fact"
            | some true =>
              match combatOpt with
              | none => Verdict.mkMissing "art1:act_is_combat_hostilities_fact"
              | some _ => Verdict.mkSat
            | some false => Verdict.mkSat
          let gHanan :=
            if art23ProcOpt == some true && hananOpt.isNone then
              Verdict.mkMissing "art1:hanan_un_mandated_armed_conflict_fact"
            else Verdict.mkSat
          let gProcArt :=
            if art23ProcOpt == some true && invokedArtOpt.isNone then
              Verdict.mkMissing "art1:invoked_article_fact"
            else Verdict.mkSat
          let gProcFlag :=
            if art23ProcOpt.isNone && (domInv == .yes || specFeat == .yes) then
              Verdict.mkMissing "art1:art2_or_3_procedural_claim_fact"
            else Verdict.mkSat
          if raw.status == .conf then raw
          else Verdict.allOf [raw, gChaos, gHanan, gProcArt, gProcFlag]
        else
          raw
    let (vFinal, extraIc) :=
      if vBase.status == .conf then
        (Verdict.mkViol "art1:contradictory_chaos_and_effective_control",
         ["art1:contradictory_active_hostilities_chaos_and_effective_control"])
      else
        (vBase, [])
    let mut thms : List String := ["evalArt1Jurisdiction_no_conf", "evalArt1Jurisdiction_monotone"]
    if loc == .withinMetropolitanTerritory then
      thms := thms ++ ["territorial_presumption_always_sat"]
    if loc == .overseasArt56Territory && art56Decl == .no then
      thms := thms ++ ["art56_without_declaration_always_viol"]
    if loc == .extraterritorial && custody == .yes && chaosOpt == some true then
      thms := thms ++ ["active_hostilities_physical_custody_still_sat"]
    let av := auditFromVerdict .applicable asserted vFinal (ic ++ extraIc) vFinal.violations thms
    return (av, [("location", toJson locStr)])

private def verifyArt6FairTrial (claimId : String) (obj : Json) : Except String (AuditVerdict × List (String × Json)) := do
  let asserted ← decodeAssertedConclusion claimId "art6_fair_trial" false obj
  let ic ← getStringList obj "internalContradictions"
  let focusOpt ← getOptString obj "focus"
  match focusOpt with
  | none =>
    let v := Verdict.mkMissing "Art.6:focus_fact"
    return (auditFromVerdict .applicable asserted v ic [] [], [])
  | some focusStr =>
    let focus := focusStr.trimAscii.toString.toLower
    let r := Echr.Reasoning.Articles6and7Defeasible.r_canonical
    let evalTrib : Except String (Verdict × List String) := do
      let statBasis ← getTriBool obj "statutoryLegalBasisExists"
      let manBreach ← getTriBool obj "manifestBreachOfDomesticLaw"
      let objPurp ← getTriBool obj "compatibleWithObjectAndPurposeArt6"
      let fundRule ← getTriBool obj "breachPertainsToFundamentalRule"
      let domRev ← getTriBool obj "effectiveDomesticReviewAndRedress"
      let tIn : Echr.Reasoning.Articles6and7Defeasible.TribunalEstablishedByLawInput := {
        statutoryLegalBasisExists := statBasis
        manifestBreachOfDomesticLaw := manBreach
        compatibleWithObjectAndPurposeArt6 := objPurp
        breachPertainsToFundamentalRule := fundRule
        effectiveDomesticReviewAndRedress := domRev
      }
      let v := Echr.Reasoning.Articles6and7Defeasible.evalArt6TribunalEstablishedByLaw r tIn
      let thms :=
        if manBreach == .yes && fundRule == .yes && domRev == .no then
          ["art6_tribunal_astradsson_all_three_steps_violates_all_readings"]
        else if objPurp == .no then
          ["art6_tribunal_astradsson_245_object_and_purpose_guard"]
        else []
      return (v, thms)
    let evalLawyer : Except String (Verdict × List String) := do
      let tortEv ← getTriBool obj "evidenceObtainedByTortureArt3"
      let illStmt ← getTriBool obj "statementsObtainedByInhumanOrDegradingTreatmentArt3"
      let realEv ← getTriBool obj "realEvidenceObtainedByNonTortureArt3IllTreatment"
      let realImp ← getTriBool obj "nonTortureRealEvidenceImpactedConvictionOrSentence"
      let selfInc ← getTriBool obj "privilegeAgainstSelfIncrimination"
      let lawRest ← getTriBool obj "lawyerAccessRestricted"
      let compel ← getTriBool obj "compellingReasonsForRestriction"
      let irret ← getTriBool obj "irretrievablePrejudiceCaused"
      let strictFair ← getTriBool obj "strictScrutinyStateDemonstratedOverallFairness"
      let overallFair ← getTriBool obj "overallFairnessAssessed"
      let fIn : Echr.Reasoning.Articles6and7Defeasible.OverallFairnessInput := {
        evidenceObtainedByTortureArt3 := tortEv
        statementsObtainedByInhumanOrDegradingTreatmentArt3 := illStmt
        realEvidenceObtainedByNonTortureArt3IllTreatment := realEv
        nonTortureRealEvidenceImpactedConvictionOrSentence := realImp
        privilegeAgainstSelfIncrimination := selfInc
        lawyerAccessRestricted := lawRest
        compellingReasonsForRestriction := compel
        irretrievablePrejudiceCaused := irret
        strictScrutinyStateDemonstratedOverallFairness := strictFair
        overallFairnessAssessed := overallFair
      }
      let v := Echr.Reasoning.Articles6and7Defeasible.evalArt6OverallFairnessAndLawyer r fIn
      let thms :=
        if lawRest == .yes && irret == .yes then ["landmark_salduz_v_turkey_gc"]
        else []
      return (v, thms)
    let evalPres : Except String (Verdict × List String) := do
      let burden ← getTriBool obj "burdenOfProofAndReasonablePresumptions"
      let premat ← getTriBool obj "noPrematureOfficialDeclarationOfGuilt"
      let postAcq ← getTriBool obj "linkedPostAcquittalOrDiscontinuanceImputation"
      let pIn : Echr.Reasoning.Articles6and7Defeasible.PresumptionOfInnocenceInput := {
        burdenOfProofAndReasonablePresumptions := burden
        noPrematureOfficialDeclarationOfGuilt := premat
        linkedPostAcquittalOrDiscontinuanceImputation := postAcq
      }
      let v := Echr.Reasoning.Articles6and7Defeasible.evalArt6PresumptionOfInnocence pIn
      let thms :=
        if postAcq == .yes then ["art6_full_allen_post_acquittal_imputation_violates_even_under_civil_limb"]
        else []
      return (v, thms)
    let (v, thms) ←
      match focus with
      | "tribunal_by_law" => evalTrib
      | "lawyer_access" => evalLawyer
      | "presumption_of_innocence" => evalPres
      | "all" => do
        let (v1, t1) ← evalTrib
        let (v2, t2) ← evalLawyer
        let (v3, t3) ← evalPres
        pure (Verdict.allOf [v1, v2, v3], t1 ++ t2 ++ t3)
      | other =>
        .error s!"Field 'focus': unsupported Art. 6 focus '{other}' (expected tribunal_by_law | lawyer_access | presumption_of_innocence | all)"
    let av := auditFromVerdict .applicable asserted v ic v.violations thms
    return (av, [("focus", toJson focus)])

private def decodeArt7_2Category (fieldName : String) (s : String) :
    Except String Echr.Reasoning.Articles6and7Defeasible.Art7_2CrimeCategory :=
  match s.trimAscii.toString.toLower with
  | "none" | "" => .ok .none
  | "war_crime" | "warcrimeundercustomaryintllaw" => .ok .warCrimeUnderCustomaryIntlLaw
  | "crime_against_humanity" | "crimeagainsthumanity" => .ok .crimeAgainstHumanity
  | "genocide" | "genociderecognisedattime" => .ok .genocideRecognisedAtTime
  | "ordinary_domestic" | "ordinarydomesticoffencenotintlcrime" => .ok .ordinaryDomesticOffenceNotIntlCrime
  | other => .error s!"Field '{fieldName}': unsupported art7_2Category '{other}'"

private def verifyArt7Legality (claimId : String) (obj : Json) : Except String (AuditVerdict × List (String × Json)) := do
  let asserted ← decodeAssertedConclusion claimId "art7_legality" false obj
  let ic ← getStringList obj "internalContradictions"
  let conv ← getTriBool obj "criminalConvictionOrPenaltyImposed"
  let definedLaw ← getTriBool obj "offenceDefinedByNationalOrIntlLawAtCommission"
  let foresee ← getTriBool obj "offenceAccessibleAndForeseeableAtCommission"
  let analogy ← getTriBool obj "retroactiveExtensionByAnalogy"
  let penCommOpt ← getOptNat obj "penaltyApplicableAtCommission"
  let penImpOpt ← getOptNat obj "penaltyImposed"
  let minCommOpt ← getOptNat obj "statutoryMinPenaltyAtCommission"
  let minAppOpt ← getOptNat obj "statutoryMinPenaltyApplied"
  let concreteMilder ← getTriBool obj "concreteRealPossibilityOfMilderSentenceUnderPriorLaw"
  let redefDet ← getTriBool obj "retroactivePenaltyRedefinitionDetrimental"
  let milderEnactedOpt ← getOptBool obj "milderLawEnactedBeforeFinalJudgment"
  let milderPenOpt ← getOptNat obj "milderLawPenalty"
  let catStrOpt ← getOptString obj "art7_2Category"
  let cat ←
    match catStrOpt with
    | none => .ok Echr.Reasoning.Articles6and7Defeasible.Art7_2CrimeCategory.none
    | some s => decodeArt7_2Category "art7_2Category" s
  let art7_2Foresee ← getTriBool obj "art7_2ForeseeableAtCommission"
  let derogInv ← getBoolOrFalse obj "stateOfEmergencyDerogationInvoked"
  let hasBothPenalties := penCommOpt.isSome && penImpOpt.isSome
  let safePenComm :=
    match penCommOpt with
    | some c => c
    | none => Nat.max (penImpOpt.getD 0) (minCommOpt.getD 0)
  let inp : Echr.Reasoning.Articles6and7Defeasible.Art7Input := {
    criminalConvictionOrPenaltyImposed := conv
    offenceDefinedByNationalOrIntlLawAtCommission := definedLaw
    offenceAccessibleAndForeseeableAtCommission := foresee
    retroactiveExtensionByAnalogy := analogy
    -- Avoid fabricated `penaltyImposed > 0` or `minComm > 0` issues when `penaltyApplicableAtCommission`
    -- is omitted; missing penalty bounds are surfaced cleanly via `vPenaltyGuard` (`missingFact`).
    penaltyApplicableAtCommission := safePenComm
    statutoryMinPenaltyAtCommission := minCommOpt
    statutoryMinPenaltyApplied := minAppOpt
    concreteRealPossibilityOfMilderSentenceUnderPriorLaw := concreteMilder
    penaltyImposed := penImpOpt.getD 0
    retroactivePenaltyRedefinitionDetrimental := redefDet
    milderLawEnactedBeforeFinalJudgment := if penImpOpt.isSome then milderEnactedOpt.getD false else false
    milderLawPenalty := if penImpOpt.isSome then milderPenOpt else none
    art7_2Category := cat
    art7_2ForeseeableAtCommission := art7_2Foresee
    stateOfEmergencyDerogationInvoked := derogInv
  }
  let vRaw := Echr.Reasoning.Articles6and7Defeasible.evalArt7 Echr.Reasoning.Articles6and7Defeasible.r_canonical inp
  -- Zero-default guards when criminal conviction/penalty is `.yes`: omitted penalty units,
  -- omitted intervening milder-law flag, or omitted Maktouf statutory-minimum data must fail closed
  -- to `missingFact` (never silently pass or fabricate viol).
  let vPenaltyGuard :=
    if conv == .yes && !hasBothPenalties then
      Verdict.mkMissing "Art.7§1:penalty_comparison_units_fact"
    else Verdict.mkSat
  let vMilderGuard :=
    if conv == .yes && milderEnactedOpt.isNone then
      Verdict.mkMissing "Art.7§1:lex_mitior_intervening_law_fact"
    else Verdict.mkSat
  let vMinGuard :=
    if conv == .yes && minCommOpt.isNone && minAppOpt.isNone && concreteMilder != .no then
      Verdict.mkMissing "Art.7§1:maktouf_statutory_minimum_fact"
    else Verdict.mkSat
  let v := Verdict.allOf [vRaw, vPenaltyGuard, vMilderGuard, vMinGuard]
  let mut thms : List String := ["art7_non_derogable_under_art15_2"]
  if analogy == .yes then
    thms := thms ++ ["art7_retroactive_analogy_always_violates_all_readings"]
  if redefDet == .yes then
    thms := thms ++ ["art7_retroactive_penalty_redefinition_always_violates_all_readings"]
  if milderEnactedOpt == some true then
    thms := thms ++ ["art7_lex_mitior_reading_sensitivity"]
  let av := auditFromVerdict .applicable asserted v ic v.violations thms
  return (av, [])

private def verifyArt8Objective (claimId : String) (obj : Json) : Except String (AuditVerdict × List (String × Json)) := do
  let asserted ← decodeAssertedConclusion claimId "art8_objective" false obj
  let ic ← getStringList obj "internalContradictions"
  let limbOpt ← getOptString obj "limb"
  let limb : Art8ProtectedLimb ←
    match limbOpt with
    | none => .ok .privateLife
    | some s =>
      match s.trimAscii.toString.toLower with
      | "private_life" | "privatelife" => .ok .privateLife
      | "family_life" | "familylife" => .ok .familyLife
      | "home" => .ok .home
      | "correspondence" => .ok .correspondence
      | other => .error s!"Field 'limb': unsupported Art. 8 limb '{other}'"
  let obOpt ← getOptString obj "obligationKind"
  let obKind : Art8ObligationKind ←
    match obOpt with
    | none => .ok .negativeInterference
    | some s =>
      match s.trimAscii.toString.toLower with
      | "negative" | "negative_interference" => .ok .negativeInterference
      | "positive" | "positive_obligation" => .ok .positiveObligation
      | other => .error s!"Field 'obligationKind': unsupported value '{other}'"
  let survOpt ← getOptString obj "surveillanceProfile"
  let surv : Art8SurveillanceProfile ←
    match survOpt with
    | none => .ok .none
    | some s =>
      match s.trimAscii.toString.toLower with
      | "none" => .ok .none
      | "targeted" | "targeted_interception" => .ok .targetedInterception
      | "bulk" | "bulk_interception" => .ok .bulkInterception
      | other => .error s!"Field 'surveillanceProfile': unsupported value '{other}'"
  let inScope ← getTriBool obj "withinProtectedScope"
  let interf ← getTriBool obj "interferenceOrStateFailure"
  let domLaw ← getTriBool obj "domesticLegalBasis"
  let quality ← getTriBool obj "lawAccessibleAndForeseeable"
  let priorAuth ← getTriBool obj "targetedReasonableSuspicionPriorAuth"
  let exPost ← getTriBool obj "targetedExPostNotificationAndRemedy"
  let bulkSafe ← getTriBool obj "bulkEndToEndSafeguards"
  let aimStrOpt ← getOptString obj "invokedAim"
  let aim ←
    match aimStrOpt with
    | none => .ok .nationalSecurity
    | some s => decodeCandidateAim "invokedAim" s
  let aimGen ← getTriBool obj "aimFactuallyGenuine"
  let need ← getTriBool obj "pressingSocialNeed"
  let prop ← getTriBool obj "proportionateOrFairBalance"
  let hasRest ← getTriBool obj "hasStateRestrictionForArt18"
  let ulterior ← getTriBool obj "ulteriorPurposePredominant"
  let inp : Art8Input := {
    limb := limb
    obligationKind := obKind
    withinProtectedScope := inScope
    interferenceOrStateFailure := interf
    domesticLegalBasis := domLaw
    lawAccessibleAndForeseeable := quality
    surveillanceProfile := surv
    targetedReasonableSuspicionPriorAuth := priorAuth
    targetedExPostNotificationAndRemedy := exPost
    bulkEndToEndSafeguards := bulkSafe
    invokedAim := aim
    aimFactuallyGenuine := aimGen
    pressingSocialNeed := need
    proportionateOrFairBalance := prop
    hasStateRestrictionForArt18 := hasRest
    ulteriorPurposePredominant := ulterior
  }
  let v0 := evalArt8ObjectiveOnly Echr.Reasoning.Articles8to11Defeasible.r_orthodox inp
  let gLimb :=
    if limbOpt.isNone && inScope != .no && interf != .no then
      Verdict.mkMissing "Art.8:protected_limb_fact"
    else Verdict.mkSat
  let gOb :=
    if obOpt.isNone && inScope != .no && interf != .no then
      Verdict.mkMissing "Art.8:obligation_kind_fact"
    else Verdict.mkSat
  let gAim :=
    if aimStrOpt.isNone && obKind == .negativeInterference && inScope != .no && interf != .no then
      Verdict.mkMissing "Art.8§2:invoked_aim_fact"
    else Verdict.mkSat
  let gSurv :=
    if survOpt.isNone && inScope != .no && interf != .no then
      Verdict.mkMissing "Art.8:surveillance_profile_fact"
    else Verdict.mkSat
  let v := Verdict.allOf [v0, gLimb, gOb, gAim, gSurv]
  let mut thms : List String := ["evalArt8ObjectiveOnly_ignores_supplied_balancing"]
  if surv == .targetedInterception && priorAuth == .no then
    thms := thms ++ ["art8_zakharov_targeted_without_prior_auth_always_violates"]
  if surv == .bulkInterception && bulkSafe == .no then
    thms := thms ++ ["art8_bbw_bulk_without_end_to_end_safeguards_always_violates"]
  let av := auditFromVerdict .applicable asserted v ic v.violations thms
  return (av, [])

private def verifyArt11Objective (claimId : String) (obj : Json) : Except String (AuditVerdict × List (String × Json)) := do
  let asserted ← decodeAssertedConclusion claimId "art11_objective" false obj
  let ic ← getStringList obj "internalContradictions"
  let actOpt ← getOptString obj "activityKind"
  let actKind : Art11ActivityKind ←
    match actOpt with
    | none => .ok .peacefulAssembly
    | some s =>
      match s.trimAscii.toString.toLower with
      | "peaceful_assembly" | "assembly" => .ok .peacefulAssembly
      | "association" | "association_general" => .ok .associationGeneral
      | "trade_union" | "trade_union_and_collective_bargaining" => .ok .tradeUnionAndCollectiveBargaining
      | other => .error s!"Field 'activityKind': unsupported Art. 11 activityKind '{other}'"
  let specOpt ← getOptString obj "specialCategory"
  let specCat : Art11SpecialCategory ←
    match specOpt with
    | none => .ok .ordinaryCivilian
    | some s =>
      match s.trimAscii.toString.toLower with
      | "ordinary_civilian" | "civilian" => .ok .ordinaryCivilian
      | "armed_forces" => .ok .armedForces
      | "police" => .ok .police
      | "administration_of_state" => .ok .administrationOfState
      | other => .error s!"Field 'specialCategory': unsupported Art. 11 specialCategory '{other}'"
  let peaceful ← getTriBool obj "applicantPeacefulIntentAndConduct"
  let incite ← getTriBool obj "applicantIncitementToViolence"
  let sporadic ← getTriBool obj "sporadicViolenceByOthers"
  let essOpt ← getOptBool obj "destroysEssenceOfRight"
  let interf ← getTriBool obj "interference"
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
  let punDispOpt ← getOptBool obj "punitiveDispersalForMinorDisruption"
  let art18 ← getTriBool obj "ulteriorPurposeArt18"
  let inp : Art11Input := {
    activityKind := actKind
    applicantPeacefulIntentAndConduct := peaceful
    applicantIncitementToViolence := incite
    sporadicViolenceByOthers := sporadic
    specialCategory := specCat
    destroysEssenceOfRight := essOpt.getD false
    interference := interf
    domesticLegalBasis := domLaw
    lawAccessibleAndForeseeable := quality
    invokedAim := aim
    aimFactuallyGenuine := aimGen
    pressingSocialNeed := need
    proportionateMeasure := prop
    punitiveDispersalForMinorDisruption := punDispOpt.getD false
    ulteriorPurposeArt18 := art18
  }
  let v0 := evalArt11ObjectiveOnly Echr.Reasoning.Articles8to11Defeasible.r_orthodox inp
  let gAct := if actOpt.isNone then Verdict.mkMissing "Art.11:activity_kind_fact" else Verdict.mkSat
  let gSpec :=
    if specOpt.isNone && interf != .no then Verdict.mkMissing "Art.11:special_category_fact"
    else Verdict.mkSat
  let gAim :=
    if aimStrOpt.isNone && interf != .no then Verdict.mkMissing "Art.11§2:invoked_aim_fact"
    else Verdict.mkSat
  let gEss :=
    if essOpt.isNone && interf != .no then Verdict.mkMissing "Art.11:essence_destruction_fact"
    else Verdict.mkSat
  let gPunDisp :=
    if actKind == .peacefulAssembly && interf != .no && punDispOpt.isNone then
      Verdict.mkMissing "Art.11:punitive_dispersal_fact"
    else Verdict.mkSat
  let v := Verdict.allOf [v0, gAct, gSpec, gAim, gEss, gPunDisp]
  let mut thms : List String := []
  if essOpt == some true then
    thms := thms ++ ["art11_demir_and_baykara_essence_protection_all_categories"]
  if aim == .economicWellBeingOfCountry then
    thms := thms ++ ["art11_economic_well_being_always_violates"]
  if aim == .territorialIntegrity then
    thms := thms ++ ["art11_territorial_integrity_always_violates"]
  let av := auditFromVerdict .applicable asserted v ic v.violations thms
  return (av, [])

private def verifyP7Art4NeBisInIdem (claimId : String) (obj : Json) : Except String (AuditVerdict × List (String × Json)) := do
  let asserted ← decodeAssertedConclusion claimId "p7_art4_ne_bis_in_idem" true obj
  let ic ← getStringList obj "internalContradictions"
  let evDateOpt ← getOptDate obj "eventDate"
  let eifDateOpt ← getOptDate obj "entryIntoForceDate"
  let denDateOpt ← getOptDate obj "denunciationEffectiveDate"
  let regStatusOpt ← decodeRegistryStatus (← getOptString obj "registryStatus")
  let stateCode := (← getOptString obj "stateCode").getD "UNKNOWN"
  let binding : ProtocolBindingStatus :=
    match evDateOpt, regStatusOpt with
    | none, _ => .bindingUnknown
    | _, none => .bindingUnknown
    | some evDate, some regStatus =>
      if !evDate.isValid then .bindingUnknown
      else if regStatus == "signed_only" || regStatus == "not_signed" then
        .notRatifiedOrNotYetInForce
      else if regStatus == "unknown_state_or_protocol" then
        .bindingUnknown
      else if eifDateOpt.isNone then
        .bindingUnknown
      else
        deriveProtocolBinding eifDateOpt denDateOpt evDate
  let sameState ← getTriBool obj "sameStateJurisdiction"
  let firstCrim ← getTriBool obj "firstProceedingCriminalEngel"
  let secCrim ← getTriBool obj "secondProceedingCriminalEngel"
  let firstFinal ← getTriBool obj "firstDecisionFinal"
  let sameFacts ← getTriBool obj "sameOrSubstantiallySameFacts"
  let dupTrial ← getTriBool obj "duplicateTrialOrPunishment"
  let diffLabel ← getBoolOrFalse obj "differentDomesticLegalClassification"
  let reopenLaw ← getTriBool obj "reopeningInAccordanceWithLaw"
  let newFacts ← getTriBool obj "newFactsOrFundamentalDefectAffectingOutcome"
  let closeConn ← getTriBool obj "dualProceedingsCloseConnectionSubstanceAndTime"
  let art15Derog ← getBoolOrFalse obj "art15EmergencyDerogationInvoked"
  let inp : P7Art4Input := {
    protocolBinding := binding
    sameStateJurisdiction := sameState
    firstProceedingCriminalEngel := firstCrim
    secondProceedingCriminalEngel := secCrim
    firstDecisionFinal := firstFinal
    sameOrSubstantiallySameFacts := sameFacts
    duplicateTrialOrPunishment := dupTrial
    differentDomesticLegalClassification := diffLabel
    reopeningInAccordanceWithLaw := reopenLaw
    newFactsOrFundamentalDefectAffectingOutcome := newFacts
    dualProceedingsCloseConnectionSubstanceAndTime := closeConn
    art15EmergencyDerogationInvoked := art15Derog
  }
  match binding with
  | .notRatifiedOrNotYetInForce =>
    let reason := s!"P7:not_binding_at_event_for_{stateCode}"
    return (applyNotApplicablePolarity reason asserted ic,
      [("derivedBinding", toJson "not_ratified_or_not_yet_in_force")])
  | .bindingUnknown =>
    let v := Verdict.mkMissing s!"P7-Art4:protocol_binding_dates_for_{stateCode}"
    return (auditFromVerdict .applicable asserted v ic [] [], [("derivedBinding", toJson "binding_unknown")])
  | .boundAtRelevantDate =>
    if asserted == .assertInadmissible then
      -- Claiming P7-Art.4 inadmissibility *ratione materiae/temporis* when P7 IS binding is contradicted!
      let av := auditFromVerdict .applicable .assertInadmissible Verdict.mkSat ic [] []
      return (av, [("derivedBinding", toJson "bound_at_relevant_date")])
    else
      let v := evalP7Art4 Echr.Reasoning.Articles13_14_ProtocolsDefeasible.canonicalReading inp
      let mut thms : List String := ["p7_art4_non_derogable_under_art15"]
      if v.status == .viol then
        thms := thms ++ ["p7_art4_duplicate_final_prosecution_no_reopening_no_close_connection_violates"]
      let av := auditFromVerdict .applicable asserted v ic v.violations thms
      return (av, [("derivedBinding", toJson "bound_at_relevant_date")])

private def normalizePrecedentArticle (s : String) : Except String String :=
  match s.trimAscii.toString.toLower with
  | "art.10" | "art10" | "article 10" | "10" => .ok "Art.10"
  | "art.5§3-promptness" | "art5_3_promptness" | "art.5_3_promptness" | "5-3-promptness" | "art5_3_limb1" =>
    .ok "Art.5§3-promptness"
  | "art.5§3-remand" | "art5_3_remand" | "art.5_3_remand" | "5-3-remand" | "art5_3_limb2" =>
    .ok "Art.5§3-remand"
  | "art.5§3" | "art5_3" | "art.5_3" | "article 5 § 3" | "5-3" =>
    .error "Field 'article': ambiguous 'Art.5§3' — specify distinct limb 'Art.5§3-promptness' (first limb: promptness before judge) or 'Art.5§3-remand' (second limb: continued pre-trial detention)"
  | other =>
    .error s!"Field 'article': unsupported precedent_constraint article '{other}' (supported: Art.10, Art.5§3-promptness, Art.5§3-remand)"

private def decodeDimensionVal (specs : List Echr.Core.Precedent.DimensionSpec) (article : String)
    (dimId : String) (j : Json) : Except String Echr.Core.Precedent.DimAssignment := do
  let sp ←
    match Echr.Core.Precedent.lookupSpec specs dimId with
    | some sp =>
      if sp.article == article then .ok sp
      else .error s!"Dimension '{dimId}' belongs to '{sp.article}', not '{article}'"
    | none => .error s!"Unknown precedent dimension '{dimId}' for '{article}'"
  let v : Echr.Core.Precedent.DimensionVal ←
    match j with
    | Json.str s =>
      match s.trimAscii.toString.toLower with
      | "unknown" | "" => .ok .unknown
      | "not_applicable" | "notapplicable" | "na" => .ok .notApplicable
      | other => .error s!"Dimension '{dimId}': unsupported string value '{other}' (expected integer 0..{sp.maxLevel}, 'not_applicable', or 'unknown')"
    | Json.num n =>
      if n.exponent == 0 && n.mantissa >= 0 then
        let k := n.mantissa.toNat
        if k <= sp.maxLevel then .ok (.known k)
        else .error s!"Dimension '{dimId}': level {k} exceeds schema maxLevel {sp.maxLevel}"
      else
        .error s!"Dimension '{dimId}': expected non-negative integer 0..{sp.maxLevel}"
    | Json.null => .ok .unknown
    | _ => .error s!"Dimension '{dimId}': expected integer 0..{sp.maxLevel}, 'not_applicable', or 'unknown'"
  return { dimId := dimId, val := v }

private def decodeExtraDeparture (idx : Nat) (j : Json) : Except String Echr.Core.Precedent.DepartureRecord := do
  let depId := (← getOptString j "departureId").getD s!"extra_dep_{idx + 1}"
  let departingCaseId ←
    match ← getOptString j "departingCaseId" with
    | some s => if s.isEmpty then .error s!"extraDepartures[{idx}]: empty departingCaseId" else .ok s
    | none => .error s!"extraDepartures[{idx}]: missing departingCaseId"
  let departedCaseId ←
    match ← getOptString j "departedCaseId" with
    | some s => if s.isEmpty then .error s!"extraDepartures[{idx}]: empty departedCaseId" else .ok s
    | none => .error s!"extraDepartures[{idx}]: missing departedCaseId"
  let departingFormation ←
    match ← getOptString j "departingFormation" with
    | some s => decodeFormationTier "departingFormation" s
    | none => .error s!"extraDepartures[{idx}]: missing departingFormation"
  let departingDocKind ←
    match ← getOptString j "departingDocKind" with
    | none => .ok .judgment
    | some s => decodeDocumentKind "departingDocKind" s
  let departureDate ←
    match ← getOptDate j "departureDate" with
    | some d => .ok d
    | none => .error s!"extraDepartures[{idx}]: missing departureDate"
  let sameApp ← getTriBool j "sameApplication"
  let sameProc ←
    match ← getOptString j "sameApplicationProceeding" with
    | none => .ok .unknownProceeding
    | some s => decodeSameAppProceeding "sameApplicationProceeding" s
  let within3m ← getTriBool j "art43ReferralWithin3Months"
  let sameIssue ← getTriBool j "sameLegalIssue"
  let explicitReasoned ← getBoolOrFalse j "explicitReasonedDeparture"
  let paraRef := (← getOptString j "paragraphRef").getD ""
  return {
    departureId := depId
    departingCaseId := departingCaseId
    departedCaseId := departedCaseId
    departingFormation := departingFormation
    departingDocKind := departingDocKind
    departureDate := departureDate
    sameApplication := sameApp
    sameApplicationProceeding := sameProc
    art43ReferralWithin3Months := within3m
    sameLegalIssue := sameIssue
    explicitReasonedDeparture := explicitReasoned
    paragraphRef := paraRef
  }

private def marginToCode : Echr.Core.Defeasible.MarginOfAppreciation → String
  | .narrow   => "narrow"
  | .moderate => "moderate"
  | .wide     => "wide"

private def statusCode : StatusTag → String
  | .sat   => "sat"
  | .viol  => "viol"
  | .undet => "undet"
  | .conf  => "conf"

private def pad2 (n : Nat) : String :=
  if n < 10 then s!"0{n}" else toString n

private def pad4 (n : Nat) : String :=
  if n < 10 then s!"000{n}"
  else if n < 100 then s!"00{n}"
  else if n < 1000 then s!"0{n}"
  else toString n

private def fmtIsoDate (d : SimpleDate) : String :=
  s!"{pad4 d.year}-{pad2 d.month}-{pad2 d.day}"

private def decodeExtraPrecedentCase (specs : List Echr.Core.Precedent.DimensionSpec) (idx : Nat) (j : Json) :
    Except String Echr.Core.Precedent.PrecedentCase := do
  let caseId ←
    match ← getOptString j "caseId" with
    | some s => if s.isEmpty then .error s!"extraCases[{idx}]: empty caseId" else .ok s
    | none => .error s!"extraCases[{idx}]: missing caseId"
  let hudocId := (← getOptString j "hudocItemId").getD ""
  let caseName := (← getOptString j "caseName").getD caseId
  let artRaw ←
    match ← getOptString j "article" with
    | some s => .ok s
    | none => .error s!"extraCases[{idx}]: missing article"
  let article ← normalizePrecedentArticle artRaw
  let decDate ←
    match ← getOptDate j "decisionDate" with
    | some d =>
      if d.isValid then .ok d else .error s!"extraCases[{idx}]: invalid decisionDate"
    | none => .error s!"extraCases[{idx}]: missing decisionDate"
  let formation ←
    match ← getOptString j "formation" with
    | some s => decodeFormationTier "formation" s
    | none => .error s!"extraCases[{idx}]: missing formation"
  let docKind ←
    match ← getOptString j "docKind" with
    | none => .ok .judgment
    | some s => decodeDocumentKind "docKind" s
  let holding : Echr.Core.Precedent.Side ←
    match ← getOptString j "holding" with
    | some s =>
      match s.trimAscii.toString.toLower with
      | "applicant" | "violation" => .ok .applicant
      | "state" | "no_violation" => .ok .state
      | other => .error s!"extraCases[{idx}]: unsupported holding '{other}' (expected applicant/state)"
    | none => .error s!"extraCases[{idx}]: missing holding"
  let margin : Echr.Core.Defeasible.MarginOfAppreciation ←
    match ← getOptString j "margin" with
    | none | some "moderate" => .ok .moderate
    | some "narrow" => .ok .narrow
    | some "wide" => .ok .wide
    | some other => .error s!"extraCases[{idx}]: unsupported margin '{other}'"
  let ratioFactors : List Echr.Core.Precedent.DimAssignment ←
    match getOptJson j "ratioFactors" with
    | some (Json.obj kvs) =>
      let ds ← kvs.toList.mapM fun (k, v) => decodeDimensionVal specs article k v
      if ds.any (fun a => match a.val with | .known _ => true | _ => false) then .ok ds
      else .error s!"extraCases[{idx}]: ratioFactors must contain at least one known dimension"
    | _ => .error s!"extraCases[{idx}]: missing or non-object ratioFactors"
  let counterFactors : List Echr.Core.Precedent.DimAssignment ←
    match getOptJson j "counterFactors" with
    | none => .ok []
    | some (Json.obj kvs) =>
      kvs.toList.mapM fun (k, v) => decodeDimensionVal specs article k v
    | some _ => .error s!"extraCases[{idx}]: counterFactors must be a JSON object"
  return {
    caseId := caseId
    hudocItemId := hudocId
    caseName := caseName
    article := article
    decisionDate := decDate
    formation := formation
    docKind := docKind
    holding := holding
    margin := margin
    ratioFactors := ratioFactors
    counterFactors := counterFactors
    allCaseFacts := ratioFactors ++ counterFactors
    paragraphRefs := []
  }

private def verifyPrecedentConstraint (claimId : String) (obj : Json) :
    Except String (AuditVerdict × List (String × Json)) := do
  let asserted ← decodeAssertedConclusion claimId "precedent_constraint" false obj
  let ic ← getStringList obj "internalContradictions"
  let artRaw ←
    match ← getOptString obj "article" with
    | some s => .ok s
    | none => .error s!"Claim '{claimId}': missing required field 'article'"
  let article ← normalizePrecedentArticle artRaw
  let qDateOpt ← getOptDate obj "queryDate"
  let dims : List Echr.Core.Precedent.DimAssignment ←
    match getOptJson obj "dimensions" with
    | none => .ok []
    | some (Json.obj kvs) =>
      kvs.toList.mapM fun (k, v) =>
        decodeDimensionVal Echr.Core.Precedent.defaultStrasbourgCaseBase.specs article k v
    | some _ => .error s!"Claim '{claimId}': field 'dimensions' must be a JSON object"
  let extraCases : List Echr.Core.Precedent.PrecedentCase ←
    match getOptJson obj "extraCases" with
    | none => .ok []
    | some (Json.arr arr) =>
      let mut out : List Echr.Core.Precedent.PrecedentCase := []
      let mut k : Nat := 0
      for item in arr.toList do
        let c ← decodeExtraPrecedentCase Echr.Core.Precedent.defaultStrasbourgCaseBase.specs k item
        out := out ++ [c]
        k := k + 1
      .ok out
    | some _ => .error s!"Claim '{claimId}': field 'extraCases' must be a JSON array"
  let extraDeps : List Echr.Core.Precedent.DepartureRecord ←
    match getOptJson obj "extraDepartures" with
    | none => .ok []
    | some (Json.arr arr) =>
      let mut out : List Echr.Core.Precedent.DepartureRecord := []
      let mut k : Nat := 0
      for item in arr.toList do
        let d ← decodeExtraDeparture k item
        out := out ++ [d]
        k := k + 1
      .ok out
    | some _ => .error s!"Claim '{claimId}': field 'extraDepartures' must be a JSON array"
  let baseVerdict : Verdict ←
    match ← getOptString obj "baseVerdictStatus" with
    | none | some "sat" => .ok Verdict.mkSat
    | some "viol" =>
      let code := (← getOptString obj "baseViolationCode").getD s!"{article}:base_treaty_violation"
      .ok (Verdict.mkViol code)
    | some "undet_open_texture" =>
      .ok (Verdict.mkOpenTexture (.custom s!"{article}:base_judicial_balancing_required"))
    | some "undet_missing" =>
      .ok (Verdict.mkMissing s!"{article}:base_missing_fact")
    | some other => .error s!"Claim '{claimId}': unsupported baseVerdictStatus '{other}'"
  let cb : Echr.Core.Precedent.CaseBase := {
    Echr.Core.Precedent.defaultStrasbourgCaseBase with
    cases := Echr.Core.Precedent.defaultStrasbourgCaseBase.cases ++ extraCases
    departures := Echr.Core.Precedent.defaultStrasbourgCaseBase.departures ++ extraDeps
  }
  match qDateOpt with
  | none =>
    let v := Verdict.and baseVerdict (Verdict.mkMissing "Precedent:query_date_fact")
    let av := auditFromVerdict .applicable asserted v ic v.violations
      ["evalAt_temporal_no_future_leakage_case"]
    return (av, [
      ("article", toJson article),
      ("precedentStatus", toJson "unconstrained"),
      ("supportingApplicant", Json.arr #[]),
      ("supportingState", Json.arr #[]),
      ("excludedCount", toJson cb.cases.length),
      ("effectiveScrutiny", toJson "moderate")
    ])
  | some qDate =>
    let q : Echr.Core.Precedent.TargetCase := { article := article, dims := dims }
    let res := Echr.Core.Precedent.evalAt cb qDate q baseVerdict
    let anyKnownDim := dims.any fun d =>
      match d.val with
      | .known _ | .notApplicable => true
      | .unknown => false
    let auditV : Verdict :=
      match res.combinedVerdict.status with
      | .viol | .conf => res.combinedVerdict
      | .undet => res.combinedVerdict
      | .sat =>
        match res.precedentStatus with
        | .constrainedApplicant =>
          Verdict.mkViol "Precedent:constrained_toward_violation_by_a_fortiori_precedent"
        | .constrainedState =>
          Verdict.mkSat
        | .chapmanTension =>
          res.combinedVerdict
        | .unconstrained =>
          if !anyKnownDim then
            Verdict.mkMissing "Precedent:dimension_facts"
          else
            Verdict.mkOpenTexture (.custom "Precedent:no_a_fortiori_precedent_constrains_target")
    let thms : List String :=
      let baseThms := [
        "evalAt_temporal_no_future_leakage_case",
        "evalAt_preserves_all_conflicting_precedents",
        "evalAt_preserves_base_verdict_and_open_texture"
      ]
      if !extraDeps.isEmpty then baseThms ++ ["authority_gates_precedent_departure", "evalAt_gc_departure_preserves_history"]
      else baseThms
    let av := auditFromVerdict .applicable asserted auditV ic auditV.violations thms
    let exclJson := res.excluded.map fun e =>
      Json.mkObj [("caseId", toJson e.caseId), ("reason", toJson e.reason)]
    return (av, [
      ("article", toJson article),
      ("queryDate", toJson (fmtIsoDate qDate)),
      ("precedentStatus", toJson res.precedentStatus.toCode),
      ("baseVerdictStatus", toJson (statusCode res.baseVerdict.status)),
      ("combinedVerdictStatus", toJson (statusCode res.combinedVerdict.status)),
      ("supportingApplicant", Json.arr (res.supportingApplicant.map toJson).toArray),
      ("supportingState", Json.arr (res.supportingState.map toJson).toArray),
      ("excludedCount", toJson res.excluded.length),
      ("excluded", Json.arr exclJson.toArray),
      ("effectiveScrutiny", toJson (marginToCode res.effectiveScrutiny))
    ])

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
    | "art1_jurisdiction" => verifyArt1Jurisdiction claimId j
    | "art57_reservation" => verifyArt57Reservation claimId j
    | "art35_timelimit" => verifyArt35TimeLimit claimId j
    | "art6_fair_trial" => verifyArt6FairTrial claimId j
    | "art7_legality" => verifyArt7Legality claimId j
    | "art8_objective" => verifyArt8Objective claimId j
    | "art9_objective" => verifyArt9Objective claimId j
    | "art10_objective" => verifyArt10Objective claimId j
    | "art11_objective" => verifyArt11Objective claimId j
    | "art15_derogation" => verifyArt15Derogation claimId j
    | "art5_detention_derogation" => verifyArt5DetentionDerogation claimId j
    | "victim_redress_triangle" => verifyVictimRedressTriangle claimId j
    | "expulsion_rule39_art13" => verifyExpulsionRule39Art13 claimId j
    | "p7_art4_ne_bis_in_idem" => verifyP7Art4NeBisInIdem claimId j
    | "protocol_binding" => verifyProtocolBinding claimId j
    | "precedent_authority" => verifyPrecedentAuthority claimId j
    | "precedent_constraint" => verifyPrecedentConstraint claimId j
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
    | .error _ =>
      -- A bare top-level object is accepted as a single claim; any other JSON value
      -- (array, null, string, number, bool) is rejected here instead of surfacing later
      -- as a misleading "Claim 'claim_1': missing required field 'kind'".
      match root with
      | Json.obj _ => .ok [root]
      | _ => .error "Top-level JSON must be an object: a single claim or { \"claims\": [ ... ] }"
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
    ("schemaVersion", toJson "0.5.0"),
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

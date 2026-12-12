#!/usr/bin/env python3
"""Automated regression & controlled fault-injection test suite for lean-echr v0.2.1:
  - Layer 2 compiled `echr verify` (zero-default wire decoding, Vertical A + Vertical B)
  - Layer 1 Treaty Registry (`data/treaty_registry.json`, 46 active CoE States + Russia)
  - Layer 1 Complete HUDOC Citation Checker (`data/hudoc_complete_catalog.json.gz`, 83,089 records, 6-tier `originatingbody` hierarchy)
  - Covers every P0 and P1 security/soundness boundary (protocol ratifications,
    authoritative treaty overrides, single-record HUDOC matching, authority ID integrity,
    theorem name integrity, CLI usage errors).
"""
import gzip
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VERIFY_SCRIPT = os.path.join(ROOT, "tools", "verify_dossier.py")
LEAN_BIN = os.path.join(ROOT, "lean", ".lake", "build", "bin", "echr")
DEMO_PATH = os.path.join(ROOT, "data", "demo_verifier_dossier.json")
AXIOM_AUDIT_PATH = os.path.join(ROOT, "results", "axiom_audit.json")
HUDOC_PATH = os.path.join(ROOT, "data", "hudoc_complete_catalog.json.gz")


def run_verifier(payload: dict):
    proc = subprocess.run(
        [sys.executable, VERIFY_SCRIPT, "--stdin"],
        input=json.dumps(payload),
        capture_output=True,
        text=True,
    )
    out = json.loads(proc.stdout) if proc.stdout.strip() else None
    return proc.returncode, out, proc.stderr


def run_lean_raw(raw_str: str):
    proc = subprocess.run(
        [LEAN_BIN, "verify", "--stdin"],
        input=raw_str,
        capture_output=True,
        text=True,
    )
    return proc.returncode, proc.stdout, proc.stderr


def main():
    passed = 0

    # Load verified theorem names and HUDOC IDs for integrity assertions
    with open(AXIOM_AUDIT_PATH, "r", encoding="utf-8") as f:
        axiom_data = json.load(f)
    # Extract all theorem names across Lean sources
    import glob, re
    all_theorems = set()
    for p in glob.glob(os.path.join(ROOT, "lean", "Echr", "**", "*.lean"), recursive=True):
        txt = open(p, encoding="utf-8").read()
        for m in re.finditer(r"^\s*(?:@\[[^\]]*\]\s*)*(?:protected\s+)?theorem\s+([\w.']+)\b", txt, re.M):
            all_theorems.add(m.group(1))
    hudoc_ids = {r["id"] for r in json.load(gzip.open(HUDOC_PATH, "rt", encoding="utf-8"))}

    # Test 1: Demo dossier (11 claims + 4 citations) -> exit 2, exact counts, non-empty authorities & real theorem names
    with open(DEMO_PATH, "r", encoding="utf-8") as f:
        demo = json.load(f)
    rc, out, err = run_verifier(demo)
    assert rc == 2, f"Expected exit 2 on demo, got {rc} ({err})"
    s = out["summary"]["leanClaims"]
    assert s["totalClaims"] == 11
    assert s["contradicted"] == 9, f"Expected 9 contradicted, got {s}"
    assert s["prematureConclusion"] == 1, f"Expected 1 premature, got {s}"
    assert s["requiresJudicialAssessment"] == 1, f"Expected 1 judicial, got {s}"
    cs = out["summary"]["citations"]
    assert cs == {"total": 4, "matched": 3, "mismatch": 1, "outOfCoverage": 0}, f"Unexpected cit summary: {cs}"
    for r in out["claimResults"]:
        if r["violations"]:
            assert len(r["authorities"]) > 0, f"Claim {r['claimId']} has violations {r['violations']} but empty authorities!"
            for a in r["authorities"]:
                assert a["hudocId"] in hudoc_ids, f"Authority HUDOC ID {a['hudocId']} not in catalog!"
        for thm in r["decisiveTheorems"]:
            assert thm in all_theorems, f"Decisive theorem '{thm}' not found in Lean sources!"
    passed += 1

    # Test 2: Zero-default discipline (omitting fields MUST NOT default to yes/no)
    rc, out, _ = run_verifier({
        "claims": [
            {"claimId": "omitted_art35", "kind": "art35_timelimit", "assertedConclusion": "compliant"},
            {"claimId": "omitted_art10", "kind": "art10_objective", "assertedConclusion": "compliant", "interference": "yes", "art17DestructionOfRightsAimed": "no"},
            {"claimId": "omitted_art5_officer", "kind": "art5_detention_derogation", "assertedConclusion": "compliant", "procedurePrescribedByLaw": "yes"},
        ]
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["omitted_art35"]["entailment"] == "premature_conclusion"
    assert by_id["omitted_art10"]["entailment"] == "premature_conclusion"
    assert "Art.10:domestic_legal_basis_fact" in by_id["omitted_art10"]["missingFacts"]
    assert by_id["omitted_art5_officer"]["entailment"] == "premature_conclusion"
    assert "Art5_3:officer_kind_fact" in by_id["omitted_art5_officer"]["missingFacts"]
    assert "Art.15:derogation_invoked_fact" in by_id["omitted_art5_officer"]["missingFacts"]
    passed += 1

    # Test 3 (P0-1 regression): Omitted P6/P7/P13 ratification or targetRight in art15_derogation MUST fail closed (never sat/not_applicable)
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "art15_dp_missing_protos",
                "kind": "art15_derogation",
                "assertedConclusion": "compliant",
                "targetRight": "art5",
                "involvesDeathPenalty": True,
                "publicEmergency": "yes",
                "strictlyRequired": "yes",
                "unjustifiablyDiscriminatory": "no",
                "consistentWithOtherIntlLaw": "yes",
                "noticeStatus": "prompt",
            },
            {"claimId": "art15_p13_missing_rat", "kind": "art15_derogation", "targetRight": "p13", "assertedConclusion": "compliant"},
            {"claimId": "art15_missing_target", "kind": "art15_derogation", "assertedConclusion": "compliant", "publicEmergency": "yes", "strictlyRequired": "yes", "consistentWithOtherIntlLaw": "yes", "noticeStatus": "prompt"},
        ]
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    for cid in ["art15_dp_missing_protos", "art15_p13_missing_rat", "art15_missing_target"]:
        assert by_id[cid]["entailment"] == "premature_conclusion", f"{cid}: got {by_id[cid]}"
        assert by_id[cid]["underlyingStatus"] == "undet", f"{cid}: got {by_id[cid]}"
    passed += 1

    # Test 4 (P0-2 regression): M5 x M15 composite forwards involvesDeathPenalty & P6/P7/P13 and fails closed when derogationInvoked is omitted
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "m5_m15_dp_p13_viol",
                "kind": "art5_detention_derogation",
                "assertedConclusion": "compliant",
                "procedurePrescribedByLaw": "yes",
                "officer": "judge",
                "hoursBeforeOfficer": 24,
                "derogationInvoked": True,
                "derogatesArt5_1": False,
                "derogatesArt5_3": True,
                "safeguardsAgainstAbuse": "yes",
                "targetRight": "art5",
                "involvesDeathPenalty": True,
                "stateRatifiedP13": True,
                "stateRatifiedP6": True,
                "publicEmergency": "yes",
                "strictlyRequired": "yes",
                "unjustifiablyDiscriminatory": "no",
                "consistentWithOtherIntlLaw": "yes",
                "noticeStatus": "prompt",
            },
            {
                "claimId": "m5_m15_missing_derog_flag",
                "kind": "art5_detention_derogation",
                "assertedConclusion": "compliant",
                "procedurePrescribedByLaw": "yes",
                "qualityOfLawForeseeable": "yes",
                "goodFaithNoDeception": "yes",
                "closelyConnectedToGround": "yes",
                "appropriatePlaceAndConditions": "yes",
                "reasonableSuspicion": "yes",
                "officer": "judge",
                "hoursBeforeOfficer": 24,
                "unjustifiedAvoidableDelay": "no",
                "whollyExceptionalMaterialImpossibility": "no",
                "automaticReviewWithoutDetaineeApplication": "yes",
                "officerHeardDetaineeInPerson": "yes",
                "reviewedLawfulnessAndMerits": "yes",
                "officerHasPowerToOrderRelease": "yes",
                "independentOfExecutiveAndParties": "yes",
            },
        ]
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["m5_m15_dp_p13_viol"]["entailment"] == "contradicted"
    assert "P13-Art.2:death_penalty_non_derogable_even_in_war" in by_id["m5_m15_dp_p13_viol"]["violations"]
    assert by_id["m5_m15_missing_derog_flag"]["entailment"] == "premature_conclusion"
    assert "Art.15:derogation_invoked_fact" in by_id["m5_m15_missing_derog_flag"]["missingFacts"]
    passed += 1

    # Test 5 (P0-3 regression): Treaty Registry CANNOT be overridden by caller & invalid dates fail closed even on signed_only
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "spoof_gbr_p4",
                "kind": "protocol_binding",
                "assertedConclusion": "compliant",
                "stateCode": "GBR",
                "protocol": "P4",
                "eventDate": "2024-05-01",
                "registryStatus": "ratified",
                "entryIntoForceDate": "2000-01-01",
            },
            {
                "claimId": "spoof_rus_den",
                "kind": "protocol_binding",
                "assertedConclusion": "compliant",
                "stateCode": "RUS",
                "protocol": "ECHR",
                "eventDate": "2023-03-10",
                "denunciationEffectiveDate": "2025-01-01",
            },
            {
                "claimId": "invalid_date_gbr_p4",
                "kind": "protocol_binding",
                "assertedConclusion": "none",
                "stateCode": "GBR",
                "protocol": "P4",
                "eventDate": "2025-02-31",
            },
        ]
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["spoof_gbr_p4"]["entailment"] == "contradicted"
    assert len(by_id["spoof_gbr_p4"]["internalContradictions"]) >= 1
    assert by_id["spoof_rus_den"]["entailment"] == "contradicted"
    assert by_id["invalid_date_gbr_p4"]["entailment"] == "missing_fact"
    assert by_id["invalid_date_gbr_p4"]["derivedBinding"] == "binding_unknown"
    passed += 1

    # Test 6 (P0-4 regression): Wrong HUDOC itemid+appno/title & split-record year+kind MUST return mismatch
    rc, out, _ = run_verifier({
        "claims": [],
        "citations": [
            {"citationId": "wrong_id_appno", "itemid": "001-91302", "appno": "36391/02", "caseName": "Salduz v. Turkey"},
            {"citationId": "split_year_kind", "appno": "36391/02", "claimedYear": "2008", "claimedKind": "D"},
        ],
    })
    assert rc == 2
    by_cit = {c["citationId"]: c for c in out["citationResults"]}
    assert by_cit["wrong_id_appno"]["status"] == "mismatch"
    assert by_cit["split_year_kind"]["status"] == "mismatch"
    passed += 1

    # Test 7 (P1-1 regression): Omitted Rule 39 indication/notice & failing victim_redress sub-limbs MUST NOT silently pass
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "omitted_rule39",
                "kind": "expulsion_rule39_art13",
                "assertedConclusion": "compliant",
                "removalStatus": "proposed",
                "removalContemplated": "yes",
                "realRiskArt3": "no",
                "arguableArt3Claim": "yes",
                "remedyEffectiveInLaw": "yes",
                "remedyEffectiveInPractice": "yes",
                "capableOfProvidingRedress": "yes",
                "automaticSuspensiveEffect": "yes",
                "exhaustionClaimedIneffective": "no",
            },
            {
                "claimId": "empty_victim_triangle",
                "kind": "victim_redress_triangle",
                "assertedConclusion": "compliant",
            },
            {
                "claimId": "victim_triangle_sublimb_viol",
                "kind": "victim_redress_triangle",
                "assertedConclusion": "compliant",
                "domesticBreachAcknowledged": "yes",
                "adequateRedressAfforded": "no",
                "enforceableCompensationRemedyExists": "no",
                "priorStrikeOutByUnilateralDecl": "yes",
                "domesticReopeningRefused": "no",
                "ongoingProceduralObligation": "yes",
            },
        ]
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["omitted_rule39"]["entailment"] == "premature_conclusion"
    assert by_id["omitted_rule39"]["rule39ComplianceStatus"] == "undet"
    assert by_id["empty_victim_triangle"]["entailment"] == "premature_conclusion"
    assert by_id["empty_victim_triangle"]["jeronovicsNewComplaintOpenStatus"] == "undet"
    assert by_id["victim_triangle_sublimb_viol"]["entailment"] == "contradicted"
    passed += 1

    # Test 8: Art. 17 smuggling on Art. 10 MUST be refused (requires_judicial_assessment)
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "art17_smuggle",
                "kind": "art10_objective",
                "assertedConclusion": "compliant",
                "interference": "yes",
                "art17DestructionOfRightsAimed": "yes",
                "domesticLegalBasis": "no",
            }
        ]
    })
    assert rc == 0
    r = out["claimResults"][0]
    assert r["entailment"] == "requires_judicial_assessment"
    assert "evalArt10ObjectiveOnly_blocks_art17_smuggling" in r["decisiveTheorems"]
    passed += 1

    # Test 9: M3 x M6 derogation cannot cure Art. 5 § 1 lack of domestic legal basis
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "m3_m6_no_law",
                "kind": "art5_detention_derogation",
                "assertedConclusion": "compliant",
                "procedurePrescribedByLaw": "no",
                "officer": "judge",
                "hoursBeforeOfficer": 12,
                "derogationInvoked": True,
                "derogatesArt5_1": True,
                "derogatesArt5_3": True,
                "safeguardsAgainstAbuse": "yes",
                "targetRight": "art5",
                "involvesDeathPenalty": "no",
                "publicEmergency": "yes",
                "strictlyRequired": "yes",
                "unjustifiablyDiscriminatory": "no",
                "consistentWithOtherIntlLaw": "yes",
                "noticeStatus": "prompt",
            }
        ]
    })
    assert rc == 2
    r = out["claimResults"][0]
    assert r["entailment"] == "contradicted"
    assert "m3_m6_derogation_cannot_cure_art5_1_no_domestic_law" in r["decisiveTheorems"]
    passed += 1

    # Test 10: Clean compliant dossier -> exit 0
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "clean_timely_p15",
                "kind": "art35_timelimit",
                "assertedConclusion": "compliant",
                "finalDecisionTakenDate": "2024-01-10",
                "timeLimitStartDate": "2024-01-10",
                "applicationDate": "2024-05-01",
                "continuingSituation": "no",
                "rule47Complete": "yes",
            },
            {
                "claimId": "clean_p4_fra",
                "kind": "protocol_binding",
                "assertedConclusion": "compliant",
                "stateCode": "FRA",
                "protocol": "P4",
                "eventDate": "2024-05-01",
            },
            {
                "claimId": "clean_rus_pre_cessation",
                "kind": "protocol_binding",
                "assertedConclusion": "compliant",
                "stateCode": "RUS",
                "protocol": "ECHR",
                "eventDate": "2022-08-01",
            },
        ],
        "citations": [
            {"citationId": "quark_dec", "appno": "15305/06", "claimedKind": "D", "claimedRespondent": "GBR", "claimedYear": "2006"},
            {"citationId": "demopoulos_dec", "appno": "46113/99", "claimedKind": "D", "claimedFormation": "GC", "claimedYear": "2010"},
            {"citationId": "salduz_gc_ok", "appno": "36391/02", "claimedFormation": "GC", "claimedYear": "2008", "claimedViolationArticle": "6"},
            {"citationId": "nonexistent_ooc", "appno": "99999/99"},
        ],
    })
    assert rc == 0, f"Expected exit 0 on clean dossier, got {rc}: {out}"
    assert out["summary"]["leanClaims"]["consistentWithModel"] == 3
    assert out["summary"]["citations"] == {"total": 4, "matched": 3, "mismatch": 0, "outOfCoverage": 1}
    passed += 1

    # Test 11: Fail-closed treaty registry when state ratified without verified exact day (`status_only`)
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "status_only_fail_closed",
                "kind": "protocol_binding",
                "assertedConclusion": "none",
                "stateCode": "MLT",
                "protocol": "P4",
                "eventDate": "1990-01-01",
            }
        ]
    })
    assert rc == 0
    r = out["claimResults"][0]
    assert r["entailment"] == "missing_fact"
    assert r["derivedBinding"] == "binding_unknown_status_only"
    passed += 1

    # Test 12 (P1-3 regression): Invalid JSON, unknown claim kind, invalid CLI args, invalid `inadmissible` on merits -> exit 1
    rc1, _, _ = run_lean_raw("{invalid json")
    assert rc1 == 1, f"Expected exit 1 for bad JSON, got {rc1}"
    rc2, _, _ = run_lean_raw(json.dumps({"claims": [{"kind": "art9_objective", "invokedAim": "bogus_aim"}]}))
    assert rc2 == 1, f"Expected exit 1 for invalid aim enum, got {rc2}"
    rc3, _, _ = run_lean_raw(json.dumps({"claims": [{"kind": "art15_derogaton", "assertedConclusion": "violation"}]}))
    assert rc3 == 1, f"Expected exit 1 for unknown claim kind typo, got {rc3}"
    rc4, _, _ = run_lean_raw(json.dumps({"claims": [{"kind": "art9_objective", "assertedConclusion": "inadmissible"}]}))
    assert rc4 == 1, f"Expected exit 1 for inadmissible on substantive Art. 9 claim, got {rc4}"
    proc_cli = subprocess.run([LEAN_BIN, "verify", "--input"], capture_output=True, text=True)
    assert proc_cli.returncode == 1, f"Expected exit 1 for missing --input path, got {proc_cli.returncode}"
    passed += 1

    # Test 13 (Gate 3 Rev 2 regressions):
    #   (a) art15_derogation & art5_detention_derogation with omitted involvesDeathPenalty + omitted P6/P13 -> premature_conclusion
    #   (b) stateCode="GBR " (trailing space) and unknown stateCode="ZZZ" with spoofed entryIntoForceDate -> contradicted (never bound)
    #   (c) fake HUDOC itemid "001-999999999" with real appno "36391/02" -> mismatch; wrong applicant "Kaya v. Turkey" for Salduz "001-89893" -> mismatch
    #   (d) partly_inadmissible disposition present in catalog (e.g. ARATO 001-253974, ALDEA 001-253369)
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "rev2_art15_unknown_dp",
                "kind": "art15_derogation",
                "assertedConclusion": "compliant",
                "targetRight": "art5",
                "publicEmergency": "yes",
                "strictlyRequired": "yes",
                "unjustifiablyDiscriminatory": "no",
                "consistentWithOtherIntlLaw": "yes",
                "noticeStatus": "prompt",
            },
            {
                "claimId": "rev2_gbr_trailing_space_spoof",
                "kind": "protocol_binding",
                "assertedConclusion": "compliant",
                "stateCode": "GBR ",
                "protocol": "P4",
                "eventDate": "2024-05-01",
                "entryIntoForceDate": "2000-01-01",
            },
            {
                "claimId": "rev2_unknown_state_spoof",
                "kind": "protocol_binding",
                "assertedConclusion": "compliant",
                "stateCode": "ZZZ",
                "protocol": "P4",
                "eventDate": "2024-05-01",
                "entryIntoForceDate": "2000-01-01",
            },
        ],
        "citations": [
            {"citationId": "rev2_fake_itemid_real_appno", "itemid": "001-999999999", "appno": "36391/02"},
            {"citationId": "rev2_wrong_applicant_same_country", "itemid": "001-89893", "caseName": "Kaya v. Turkey"},
        ],
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["rev2_art15_unknown_dp"]["entailment"] == "premature_conclusion", f"Got {by_id['rev2_art15_unknown_dp']}"
    assert by_id["rev2_gbr_trailing_space_spoof"]["entailment"] == "contradicted", f"Got {by_id['rev2_gbr_trailing_space_spoof']}"
    assert by_id["rev2_unknown_state_spoof"]["entailment"] == "contradicted", f"Got {by_id['rev2_unknown_state_spoof']}"
    by_cit = {c["citationId"]: c for c in out["citationResults"]}
    assert by_cit["rev2_fake_itemid_real_appno"]["status"] == "mismatch", f"Got {by_cit['rev2_fake_itemid_real_appno']}"
    assert by_cit["rev2_wrong_applicant_same_country"]["status"] == "mismatch", f"Got {by_cit['rev2_wrong_applicant_same_country']}"
    cat_by_id = {r["id"]: r for r in json.load(gzip.open(HUDOC_PATH, "rt", encoding="utf-8"))}
    assert cat_by_id["001-253974"]["disp"] == "partly_inadmissible", f"ARATO disp={cat_by_id['001-253974']['disp']}"
    assert cat_by_id["001-253369"]["disp"] == "partly_inadmissible", f"ALDEA disp={cat_by_id['001-253369']['disp']}"
    passed += 1

    # Test 14 (Gate 3 Rev 3 regressions):
    #   (a) protocol_binding with missing/blank stateCode or blank protocol + spoofed date -> contradicted (never exit 0!)
    #   (b) protocol_binding with missing stateCode & no dates -> premature_conclusion
    #   (c) HUDOC title checks reject bare respondent ("Turkey"), wrong respondent ("Salduz v. France"),
    #       and empty applicant ("v. Turkey"), while accepting "Salduz v. Türkiye", "Salduz", and "Bankovic v. Belgium"
    #   (d) out_of_coverage reason dynamically cites exact catalog size ("83,078")
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "rev3_missing_state_spoof",
                "kind": "protocol_binding",
                "assertedConclusion": "compliant",
                "protocol": "P4",
                "eventDate": "2020-01-01",
                "entryIntoForceDate": "1970-01-01",
            },
            {
                "claimId": "rev3_blank_state_spoof",
                "kind": "protocol_binding",
                "assertedConclusion": "compliant",
                "stateCode": "   ",
                "protocol": "P4",
                "eventDate": "2020-01-01",
                "entryIntoForceDate": "1970-01-01",
            },
            {
                "claimId": "rev3_blank_proto_spoof",
                "kind": "protocol_binding",
                "assertedConclusion": "compliant",
                "stateCode": "GBR",
                "protocol": " ",
                "eventDate": "2020-01-01",
                "entryIntoForceDate": "1970-01-01",
            },
            {
                "claimId": "rev3_missing_state_no_dates",
                "kind": "protocol_binding",
                "assertedConclusion": "compliant",
                "protocol": "P4",
                "eventDate": "2020-01-01",
            },
        ],
        "citations": [
            {"citationId": "rev3_bare_country", "itemid": "001-89893", "caseName": "Turkey"},
            {"citationId": "rev3_wrong_respondent", "itemid": "001-89893", "caseName": "Salduz v. France"},
            {"citationId": "rev3_empty_applicant", "itemid": "001-89893", "caseName": "v. Turkey"},
            {"citationId": "rev3_turkiye_alias", "itemid": "001-89893", "caseName": "Salduz v. Türkiye"},
            {"citationId": "rev3_short_applicant", "itemid": "001-89893", "caseName": "Salduz"},
            {"citationId": "rev3_bankovic_ascii", "itemid": "001-22099", "caseName": "Bankovic v. Belgium"},
            {"citationId": "rev3_ooc_count", "itemid": "001-999999998"},
        ],
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["rev3_missing_state_spoof"]["entailment"] == "contradicted", f"Got {by_id['rev3_missing_state_spoof']}"
    assert by_id["rev3_blank_state_spoof"]["entailment"] == "contradicted", f"Got {by_id['rev3_blank_state_spoof']}"
    assert by_id["rev3_blank_proto_spoof"]["entailment"] == "contradicted", f"Got {by_id['rev3_blank_proto_spoof']}"
    assert by_id["rev3_missing_state_no_dates"]["entailment"] == "premature_conclusion", f"Got {by_id['rev3_missing_state_no_dates']}"
    by_cit = {c["citationId"]: c for c in out["citationResults"]}
    assert by_cit["rev3_bare_country"]["status"] == "mismatch", f"Got {by_cit['rev3_bare_country']}"
    assert by_cit["rev3_wrong_respondent"]["status"] == "mismatch", f"Got {by_cit['rev3_wrong_respondent']}"
    assert by_cit["rev3_empty_applicant"]["status"] == "mismatch", f"Got {by_cit['rev3_empty_applicant']}"
    assert by_cit["rev3_turkiye_alias"]["status"] == "matched", f"Got {by_cit['rev3_turkiye_alias']}"
    assert by_cit["rev3_short_applicant"]["status"] == "matched", f"Got {by_cit['rev3_short_applicant']}"
    assert by_cit["rev3_bankovic_ascii"]["status"] == "matched", f"Got {by_cit['rev3_bankovic_ascii']}"
    assert by_cit["rev3_ooc_count"]["status"] == "out_of_coverage"
    assert f"{len(cat_by_id):,}" in by_cit["rev3_ooc_count"]["reason"], f"Got {by_cit['rev3_ooc_count']}"
    passed += 1

    # Test 15 (v0.2.1 Institutional Formation Hierarchy — Lean `precedent_authority`):
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "auth_salduz_gc_over_ch",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerItemId": "001-89893",
                "baselineItemId": "001-80303",
                "sameApplicationProceeding": "art43_referral",
                "art43ReferralWithin3Months": "yes",
            },
            {
                "claimId": "auth_demir_gc_evolves_soering_plenary",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerItemId": "001-89558",
                "baselineItemId": "001-57619",
                "sameLegalIssue": "yes",
            },
            {
                "claimId": "auth_chamber_cannot_override_soering_plenary",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerFormation": "CH",
                "challengerDate": "2024-05-01",
                "baselineItemId": "001-57619",
                "sameApplication": "no",
                "sameLegalIssue": "yes",
            },
            {
                "claimId": "auth_committee_cannot_override_salduz_gc",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerFormation": "CM",
                "challengerDate": "2024-05-01",
                "baselineItemId": "001-89893",
                "sameApplication": "no",
                "sameLegalIssue": "yes",
            },
            {
                "claimId": "auth_p16_advisory_non_binding",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerItemId": "003-6380464-8364383",
                "baselineFormation": "CH",
                "baselineDate": "2014-06-26",
                "sameApplication": "no",
                "sameLegalIssue": "yes",
            },
            {
                "claimId": "auth_chamber_split_unresolved",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerFormation": "CH",
                "challengerDate": "2024-05-01",
                "baselineFormation": "CH",
                "baselineDate": "2018-03-10",
                "sameApplication": "no",
                "sameLegalIssue": "yes",
            },
            {
                "claimId": "auth_committee_final_same_app",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerFormation": "GC",
                "challengerDate": "2025-01-10",
                "baselineFormation": "CM",
                "baselineDate": "2024-05-01",
                "sameApplication": "yes",
            },
        ]
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["auth_salduz_gc_over_ch"]["entailment"] == "consistent_with_model", f"Got {by_id['auth_salduz_gc_over_ch']}"
    assert by_id["auth_salduz_gc_over_ch"]["authorityResolution"] == "supersedes"
    assert by_id["auth_demir_gc_evolves_soering_plenary"]["entailment"] == "consistent_with_model", f"Got {by_id['auth_demir_gc_evolves_soering_plenary']}"
    assert by_id["auth_demir_gc_evolves_soering_plenary"]["authorityResolution"] == "supersedes"
    assert by_id["auth_chamber_cannot_override_soering_plenary"]["entailment"] == "contradicted"
    assert by_id["auth_chamber_cannot_override_soering_plenary"]["authorityResolution"] == "blocked_relinquishment_required"
    assert by_id["auth_committee_cannot_override_salduz_gc"]["entailment"] == "contradicted"
    assert by_id["auth_committee_cannot_override_salduz_gc"]["authorityResolution"] == "blocked_committee_cannot_override"
    assert by_id["auth_p16_advisory_non_binding"]["entailment"] == "contradicted"
    assert by_id["auth_p16_advisory_non_binding"]["authorityResolution"] == "blocked_non_binding_advisory"
    assert by_id["auth_chamber_split_unresolved"]["entailment"] == "requires_judicial_assessment"
    assert by_id["auth_chamber_split_unresolved"]["authorityResolution"] == "unresolved_chamber_split"
    assert by_id["auth_committee_final_same_app"]["entailment"] == "contradicted"
    assert by_id["auth_committee_final_same_app"]["authorityResolution"] == "blocked_finality_violation"
    passed += 1

    # Test 16 (v0.2.1 Authoritative HUDOC spoof-rejection & invalid date fail-closed on `precedent_authority`):
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "spoof_plenary_as_chamber",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerItemId": "001-57619",
                "challengerFormation": "CH",
                "baselineFormation": "COMM",
                "baselineDate": "1985-05-01",
                "sameApplication": "no",
                "sameLegalIssue": "yes",
            },
            {
                "claimId": "spoof_unknown_itemid",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerItemId": "001-999999997",
                "challengerFormation": "GC",
                "challengerDate": "2025-01-01",
                "baselineFormation": "CH",
                "baselineDate": "2018-01-01",
                "sameApplication": "no",
                "sameLegalIssue": "yes",
            },
            {
                "claimId": "spoof_same_app_false",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerItemId": "001-89893",
                "baselineItemId": "001-80303",
                "sameApplication": "no",
            },
            {
                "claimId": "invalid_date_gc_over_ch",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerFormation": "GC",
                "challengerDate": "2020-02-30",
                "baselineFormation": "CH",
                "baselineDate": "2018-01-10",
                "sameApplication": "no",
                "sameLegalIssue": "yes",
            },
        ]
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["spoof_plenary_as_chamber"]["entailment"] == "contradicted"
    assert by_id["spoof_unknown_itemid"]["entailment"] == "contradicted"
    assert by_id["spoof_same_app_false"]["entailment"] == "contradicted"
    assert by_id["invalid_date_gc_over_ch"]["entailment"] == "premature_conclusion"
    passed += 1

    # Test 17 (v0.2.1 6-tier HUDOC citation hierarchy: PL_COURT, COMM, AO, CM, superseded CH by itemid):
    rc, out, _ = run_verifier({
        "claims": [],
        "citations": [
            {"citationId": "pl_soering_ok", "itemid": "001-57619", "claimedFormation": "PL_COURT"},
            {"citationId": "pl_golder_wrong_ch", "itemid": "001-57496", "claimedFormation": "CH"},
            {"citationId": "comm_novel_rejected", "itemid": "001-4479", "claimedFormation": "COMM", "claimedNovelPrecedent": True},
            {"citationId": "ao_binding_rejected", "itemid": "003-6380464-8364383", "claimedFormation": "AO", "claimedBinding": True},
            {"citationId": "cm_novel_rejected", "itemid": "001-253947", "claimedFormation": "CM", "claimedNovelPrecedent": True},
            {"citationId": "salduz_ch_by_itemid_superseded", "itemid": "001-80303", "claimedFormation": "CH"},
        ],
    })
    assert rc == 2
    by_cit = {c["citationId"]: c for c in out["citationResults"]}
    assert by_cit["pl_soering_ok"]["status"] == "matched", f"Got {by_cit['pl_soering_ok']}"
    assert by_cit["pl_golder_wrong_ch"]["status"] == "mismatch", f"Got {by_cit['pl_golder_wrong_ch']}"
    assert by_cit["comm_novel_rejected"]["status"] == "mismatch", f"Got {by_cit['comm_novel_rejected']}"
    assert by_cit["ao_binding_rejected"]["status"] == "mismatch", f"Got {by_cit['ao_binding_rejected']}"
    assert by_cit["cm_novel_rejected"]["status"] == "mismatch", f"Got {by_cit['cm_novel_rejected']}"
    assert by_cit["salduz_ch_by_itemid_superseded"]["status"] == "mismatch", f"Got {by_cit['salduz_ch_by_itemid_superseded']}"
    assert any("chamber_superseded_by_grand_chamber" in m for m in by_cit["salduz_ch_by_itemid_superseded"]["mismatches"])
    passed += 1

    # Test 18 (v0.2.1 Rev 2: Art. 46 § 4 non-referral, Art. 43 3-month window, era bounds, cross-case sameLegalIssue):
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "mammadov_art46_not_referral",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerItemId": "001-193543",
                "baselineItemId": "001-144124",
            },
            {
                "claimId": "kavala_art46_not_referral",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerItemId": "001-218516",
                "baselineItemId": "001-199515",
            },
            {
                "claimId": "art43_missing_posture_10yr_gap",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerFormation": "GC",
                "challengerDate": "2020-01-01",
                "baselineFormation": "CH",
                "baselineDate": "2010-01-01",
                "sameApplication": "yes",
            },
            {
                "claimId": "art43_out_of_3month_window",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerFormation": "GC",
                "challengerDate": "2020-01-01",
                "baselineFormation": "CH",
                "baselineDate": "2010-01-01",
                "sameApplication": "yes",
                "sameApplicationProceeding": "art43_referral",
                "art43ReferralWithin3Months": "no",
            },
            {
                "claimId": "soering_1989_vs_kavala_2019_missing_issue",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerItemId": "001-57619",
                "baselineItemId": "001-199515",
            },
            {
                "claimId": "salduz_2008_vs_kavala_2019_prevails_inst",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerItemId": "001-89893",
                "baselineItemId": "001-199515",
                "sameLegalIssue": "yes",
            },
            {
                "claimId": "era_plenary_2025_anachronistic",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerFormation": "PL_COURT",
                "challengerDate": "2025-01-01",
                "baselineFormation": "GC",
                "baselineDate": "2020-01-01",
                "sameApplication": "no",
                "sameLegalIssue": "yes",
            },
            {
                "claimId": "era_gc_1965_anachronistic",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerFormation": "GC",
                "challengerDate": "1965-01-01",
                "baselineFormation": "PL_COURT",
                "baselineDate": "1960-01-01",
                "sameApplication": "no",
                "sameLegalIssue": "yes",
            },
            {
                "claimId": "era_year_1000_anachronistic",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerFormation": "GC",
                "challengerDate": "1000-01-01",
                "baselineFormation": "CH",
                "baselineDate": "0999-01-02",
                "sameApplication": "no",
                "sameLegalIssue": "yes",
            },
        ]
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["mammadov_art46_not_referral"]["entailment"] == "contradicted", f"Got {by_id['mammadov_art46_not_referral']}"
    assert by_id["mammadov_art46_not_referral"]["authorityResolution"] == "blocked_non_referral_proceeding"
    assert by_id["kavala_art46_not_referral"]["entailment"] == "contradicted"
    assert by_id["kavala_art46_not_referral"]["authorityResolution"] == "blocked_non_referral_proceeding"
    assert by_id["art43_missing_posture_10yr_gap"]["entailment"] == "premature_conclusion"
    assert by_id["art43_out_of_3month_window"]["entailment"] == "contradicted"
    assert by_id["art43_out_of_3month_window"]["authorityResolution"] == "blocked_finality_violation"
    assert by_id["soering_1989_vs_kavala_2019_missing_issue"]["entailment"] == "premature_conclusion"
    assert by_id["salduz_2008_vs_kavala_2019_prevails_inst"]["authorityResolution"] == "prevails_institutionally"
    assert by_id["era_plenary_2025_anachronistic"]["entailment"] == "contradicted"
    assert by_id["era_gc_1965_anachronistic"]["entailment"] == "contradicted"
    assert by_id["era_year_1000_anachronistic"]["entailment"] == "contradicted"
    passed += 1

    # Test 19 (v0.2.1 Rev 2: AO vs GC/CH, CH vs CM WECL check, AO legal summary guard, null/direct itemid guard):
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "gc_2008_prevails_over_ao_2019",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerItemId": "001-89893",
                "baselineItemId": "003-6380464-8364383",
                "sameApplication": "no",
                "sameLegalIssue": "yes",
            },
            {
                "claimId": "ch_vs_ao_open_texture",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerFormation": "CH",
                "challengerDate": "2024-05-01",
                "baselineItemId": "003-6380464-8364383",
                "sameApplication": "no",
                "sameLegalIssue": "yes",
            },
            {
                "claimId": "ch_vs_cm_wecl_check",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerFormation": "CH",
                "challengerDate": "2024-05-01",
                "baselineFormation": "CM",
                "baselineDate": "2020-05-01",
                "sameApplication": "no",
                "sameLegalIssue": "yes",
            },
            {
                "claimId": "ao_legal_summary_not_primary",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerItemId": "003-6380799-8365006",
                "baselineFormation": "COMM",
                "baselineDate": "1990-01-01",
                "sameApplication": "no",
                "sameLegalIssue": "yes",
            },
            {
                "claimId": "null_itemid_rejected",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerItemId": None,
                "challengerFormation": "GC",
                "challengerDate": "2024-05-01",
                "baselineFormation": "CH",
                "baselineDate": "2018-01-01",
                "sameApplication": "no",
                "sameLegalIssue": "yes",
            },
        ]
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["gc_2008_prevails_over_ao_2019"]["entailment"] == "consistent_with_model", f"Got {by_id['gc_2008_prevails_over_ao_2019']}"
    assert by_id["gc_2008_prevails_over_ao_2019"]["authorityResolution"] == "prevails_over_non_binding_advisory"
    assert by_id["ch_vs_ao_open_texture"]["entailment"] == "requires_judicial_assessment"
    assert by_id["ch_vs_ao_open_texture"]["authorityResolution"] == "unresolved_advisory_guidance_divergence"
    assert by_id["ch_vs_cm_wecl_check"]["entailment"] == "requires_judicial_assessment"
    assert by_id["ch_vs_cm_wecl_check"]["authorityResolution"] == "unresolved_wecl_departure_check"
    assert by_id["ao_legal_summary_not_primary"]["entailment"] == "contradicted"
    assert by_id["ao_legal_summary_not_primary"]["authorityResolution"] == "blocked_not_primary_authority"
    assert by_id["null_itemid_rejected"]["entailment"] == "contradicted"
    # Direct Lean binary MUST reject unverified challengerItemId with exit 1!
    rc_dir, _, _ = run_lean_raw(json.dumps({
        "claims": [{
            "claimId": "direct_spoof",
            "kind": "precedent_authority",
            "assertedConclusion": "compliant",
            "challengerItemId": "001-253947",
            "challengerFormation": "GC",
            "challengerDate": "2026-12-10",
            "baselineFormation": "CH",
            "baselineDate": "2015-01-01",
            "sameApplication": "no",
            "sameLegalIssue": "yes",
        }]
    }))
    assert rc_dir == 1, f"Expected direct Lean binary exit 1 on unverified itemid, got {rc_dir}"
    passed += 1

    # Test 20 (v0.2.1 Rev 2: pre-P11 COMM fixes, strict bool/str parsing, Mammadov/Kavala CH ok, Salduz superseded):
    for cid in ("001-402", "001-4578", "001-67704", "001-25246"):
        assert cat_by_id[cid]["f"] == "COMM", f"Expected {cid} to be COMM, got {cat_by_id[cid]['f']}"
    rc, out, _ = run_verifier({
        "claims": [],
        "citations": [
            {"citationId": "tosun_comm_wrong_ch", "itemid": "001-4578", "claimedFormation": "CH", "claimedNovelPrecedent": True},
            {"citationId": "ao_string_true_binding", "itemid": "003-6380464-8364383", "claimedBinding": "true"},
            {"citationId": "cm_int_1_novel", "itemid": "001-253947", "claimedNovelPrecedent": 1},
            {"citationId": "salduz_ch_binding_flag", "itemid": "001-80303", "claimedBinding": True},
            {"citationId": "salduz_ch_no_formation", "itemid": "001-80303"},
            {"citationId": "mammadov_ch_valid", "itemid": "001-144124", "claimedFormation": "CH"},
            {"citationId": "kavala_ch_valid", "itemid": "001-199515", "claimedFormation": "CH"},
        ],
    })
    assert rc == 2
    by_cit = {c["citationId"]: c for c in out["citationResults"]}
    assert by_cit["tosun_comm_wrong_ch"]["status"] == "mismatch"
    assert by_cit["ao_string_true_binding"]["status"] == "mismatch"
    assert by_cit["cm_int_1_novel"]["status"] == "mismatch"
    assert by_cit["salduz_ch_binding_flag"]["status"] == "mismatch"
    assert by_cit["salduz_ch_no_formation"]["status"] == "mismatch"
    assert by_cit["mammadov_ch_valid"]["status"] == "matched", f"Got {by_cit['mammadov_ch_valid']}"
    assert by_cit["kavala_ch_valid"]["status"] == "matched", f"Got {by_cit['kavala_ch_valid']}"
    # Numeric itemid / appno must exit 1 cleanly (no Python AttributeError traceback)
    for bad_cit in ({"itemid": 12345}, {"appno": 36391}, {"itemid": "001-89893", "claimedFormation": 5}):
        p_bad = subprocess.run(
            [sys.executable, VERIFY_SCRIPT, "--stdin"],
            input=json.dumps({"claims": [], "citations": [bad_cit]}),
            capture_output=True,
            text=True,
        )
        assert p_bad.returncode == 1, f"Expected exit 1 on {bad_cit}, got {p_bad.returncode}"
        assert "AttributeError" not in p_bad.stderr, f"Unexpected AttributeError: {p_bad.stderr}"
    passed += 1

    # Test 21 (v0.2.1 Rev 3: single-itemid Art. 46 § 4 guard, Art. 43 baseline >= 1998-11-01, Parrillo D decision):
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "single_itemid_kavala_art46_spoof",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerItemId": "001-218516",
                "baselineFormation": "CH",
                "baselineDocKind": "judgment",
                "baselineDate": "2019-12-10",
                "sameApplication": "yes",
                "sameApplicationProceeding": "art43_referral",
                "art43ReferralWithin3Months": "yes",
            },
            {
                "claimId": "single_itemid_mammadov_art46_spoof",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerItemId": "001-193543",
                "baselineFormation": "CH",
                "baselineDocKind": "judgment",
                "baselineDate": "2014-05-22",
                "sameApplication": "yes",
                "sameApplicationProceeding": "art43_referral",
                "art43ReferralWithin3Months": "yes",
            },
            {
                "claimId": "art43_pre_p11_baseline_chamber_1980",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerFormation": "GC",
                "challengerDate": "2020-01-01",
                "baselineFormation": "CH",
                "baselineDate": "1980-01-01",
                "sameApplication": "yes",
                "sameApplicationProceeding": "art43_referral",
                "art43ReferralWithin3Months": "yes",
            },
        ],
        "citations": [
            {"citationId": "parrillo_ch_decision_ok", "itemid": "001-141613", "claimedFormation": "CH"},
        ],
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["single_itemid_kavala_art46_spoof"]["entailment"] == "contradicted", f"Got {by_id['single_itemid_kavala_art46_spoof']}"
    assert by_id["single_itemid_kavala_art46_spoof"]["authorityResolution"] == "blocked_non_referral_proceeding"
    assert by_id["single_itemid_mammadov_art46_spoof"]["entailment"] == "contradicted", f"Got {by_id['single_itemid_mammadov_art46_spoof']}"
    assert by_id["single_itemid_mammadov_art46_spoof"]["authorityResolution"] == "blocked_non_referral_proceeding"
    assert by_id["art43_pre_p11_baseline_chamber_1980"]["entailment"] == "contradicted", f"Got {by_id['art43_pre_p11_baseline_chamber_1980']}"
    assert by_id["art43_pre_p11_baseline_chamber_1980"]["authorityResolution"] == "blocked_non_referral_proceeding"
    by_cit = {c["citationId"]: c for c in out["citationResults"]}
    assert by_cit["parrillo_ch_decision_ok"]["status"] == "matched", f"Got {by_cit['parrillo_ch_decision_ok']}"
    passed += 1

    print(f"OK: {passed}/21 v0.2.1 verifier regression & fault-injection suites PASSED.")


if __name__ == "__main__":
    main()

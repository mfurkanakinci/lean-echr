#!/usr/bin/env python3
"""Automated regression & controlled fault-injection test suite for lean-echr v0.2.0:
  - Layer 2 compiled `echr verify` (zero-default wire decoding, Vertical A + Vertical B)
  - Layer 1 Treaty Registry (`data/treaty_registry.json`, 46 active CoE States + Russia)
  - Layer 1 Complete HUDOC Citation Checker (`data/hudoc_complete_catalog.json.gz`, 83,078 records)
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
    assert "83,078" in by_cit["rev3_ooc_count"]["reason"], f"Got {by_cit['rev3_ooc_count']}"
    passed += 1

    print(f"OK: {passed}/14 v0.2.0 verifier regression & fault-injection suites PASSED.")


if __name__ == "__main__":
    main()

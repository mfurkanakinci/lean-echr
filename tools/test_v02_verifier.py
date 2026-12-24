#!/usr/bin/env python3
"""Automated regression & controlled fault-injection test suite for lean-echr v0.5.0:
  - Layer 2 compiled `echr verify` (17 claim kinds, zero-default wire decoding, Vertical A + Vertical B + Echr.Core.Precedent)
  - Layer 1 Treaty Registry v2.0.0 (`data/treaty_registry.json`, 46 active CoE States + Russia, 316 exact-day bindings)
  - Layer 1 Complete HUDOC Citation Checker (`data/hudoc_complete_catalog.json.gz`, 83,089 records, 6-tier `originatingbody` hierarchy)
  - Covers every P0 and P1 security/soundness boundary (protocol ratifications,
    authoritative treaty overrides, single-record HUDOC matching, authority ID integrity,
    precedent non-leakage & anti-spoofing departures, Magyar Helsinki objective-only lock,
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

    # Test 11: Exact-day Malta P4 (EIF 2002-06-05 in v2.0.0 registry) + direct Lean `status_only` fail-closed fallback
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "mlt_p4_pre_eif_1990",
                "kind": "protocol_binding",
                "assertedConclusion": "violation",
                "stateCode": "MLT",
                "protocol": "P4",
                "eventDate": "1990-01-01",
            },
            {
                "claimId": "mlt_p4_post_eif_2005",
                "kind": "protocol_binding",
                "assertedConclusion": "compliant",
                "stateCode": "MLT",
                "protocol": "P4",
                "eventDate": "2005-01-01",
            },
        ]
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["mlt_p4_pre_eif_1990"]["entailment"] == "contradicted"
    assert by_id["mlt_p4_pre_eif_1990"]["derivedBinding"] == "not_ratified_or_not_yet_in_force"
    assert by_id["mlt_p4_post_eif_2005"]["entailment"] == "consistent_with_model"
    assert by_id["mlt_p4_post_eif_2005"]["derivedBinding"] == "bound_at_relevant_date"
    rc_so, stdout_so, _ = run_lean_raw(json.dumps({
        "claims": [{
            "claimId": "direct_status_only_fallback",
            "kind": "protocol_binding",
            "assertedConclusion": "none",
            "stateCode": "XXX",
            "protocol": "P4",
            "registryStatus": "status_only",
            "eventDate": "1990-01-01",
        }]
    }))
    assert rc_so == 0
    r_so = json.loads(stdout_so)["results"][0]
    assert r_so["entailment"] == "missing_fact"
    assert r_so["derivedBinding"] == "binding_unknown_status_only"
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

    # Helper to verify authorities & decisive theorems on any claim results
    def check_integrity(results):
        for r in results:
            if r["violations"]:
                assert len(r["authorities"]) > 0, f"Claim {r['claimId']} has violations {r['violations']} without authorities!"
                for a in r["authorities"]:
                    assert a["hudocId"] in hudoc_ids, f"Authority HUDOC ID {a['hudocId']} not in catalog!"
            for thm in r["decisiveTheorems"]:
                assert thm in all_theorems, f"Decisive theorem '{thm}' not found in Lean sources!"

    # Test 22 (v0.3.0): Exact-day Treaty Registry v2.0.0 coverage & landmark anchor dates
    reg_v2 = json.load(open(os.path.join(ROOT, "data", "treaty_registry.json"), "r", encoding="utf-8"))
    assert reg_v2["schemaVersion"] == "2.0.0"
    assert reg_v2["exactDayBindingCount"] == 316 and reg_v2["statusOnlyBindingCount"] == 0
    assert reg_v2["totalDeclarationEntries"] == 230 and reg_v2["totalTerritorialExtensions"] == 83
    rc, out, _ = run_verifier({
        "claims": [
            {"claimId": "and_p12_exact_pre", "kind": "protocol_binding", "assertedConclusion": "violation", "stateCode": "AND", "protocol": "P12", "eventDate": "2008-08-31"},
            {"claimId": "and_p12_exact_on", "kind": "protocol_binding", "assertedConclusion": "compliant", "stateCode": "AND", "protocol": "P12", "eventDate": "2008-09-01"},
            {"claimId": "lva_p16_exact_on", "kind": "protocol_binding", "assertedConclusion": "compliant", "stateCode": "LVA", "protocol": "P16", "eventDate": "2026-03-01"},
            {"claimId": "rus_p4_post_cessation", "kind": "protocol_binding", "assertedConclusion": "violation", "stateCode": "RUS", "protocol": "P4", "eventDate": "2022-09-17"},
        ]
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["and_p12_exact_pre"]["entailment"] == "contradicted"
    assert by_id["and_p12_exact_on"]["entailment"] == "consistent_with_model"
    assert by_id["lva_p16_exact_on"]["entailment"] == "consistent_with_model"
    assert by_id["rus_p4_post_cessation"]["entailment"] == "contradicted"
    assert by_id["and_p12_exact_on"]["treatyRegistryRecord"]["entryIntoForce"] == "2008-09-01"
    passed += 1

    # Test 23 (v0.3.0): M1 art57_reservation (P13 prohibited, Belilos general character, valid AUT reservation, omitted zero-default)
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "art57_p13_prohibited",
                "kind": "art57_reservation",
                "assertedConclusion": "compliant",
                "instrument": "P13",
                "qualifiesAsReservationInSubstance": "yes",
                "inForceAndNotWithdrawnAtEventDate": "yes",
                "coversInvokedProvision": "yes",
                "isOfGeneralCharacter": "no",
                "relatesToSpecificIncompatibleLawInForce": "yes",
                "madeAtSignatureOrRatification": "yes",
                "containsBriefStatementOfLaw": "yes",
            },
            {
                "claimId": "art57_belilos_general",
                "kind": "art57_reservation",
                "assertedConclusion": "compliant",
                "instrument": "ECHR",
                "qualifiesAsReservationInSubstance": "yes",
                "inForceAndNotWithdrawnAtEventDate": "yes",
                "coversInvokedProvision": "yes",
                "isOfGeneralCharacter": "yes",
                "relatesToSpecificIncompatibleLawInForce": "yes",
                "madeAtSignatureOrRatification": "yes",
                "containsBriefStatementOfLaw": "no",
            },
            {
                "claimId": "art57_aut_valid",
                "kind": "art57_reservation",
                "assertedConclusion": "compliant",
                "stateCode": "AUT",
                "instrument": "ECHR",
                "qualifiesAsReservationInSubstance": "yes",
                "inForceAndNotWithdrawnAtEventDate": "yes",
                "coversInvokedProvision": "yes",
                "isOfGeneralCharacter": "no",
                "relatesToSpecificIncompatibleLawInForce": "yes",
                "madeAtSignatureOrRatification": "yes",
                "containsBriefStatementOfLaw": "yes",
            },
            {
                "claimId": "art57_omitted_zero_default",
                "kind": "art57_reservation",
                "assertedConclusion": "compliant",
                "instrument": "ECHR",
            },
        ]
    })
    assert rc == 2
    check_integrity(out["claimResults"])
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["art57_p13_prohibited"]["entailment"] == "contradicted"
    assert by_id["art57_p13_prohibited"]["reservationStatus"] == "invalid_severable"
    assert by_id["art57_belilos_general"]["entailment"] == "contradicted"
    assert by_id["art57_aut_valid"]["entailment"] == "consistent_with_model"
    assert by_id["art57_aut_valid"]["treatyRegistryRecord"]["declarationsCount"] >= 1
    assert by_id["art57_omitted_zero_default"]["entailment"] == "premature_conclusion"
    passed += 1

    # Test 24 (v0.3.0): M1 art1_jurisdiction (Quark Fishing, Georgia v Russia II, custody survival, omitted Art. 56 list)
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "quark_fishing_p1_not_extended",
                "kind": "art1_jurisdiction",
                "assertedConclusion": "compliant",
                "location": "overseas_art56",
                "eventDate": "2001-06-07",
                "invokedArticle": "P1-Art.1",
                "art56DeclarationMade": "yes",
                "art56ExtendedInstruments": ["ECHR"],
                "art56DeclarationReceiptDate": "1953-10-23",
                "art56Art34CompetenceDeclared": "yes",
                "art56DenouncedBeforeEvent": "no",
            },
            {
                "claimId": "art56_omitted_instruments_missing_fact",
                "kind": "art1_jurisdiction",
                "assertedConclusion": "compliant",
                "location": "overseas_art56",
                "eventDate": "2001-06-07",
                "invokedArticle": "P1-Art.1",
                "art56DeclarationMade": "yes",
                "art56DeclarationReceiptDate": "1953-10-23",
                "art56DenouncedBeforeEvent": "no",
            },
            {
                "claimId": "georgia_ii_custody_survives_hostilities",
                "kind": "art1_jurisdiction",
                "assertedConclusion": "compliant",
                "location": "extraterritorial",
                "activeHostilitiesContextOfChaos": True,
                "actIsCombatHostilities": False,
                "physicalCustodyDetention": "yes",
            },
            {
                "claimId": "contradictory_chaos_and_eca",
                "kind": "art1_jurisdiction",
                "assertedConclusion": "compliant",
                "location": "extraterritorial",
                "activeHostilitiesContextOfChaos": True,
                "actIsCombatHostilities": True,
                "effectiveControlOverArea": "yes",
                "preExistingOrContinuingEffectiveControl": "no",
            },
            {
                "claimId": "extrat_omitted_chaos_fail_closed",
                "kind": "art1_jurisdiction",
                "assertedConclusion": "compliant",
                "location": "extraterritorial",
                "effectiveControlOverArea": "yes",
            },
        ]
    })
    assert rc == 2
    check_integrity(out["claimResults"])
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["quark_fishing_p1_not_extended"]["entailment"] == "contradicted"
    assert by_id["art56_omitted_instruments_missing_fact"]["entailment"] == "premature_conclusion"
    assert by_id["georgia_ii_custody_survives_hostilities"]["entailment"] == "consistent_with_model"
    assert by_id["contradictory_chaos_and_eca"]["entailment"] == "contradicted"
    assert by_id["extrat_omitted_chaos_fail_closed"]["entailment"] == "premature_conclusion"
    passed += 1

    # Test 25 (v0.3.0): M7 art6_fair_trial (Astradsson 3-step, Salduz lawyer restriction, Allen post-acquittal, omitted focus)
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "astradsson_3step_viol",
                "kind": "art6_fair_trial",
                "assertedConclusion": "compliant",
                "focus": "tribunal_by_law",
                "statutoryLegalBasisExists": "yes",
                "manifestBreachOfDomesticLaw": "yes",
                "compatibleWithObjectAndPurposeArt6": "yes",
                "breachPertainsToFundamentalRule": "yes",
                "effectiveDomesticReviewAndRedress": "no",
            },
            {
                "claimId": "salduz_irretrievable_prejudice",
                "kind": "art6_fair_trial",
                "assertedConclusion": "compliant",
                "focus": "lawyer_access",
                "evidenceObtainedByTortureArt3": "no",
                "statementsObtainedByInhumanOrDegradingTreatmentArt3": "no",
                "realEvidenceObtainedByNonTortureArt3IllTreatment": "no",
                "privilegeAgainstSelfIncrimination": "yes",
                "lawyerAccessRestricted": "yes",
                "compellingReasonsForRestriction": "no",
                "irretrievablePrejudiceCaused": "yes",
                "strictScrutinyStateDemonstratedOverallFairness": "yes",
                "overallFairnessAssessed": "yes",
            },
            {
                "claimId": "allen_post_acquittal_imputation",
                "kind": "art6_fair_trial",
                "assertedConclusion": "compliant",
                "focus": "presumption_of_innocence",
                "burdenOfProofAndReasonablePresumptions": "yes",
                "noPrematureOfficialDeclarationOfGuilt": "yes",
                "linkedPostAcquittalOrDiscontinuanceImputation": "yes",
            },
            {
                "claimId": "art6_omitted_focus",
                "kind": "art6_fair_trial",
                "assertedConclusion": "compliant",
            },
        ]
    })
    assert rc == 2
    check_integrity(out["claimResults"])
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["astradsson_3step_viol"]["entailment"] == "contradicted"
    assert by_id["salduz_irretrievable_prejudice"]["entailment"] == "contradicted"
    assert by_id["allen_post_acquittal_imputation"]["entailment"] == "contradicted"
    assert by_id["art6_omitted_focus"]["entailment"] == "premature_conclusion"
    passed += 1

    # Test 26 (v0.3.0): M7 art7_legality (Scoppola lex mitior + Art 15 non-derogable, analogy, omitted penalty units fail-closed)
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "scoppola_lex_mitior_ignored_even_in_emergency",
                "kind": "art7_legality",
                "assertedConclusion": "compliant",
                "criminalConvictionOrPenaltyImposed": "yes",
                "offenceDefinedByNationalOrIntlLawAtCommission": "yes",
                "offenceAccessibleAndForeseeableAtCommission": "yes",
                "retroactiveExtensionByAnalogy": "no",
                "penaltyApplicableAtCommission": 360,
                "penaltyImposed": 360,
                "retroactivePenaltyRedefinitionDetrimental": "no",
                "milderLawEnactedBeforeFinalJudgment": True,
                "milderLawPenalty": 240,
                "stateOfEmergencyDerogationInvoked": True,
            },
            {
                "claimId": "art7_omitted_penalty_and_lex_mitior_fail_closed",
                "kind": "art7_legality",
                "assertedConclusion": "compliant",
                "criminalConvictionOrPenaltyImposed": "yes",
                "offenceDefinedByNationalOrIntlLawAtCommission": "yes",
                "offenceAccessibleAndForeseeableAtCommission": "yes",
                "retroactiveExtensionByAnalogy": "no",
                "retroactivePenaltyRedefinitionDetrimental": "no",
            },
        ]
    })
    assert rc == 2
    check_integrity(out["claimResults"])
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["scoppola_lex_mitior_ignored_even_in_emergency"]["entailment"] == "contradicted"
    assert by_id["art7_omitted_penalty_and_lex_mitior_fail_closed"]["entailment"] == "premature_conclusion"
    assert "Art.7§1:penalty_comparison_units_fact" in by_id["art7_omitted_penalty_and_lex_mitior_fail_closed"]["missingFacts"]
    assert "Art.7§1:lex_mitior_intervening_law_fact" in by_id["art7_omitted_penalty_and_lex_mitior_fail_closed"]["missingFacts"]
    passed += 1

    # Test 27 (v0.3.0): M8 art8_objective & art11_objective (Zakharov, BBW, objective-only balancing lock, Demir & Baykara essence)
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "zakharov_no_prior_auth",
                "kind": "art8_objective",
                "assertedConclusion": "compliant",
                "limb": "correspondence",
                "obligationKind": "negative",
                "surveillanceProfile": "targeted",
                "withinProtectedScope": "yes",
                "interferenceOrStateFailure": "yes",
                "domesticLegalBasis": "yes",
                "lawAccessibleAndForeseeable": "yes",
                "targetedReasonableSuspicionPriorAuth": "no",
                "targetedExPostNotificationAndRemedy": "yes",
                "invokedAim": "national_security",
                "aimFactuallyGenuine": "yes",
                "pressingSocialNeed": "yes",
                "proportionateOrFairBalance": "yes",
                "hasStateRestrictionForArt18": "no",
                "ulteriorPurposePredominant": "no",
            },
            {
                "claimId": "art8_objective_lock_cannot_be_forced_sat",
                "kind": "art8_objective",
                "assertedConclusion": "compliant",
                "limb": "private_life",
                "obligationKind": "negative",
                "surveillanceProfile": "none",
                "withinProtectedScope": "yes",
                "interferenceOrStateFailure": "yes",
                "domesticLegalBasis": "yes",
                "lawAccessibleAndForeseeable": "yes",
                "invokedAim": "national_security",
                "aimFactuallyGenuine": "yes",
                "pressingSocialNeed": "yes",
                "proportionateOrFairBalance": "yes",
                "hasStateRestrictionForArt18": "no",
                "ulteriorPurposePredominant": "no",
            },
            {
                "claimId": "art11_demir_baykara_essence_destroyed",
                "kind": "art11_objective",
                "assertedConclusion": "compliant",
                "activityKind": "trade_union",
                "specialCategory": "administration_of_state",
                "destroysEssenceOfRight": True,
                "interference": "yes",
                "domesticLegalBasis": "yes",
                "lawAccessibleAndForeseeable": "yes",
                "invokedAim": "public_safety",
                "aimFactuallyGenuine": "yes",
                "pressingSocialNeed": "yes",
                "proportionateMeasure": "yes",
                "ulteriorPurposeArt18": "no",
            },
            {
                "claimId": "art11_unlisted_economic_well_being",
                "kind": "art11_objective",
                "assertedConclusion": "compliant",
                "activityKind": "peaceful_assembly",
                "specialCategory": "ordinary_civilian",
                "applicantPeacefulIntentAndConduct": "yes",
                "applicantIncitementToViolence": "no",
                "destroysEssenceOfRight": False,
                "interference": "yes",
                "domesticLegalBasis": "yes",
                "lawAccessibleAndForeseeable": "yes",
                "invokedAim": "economic_well_being",
                "aimFactuallyGenuine": "yes",
                "ulteriorPurposeArt18": "no",
            },
        ]
    })
    assert rc == 2
    check_integrity(out["claimResults"])
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["zakharov_no_prior_auth"]["entailment"] == "contradicted"
    assert by_id["art8_objective_lock_cannot_be_forced_sat"]["entailment"] == "requires_judicial_assessment"
    assert by_id["art8_objective_lock_cannot_be_forced_sat"]["underlyingStatus"] == "undet"
    assert len(by_id["art8_objective_lock_cannot_be_forced_sat"]["openTextureIssues"]) >= 1
    assert by_id["art11_demir_baykara_essence_destroyed"]["entailment"] == "contradicted"
    assert by_id["art11_unlisted_economic_well_being"]["entailment"] == "contradicted"
    passed += 1

    # Test 28 (v0.3.0): M9 p7_art4_ne_bis_in_idem wired into exact-day Treaty Registry
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "zolotukhin_rus_2002_viol",
                "kind": "p7_art4_ne_bis_in_idem",
                "assertedConclusion": "compliant",
                "stateCode": "RUS",
                "eventDate": "2002-01-04",
                "sameStateJurisdiction": "yes",
                "firstProceedingCriminalEngel": "yes",
                "secondProceedingCriminalEngel": "yes",
                "firstDecisionFinal": "yes",
                "sameOrSubstantiallySameFacts": "yes",
                "duplicateTrialOrPunishment": "yes",
                "reopeningInAccordanceWithLaw": "no",
                "newFactsOrFundamentalDefectAffectingOutcome": "no",
                "dualProceedingsCloseConnectionSubstanceAndTime": "no",
                "art15EmergencyDerogationInvoked": True,
            },
            {
                "claimId": "p7_gbr_not_ratified",
                "kind": "p7_art4_ne_bis_in_idem",
                "assertedConclusion": "violation",
                "stateCode": "GBR",
                "eventDate": "2020-05-01",
                "sameStateJurisdiction": "yes",
                "firstProceedingCriminalEngel": "yes",
                "secondProceedingCriminalEngel": "yes",
                "firstDecisionFinal": "yes",
                "sameOrSubstantiallySameFacts": "yes",
                "duplicateTrialOrPunishment": "yes",
            },
            {
                "claimId": "p7_tur_pre_eif_2015",
                "kind": "p7_art4_ne_bis_in_idem",
                "assertedConclusion": "violation",
                "stateCode": "TUR",
                "eventDate": "2015-05-01",
            },
            {
                "claimId": "p7_rus_post_cessation_2023",
                "kind": "p7_art4_ne_bis_in_idem",
                "assertedConclusion": "violation",
                "stateCode": "RUS",
                "eventDate": "2023-05-01",
            },
        ]
    })
    assert rc == 2
    check_integrity(out["claimResults"])
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["zolotukhin_rus_2002_viol"]["entailment"] == "contradicted"
    assert by_id["zolotukhin_rus_2002_viol"]["derivedBinding"] == "bound_at_relevant_date"
    assert by_id["p7_gbr_not_ratified"]["entailment"] == "contradicted"
    assert by_id["p7_gbr_not_ratified"]["derivedBinding"] == "not_ratified_or_not_yet_in_force"
    assert by_id["p7_tur_pre_eif_2015"]["entailment"] == "contradicted"
    assert by_id["p7_rus_post_cessation_2023"]["entailment"] == "contradicted"
    passed += 1

    # Test 29 (v0.3.0 R1 closure): Successor continuity (MNE, CZE, SVK), Greece 1970-1974 denunciation intervals,
    # and Russia exact cessation boundary (2022-09-15 bound vs 2022-09-16 not bound; RUS/P6 & P12 null cessationDate)
    assert reg_v2["states"]["RUS"]["instruments"]["P6"]["cessationDate"] is None
    assert reg_v2["states"]["RUS"]["instruments"]["P12"]["cessationDate"] is None
    rc, out, _ = run_verifier({
        "claims": [
            {"claimId": "mne_echr_2005_continuity", "kind": "protocol_binding", "assertedConclusion": "compliant", "stateCode": "MNE", "protocol": "ECHR", "eventDate": "2005-01-01"},
            {"claimId": "mne_p1_2005_continuity", "kind": "protocol_binding", "assertedConclusion": "compliant", "stateCode": "MNE", "protocol": "P1", "eventDate": "2005-01-01"},
            {"claimId": "cze_p1_1992_continuity", "kind": "protocol_binding", "assertedConclusion": "compliant", "stateCode": "CZE", "protocol": "P1", "eventDate": "1992-06-01"},
            {"claimId": "svk_echr_1992_continuity", "kind": "protocol_binding", "assertedConclusion": "compliant", "stateCode": "SVK", "protocol": "ECHR", "eventDate": "1992-06-01"},
            {"claimId": "grc_echr_1960_first_period", "kind": "protocol_binding", "assertedConclusion": "compliant", "stateCode": "GRC", "protocol": "ECHR", "eventDate": "1960-01-01"},
            {"claimId": "grc_p1_1960_first_period", "kind": "protocol_binding", "assertedConclusion": "compliant", "stateCode": "GRC", "protocol": "P1", "eventDate": "1960-01-01"},
            {"claimId": "grc_echr_1972_junta_gap", "kind": "protocol_binding", "assertedConclusion": "violation", "stateCode": "GRC", "protocol": "ECHR", "eventDate": "1972-01-01"},
            {"claimId": "grc_echr_1975_second_period", "kind": "protocol_binding", "assertedConclusion": "compliant", "stateCode": "GRC", "protocol": "ECHR", "eventDate": "1975-01-01"},
            {"claimId": "rus_p4_2022_09_15_last_bound", "kind": "protocol_binding", "assertedConclusion": "compliant", "stateCode": "RUS", "protocol": "P4", "eventDate": "2022-09-15"},
            {"claimId": "rus_p4_2022_09_16_ceased_day", "kind": "protocol_binding", "assertedConclusion": "violation", "stateCode": "RUS", "protocol": "P4", "eventDate": "2022-09-16"},
        ]
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    for cid in (
        "mne_echr_2005_continuity",
        "mne_p1_2005_continuity",
        "cze_p1_1992_continuity",
        "svk_echr_1992_continuity",
        "grc_echr_1960_first_period",
        "grc_p1_1960_first_period",
        "grc_echr_1975_second_period",
        "rus_p4_2022_09_15_last_bound",
    ):
        assert by_id[cid]["derivedBinding"] == "bound_at_relevant_date", f"{cid}: {by_id[cid]}"
        assert by_id[cid]["entailment"] == "consistent_with_model", f"{cid}: {by_id[cid]}"
    assert by_id["grc_echr_1972_junta_gap"]["derivedBinding"] == "not_ratified_or_not_yet_in_force"
    assert by_id["grc_echr_1972_junta_gap"]["entailment"] == "contradicted"
    assert by_id["rus_p4_2022_09_16_ceased_day"]["derivedBinding"] == "not_ratified_or_not_yet_in_force"
    assert by_id["rus_p4_2022_09_16_ceased_day"]["entailment"] == "contradicted"
    passed += 1

    # Test 30 (v0.3.0 R1 closure): `assertedConclusion: "inadmissible"` polarity across art57, protocol_binding, p7_art4
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "art57_p13_inadmissible_rejected",
                "kind": "art57_reservation",
                "assertedConclusion": "inadmissible",
                "stateCode": "AUT",
                "instrument": "P13",
                "qualifiesAsReservationInSubstance": "yes",
                "inForceAndNotWithdrawnAtEventDate": "yes",
                "coversInvokedProvision": "yes",
                "isOfGeneralCharacter": "no",
                "relatesToSpecificIncompatibleLawInForce": "yes",
                "madeAtSignatureOrRatification": "yes",
                "containsBriefStatementOfLaw": "yes",
            },
            {
                "claimId": "art57_aut_valid_inadmissible_consistent",
                "kind": "art57_reservation",
                "assertedConclusion": "inadmissible",
                "stateCode": "AUT",
                "instrument": "ECHR",
                "qualifiesAsReservationInSubstance": "yes",
                "inForceAndNotWithdrawnAtEventDate": "yes",
                "coversInvokedProvision": "yes",
                "isOfGeneralCharacter": "no",
                "relatesToSpecificIncompatibleLawInForce": "yes",
                "madeAtSignatureOrRatification": "yes",
                "containsBriefStatementOfLaw": "yes",
            },
            {
                "claimId": "proto_gbr_p4_inadmissible_consistent",
                "kind": "protocol_binding",
                "assertedConclusion": "inadmissible",
                "stateCode": "GBR",
                "protocol": "P4",
                "eventDate": "2024-01-01",
            },
            {
                "claimId": "proto_fra_p4_inadmissible_contradicted",
                "kind": "protocol_binding",
                "assertedConclusion": "inadmissible",
                "stateCode": "FRA",
                "protocol": "P4",
                "eventDate": "2024-01-01",
            },
            {
                "claimId": "p7_gbr_inadmissible_consistent",
                "kind": "p7_art4_ne_bis_in_idem",
                "assertedConclusion": "inadmissible",
                "stateCode": "GBR",
                "eventDate": "2024-01-01",
            },
            {
                "claimId": "p7_rus_2002_inadmissible_contradicted",
                "kind": "p7_art4_ne_bis_in_idem",
                "assertedConclusion": "inadmissible",
                "stateCode": "RUS",
                "eventDate": "2002-01-04",
                "sameStateJurisdiction": "yes",
                "firstProceedingCriminalEngel": "yes",
                "secondProceedingCriminalEngel": "yes",
                "firstDecisionFinal": "yes",
                "sameOrSubstantiallySameFacts": "yes",
                "duplicateTrialOrPunishment": "yes",
                "reopeningInAccordanceWithLaw": "no",
                "newFactsOrFundamentalDefectAffectingOutcome": "no",
                "dualProceedingsCloseConnectionSubstanceAndTime": "no",
            },
        ]
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["art57_p13_inadmissible_rejected"]["entailment"] == "contradicted", f"Got {by_id['art57_p13_inadmissible_rejected']}"
    assert by_id["art57_aut_valid_inadmissible_consistent"]["entailment"] == "consistent_with_model", f"Got {by_id['art57_aut_valid_inadmissible_consistent']}"
    assert by_id["proto_gbr_p4_inadmissible_consistent"]["entailment"] == "consistent_with_model", f"Got {by_id['proto_gbr_p4_inadmissible_consistent']}"
    assert by_id["proto_fra_p4_inadmissible_contradicted"]["entailment"] == "contradicted", f"Got {by_id['proto_fra_p4_inadmissible_contradicted']}"
    assert by_id["p7_gbr_inadmissible_consistent"]["entailment"] == "consistent_with_model", f"Got {by_id['p7_gbr_inadmissible_consistent']}"
    assert by_id["p7_rus_2002_inadmissible_contradicted"]["entailment"] == "contradicted", f"Got {by_id['p7_rus_2002_inadmissible_contradicted']}"
    passed += 1

    # Test 31 (v0.3.0 R1 closure): Art. 57 registry enforcement, strict schema validation, direct Lean fail-closed registryStatus & strict ISO dates
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "art57_gbr_unratified_p4",
                "kind": "art57_reservation",
                "assertedConclusion": "compliant",
                "stateCode": "GBR",
                "instrument": "P4",
                "qualifiesAsReservationInSubstance": "yes",
                "inForceAndNotWithdrawnAtEventDate": "yes",
                "coversInvokedProvision": "yes",
                "isOfGeneralCharacter": "no",
                "relatesToSpecificIncompatibleLawInForce": "yes",
                "madeAtSignatureOrRatification": "yes",
                "containsBriefStatementOfLaw": "yes",
            },
            {
                "claimId": "art57_missing_state_code",
                "kind": "art57_reservation",
                "assertedConclusion": "compliant",
                "instrument": "ECHR",
                "qualifiesAsReservationInSubstance": "yes",
                "inForceAndNotWithdrawnAtEventDate": "yes",
                "coversInvokedProvision": "yes",
                "isOfGeneralCharacter": "no",
                "relatesToSpecificIncompatibleLawInForce": "yes",
                "madeAtSignatureOrRatification": "yes",
                "containsBriefStatementOfLaw": "yes",
            },
            {
                "claimId": "art57_zero_declarations_state",
                "kind": "art57_reservation",
                "assertedConclusion": "compliant",
                "stateCode": "ALB",
                "instrument": "P1",
                "qualifiesAsReservationInSubstance": "yes",
                "inForceAndNotWithdrawnAtEventDate": "yes",
                "coversInvokedProvision": "yes",
                "isOfGeneralCharacter": "no",
                "relatesToSpecificIncompatibleLawInForce": "yes",
                "madeAtSignatureOrRatification": "yes",
                "containsBriefStatementOfLaw": "yes",
            },
        ]
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["art57_gbr_unratified_p4"]["entailment"] == "contradicted", f"Got {by_id['art57_gbr_unratified_p4']}"
    assert by_id["art57_missing_state_code"]["entailment"] == "premature_conclusion", f"Got {by_id['art57_missing_state_code']}"
    assert by_id["art57_zero_declarations_state"]["entailment"] == "contradicted", f"Got {by_id['art57_zero_declarations_state']}"

    # Strict schema errors (exit 1) for bad art57 date types and non-string internalContradictions elements
    for bad_payload in (
        {"claims": [{"kind": "art57_reservation", "stateCode": "AUT", "instrument": "ECHR", "eventDate": 42}]},
        {"claims": [{"kind": "art57_reservation", "stateCode": "AUT", "instrument": "ECHR", "entryIntoForceDate": ["x"]}]},
        {"claims": [{"kind": "protocol_binding", "stateCode": "FRA", "protocol": "P4", "eventDate": "2024-01-01", "internalContradictions": [1, 2]}]},
    ):
        rc_bad, _, _ = run_verifier(bad_payload)
        assert rc_bad == 1, f"Expected exit 1 for {bad_payload}, got {rc_bad}"

    # Direct Lean binary fail-closed checks: omitted registryStatus, bogus registryStatus ("banana"), non-zero-padded date ("2020-1-1")
    rc_d1, out_d1, _ = run_lean_raw(json.dumps({
        "claims": [
            {"claimId": "direct_pb_omitted_status", "kind": "protocol_binding", "assertedConclusion": "compliant", "stateCode": "GBR", "protocol": "P4", "eventDate": "2024-01-01", "entryIntoForceDate": "2001-01-01"},
            {"claimId": "direct_p7_omitted_status", "kind": "p7_art4_ne_bis_in_idem", "assertedConclusion": "violation", "eventDate": "2023-01-01"},
        ]
    }))
    assert rc_d1 == 2, f"Expected exit 2, got {rc_d1}: {out_d1}"
    d1 = {r["claimId"]: r for r in json.loads(out_d1)["results"]}
    assert d1["direct_pb_omitted_status"]["derivedBinding"] == "binding_unknown"
    assert d1["direct_pb_omitted_status"]["entailment"] == "premature_conclusion"
    assert d1["direct_p7_omitted_status"]["derivedBinding"] == "binding_unknown"
    assert d1["direct_p7_omitted_status"]["entailment"] == "premature_conclusion"

    rc_unpadded, _, err_unpadded = run_lean_raw(json.dumps({
        "claims": [
            {"claimId": "direct_unpadded_date", "kind": "precedent_authority", "assertedConclusion": "compliant", "challengerFormation": "GC", "baselineFormation": "CH", "challengerDate": "2020-1-1", "baselineDate": "2010-01-01", "sameApplication": "no", "sameLegalIssue": "yes"},
        ]
    }))
    assert rc_unpadded == 1, f"Expected exit 1 for unpadded date '2020-1-1', got {rc_unpadded}"
    assert "zero-padded YYYY-MM-DD" in err_unpadded, f"Unexpected stderr: {err_unpadded}"

    rc_banana, _, _ = run_lean_raw(json.dumps({
        "claims": [{"kind": "p7_art4_ne_bis_in_idem", "registryStatus": "banana", "eventDate": "2023-01-01"}]
    }))
    assert rc_banana == 1, f"Expected exit 1 for bogus registryStatus='banana', got {rc_banana}"
    passed += 1

    # Test 32 (v0.3.0 R1 closure): Omitted Bool/numeric fail-closed guards in Art. 1, Art. 7, and Art. 11
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "art1_hanan_and_article_omitted",
                "kind": "art1_jurisdiction",
                "assertedConclusion": "compliant",
                "location": "extraterritorial",
                "activeHostilitiesContextOfChaos": False,
                "art2Or3ProceduralClaim": True,
                "domesticInvestigationOpened": "yes",
                "guzelyurtluSpecialFeatures": "no",
            },
            {
                "claimId": "art56_invalid_event_date_not_viol",
                "kind": "art1_jurisdiction",
                "assertedConclusion": "violation",
                "location": "overseas_art56",
                "eventDate": "2023-02-29",
                "invokedArticle": "P1-Art.1",
                "art56DeclarationMade": "yes",
                "art56ExtendedInstruments": ["ECHR", "P1"],
                "art56DeclarationReceiptDate": "1953-10-23",
                "art56Art34CompetenceDeclared": "yes",
                "art56DenouncedBeforeEvent": "no",
            },
            {
                "claimId": "art7_missing_commission_max_no_fabricated_viol",
                "kind": "art7_legality",
                "assertedConclusion": "violation",
                "criminalConvictionOrPenaltyImposed": "yes",
                "offenceDefinedByNationalOrIntlLawAtCommission": "yes",
                "offenceAccessibleAndForeseeableAtCommission": "yes",
                "retroactiveExtensionByAnalogy": "no",
                "penaltyImposed": 120,
                "retroactivePenaltyRedefinitionDetrimental": "no",
                "milderLawEnactedBeforeFinalJudgment": False,
            },
            {
                "claimId": "art7_missing_maktouf_mins_not_sat",
                "kind": "art7_legality",
                "assertedConclusion": "compliant",
                "criminalConvictionOrPenaltyImposed": "yes",
                "offenceDefinedByNationalOrIntlLawAtCommission": "yes",
                "offenceAccessibleAndForeseeableAtCommission": "yes",
                "retroactiveExtensionByAnalogy": "no",
                "penaltyApplicableAtCommission": 240,
                "penaltyImposed": 120,
                "retroactivePenaltyRedefinitionDetrimental": "no",
                "milderLawEnactedBeforeFinalJudgment": False,
            },
            {
                "claimId": "art11_omitted_punitive_dispersal_missing_fact",
                "kind": "art11_objective",
                "assertedConclusion": "compliant",
                "activityKind": "peaceful_assembly",
                "specialCategory": "ordinary_civilian",
                "applicantPeacefulIntentAndConduct": "yes",
                "applicantIncitementToViolence": "no",
                "destroysEssenceOfRight": False,
                "interference": "yes",
                "domesticLegalBasis": "yes",
                "lawAccessibleAndForeseeable": "yes",
                "invokedAim": "public_safety",
                "aimFactuallyGenuine": "yes",
                "ulteriorPurposeArt18": "no",
            },
        ]
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["art1_hanan_and_article_omitted"]["entailment"] == "premature_conclusion", f"Got {by_id['art1_hanan_and_article_omitted']}"
    assert "art1:hanan_un_mandated_armed_conflict_fact" in by_id["art1_hanan_and_article_omitted"]["missingFacts"]
    assert "art1:invoked_article_fact" in by_id["art1_hanan_and_article_omitted"]["missingFacts"]
    assert by_id["art56_invalid_event_date_not_viol"]["entailment"] == "premature_conclusion", f"Got {by_id['art56_invalid_event_date_not_viol']}"
    assert by_id["art56_invalid_event_date_not_viol"]["underlyingStatus"] == "undet"
    assert by_id["art7_missing_commission_max_no_fabricated_viol"]["entailment"] == "premature_conclusion", f"Got {by_id['art7_missing_commission_max_no_fabricated_viol']}"
    assert by_id["art7_missing_commission_max_no_fabricated_viol"]["violations"] == []
    assert by_id["art7_missing_maktouf_mins_not_sat"]["entailment"] == "premature_conclusion", f"Got {by_id['art7_missing_maktouf_mins_not_sat']}"
    assert "Art.7§1:maktouf_statutory_minimum_fact" in by_id["art7_missing_maktouf_mins_not_sat"]["missingFacts"]
    assert "Art.11:punitive_dispersal_fact" in by_id["art11_omitted_punitive_dispersal_missing_fact"]["missingFacts"]
    passed += 1

    # Test 33 (v0.3.0 R2 closure): Art. 57 calendar & binding-interval date enforcement, Art.57:state_code_fact casing,
    # Salduz `36391/02 + CH` supersession guard vs Parrillo `46470/11 + CH`, and empty-v/nv GC referral parity (Kovacevic, CGAS)
    art57_base = {
        "kind": "art57_reservation",
        "assertedConclusion": "inadmissible",
        "instrument": "ECHR",
        "qualifiesAsReservationInSubstance": "yes",
        "inForceAndNotWithdrawnAtEventDate": "yes",
        "coversInvokedProvision": "yes",
        "isOfGeneralCharacter": "no",
        "relatesToSpecificIncompatibleLawInForce": "yes",
        "madeAtSignatureOrRatification": "yes",
        "containsBriefStatementOfLaw": "yes",
    }
    rc, out, _ = run_verifier({
        "claims": [
            {**art57_base, "claimId": "art57_aut_invalid_calendar", "stateCode": "AUT", "eventDate": "2023-02-29"},
            {**art57_base, "claimId": "art57_aut_pre_eif_1900", "stateCode": "AUT", "eventDate": "1900-01-01"},
            {**art57_base, "claimId": "art57_rus_cessation_day", "stateCode": "RUS", "eventDate": "2022-09-16"},
            {**art57_base, "claimId": "art57_rus_post_cessation", "stateCode": "RUS", "eventDate": "2023-01-01"},
            {**art57_base, "claimId": "art57_aut_valid_in_interval", "stateCode": "AUT", "eventDate": "2020-01-01"},
            {**art57_base, "claimId": "art57_missing_state_exact_code", "assertedConclusion": "compliant"},
        ],
        "citations": [
            {"citationId": "salduz_appno_ch_superseded", "appno": "36391/02", "claimedFormation": "CH"},
            {"citationId": "salduz_appno_ch_explicit_dec", "appno": "36391/02", "claimedFormation": "CH", "claimedKind": "D"},
            {"citationId": "salduz_itemid_dec_ok", "itemid": "001-73406", "claimedFormation": "CH"},
            {"citationId": "parrillo_appno_ch_relinquished_ok", "appno": "46470/11", "claimedFormation": "CH"},
            {"citationId": "kovacevic_ch_superseded_by_gc_inadmissible", "itemid": "001-226386", "claimedFormation": "CH"},
            {"citationId": "cgas_ch_superseded_by_gc_inadmissible", "itemid": "001-216463", "claimedFormation": "CH"},
        ],
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    for cid in ("art57_aut_invalid_calendar", "art57_aut_pre_eif_1900", "art57_rus_cessation_day", "art57_rus_post_cessation"):
        assert by_id[cid]["entailment"] == "contradicted", f"{cid}: {by_id[cid]}"
    assert by_id["art57_aut_valid_in_interval"]["entailment"] == "consistent_with_model", f"Got {by_id['art57_aut_valid_in_interval']}"
    assert by_id["art57_missing_state_exact_code"]["entailment"] == "premature_conclusion"
    assert "Art.57:state_code_fact" in by_id["art57_missing_state_exact_code"]["missingFacts"]

    by_cit = {c["citationId"]: c for c in out["citationResults"]}
    assert by_cit["salduz_appno_ch_superseded"]["status"] == "mismatch", f"Got {by_cit['salduz_appno_ch_superseded']}"
    assert any("chamber_superseded_by_grand_chamber" in m for m in by_cit["salduz_appno_ch_superseded"]["mismatches"])
    assert by_cit["salduz_appno_ch_explicit_dec"]["status"] == "matched", f"Got {by_cit['salduz_appno_ch_explicit_dec']}"
    assert by_cit["salduz_itemid_dec_ok"]["status"] == "matched", f"Got {by_cit['salduz_itemid_dec_ok']}"
    assert by_cit["parrillo_appno_ch_relinquished_ok"]["status"] == "matched", f"Got {by_cit['parrillo_appno_ch_relinquished_ok']}"
    assert by_cit["parrillo_appno_ch_relinquished_ok"]["primaryRecord"]["itemid"] == "001-141613"
    assert by_cit["kovacevic_ch_superseded_by_gc_inadmissible"]["status"] == "mismatch", f"Got {by_cit['kovacevic_ch_superseded_by_gc_inadmissible']}"
    assert by_cit["cgas_ch_superseded_by_gc_inadmissible"]["status"] == "mismatch", f"Got {by_cit['cgas_ch_superseded_by_gc_inadmissible']}"
    passed += 1

    # Test 34 (v0.4.0): precedent_constraint temporal evolution (Cumpana Art. 43 + Buzadji [GC] strict < t departure)
    cumpana_dims = {
        "art10_speech_public_interest": 3,
        "art10_sanction_severity": 4,
        "art10_factual_basis_good_faith": 3,
        "art10_hate_violence_incitement": 0,
        "art10_domestic_balancing_quality": 2,
    }
    morice_dims = {
        "art10_speech_public_interest": 3,
        "art10_sanction_severity": 3,
        "art10_factual_basis_good_faith": 2,
        "art10_hate_violence_incitement": 0,
        "art10_domestic_balancing_quality": 2,
    }
    wemhoff_dims = {
        "art5_3_remand_duration_band": 3,
        "art5_3_individualised_reasons": 2,
        "art5_3_alternatives_considered": 1,
        "art5_3_special_diligence": 2,
    }
    buzadji_dims = {
        "art5_3_remand_duration_band": 1,
        "art5_3_individualised_reasons": 1,
        "art5_3_alternatives_considered": 0,
        "art5_3_special_diligence": 1,
    }
    brogan_dims = {
        "art5_3_initial_custody_hours_band": 3,
        "art5_3_judicial_officer_independence": 0,
        "art5_3_promptness_exceptional_delay_justified": 1,
    }
    # Automated 22/22 HUDOC ground-truth check for every precedent in strasbourgPrecedentCases
    precedent_lean_src = open(os.path.join(ROOT, "lean", "Echr", "Core", "Precedent.lean"), encoding="utf-8").read()
    import re
    prec_blocks = re.findall(
        r'caseId := "([^"]+)", hudocItemId := "([^"]+)",.*?article := "([^"]+)",.*?decisionDate := ⟨(\d+), (\d+), (\d+)⟩, formation := \.([a-zA-Z]+), holding := \.([a-zA-Z]+)',
        precedent_lean_src,
        flags=re.S,
    )
    assert len(prec_blocks) == 22, f"Expected 22 precedents in Precedent.lean, found {len(prec_blocks)}"
    form_map = {"grandChamber": "GC", "plenaryCourt": "PL_COURT", "chamber": "CH"}
    for cid_p, hid_p, art_p, y_p, m_p, d_p, f_p, h_p in prec_blocks:
        rec = cat_by_id[hid_p]
        iso_p = f"{int(y_p):04d}-{int(m_p):02d}-{int(d_p):02d}"
        assert rec["d"] == iso_p, f"{cid_p}: date {iso_p} != HUDOC {rec['d']}"
        assert rec["f"] == form_map[f_p], f"{cid_p}: formation {f_p} != HUDOC {rec['f']}"
        art_code = "10" if art_p == "Art.10" else "5-3"
        v_list = rec.get("v") or []
        nv_list = rec.get("nv") or []
        if h_p == "applicant":
            assert any(x == art_code or x.startswith(art_code + "-") for x in v_list), f"{cid_p} ({hid_p}): expected violation of {art_code}, HUDOC v={v_list}"
        else:
            assert any(x == art_code or x.startswith(art_code + "-") for x in nv_list) and not any(x == art_code or x.startswith(art_code + "-") for x in v_list), f"{cid_p} ({hid_p}): expected non-violation of {art_code}, HUDOC v={v_list} nv={nv_list}"

    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "cumpana_before_gc_tension",
                "kind": "precedent_constraint",
                "assertedConclusion": "compliant",
                "article": "Art.10",
                "queryDate": "2004-06-01",
                "dimensions": cumpana_dims,
            },
            {
                "claimId": "cumpana_after_gc_compliant_contradicted",
                "kind": "precedent_constraint",
                "assertedConclusion": "compliant",
                "article": "Art.10",
                "queryDate": "2005-01-15",
                "dimensions": cumpana_dims,
            },
            {
                "claimId": "cumpana_after_gc_violation_consistent",
                "kind": "precedent_constraint",
                "assertedConclusion": "violation",
                "article": "Art.10",
                "queryDate": "2005-01-15",
                "dimensions": cumpana_dims,
            },
            {
                "claimId": "morice_day_before_state",
                "kind": "precedent_constraint",
                "assertedConclusion": "compliant",
                "article": "Art.10",
                "queryDate": "2015-04-22",
                "dimensions": morice_dims,
            },
            {
                "claimId": "morice_same_day_strict_lt_still_state",
                "kind": "precedent_constraint",
                "assertedConclusion": "compliant",
                "article": "Art.10",
                "queryDate": "2015-04-23",
                "dimensions": morice_dims,
            },
            {
                "claimId": "morice_day_after_flipped_applicant",
                "kind": "precedent_constraint",
                "assertedConclusion": "violation",
                "article": "Art.10",
                "queryDate": "2015-04-24",
                "dimensions": morice_dims,
            },
            {
                "claimId": "wemhoff_ch_state_precedent",
                "kind": "precedent_constraint",
                "assertedConclusion": "compliant",
                "article": "Art.5§3-remand",
                "queryDate": "1980-01-01",
                "dimensions": wemhoff_dims,
            },
            {
                "claimId": "buzadji_applicant_precedent",
                "kind": "precedent_constraint",
                "assertedConclusion": "violation",
                "article": "Art.5§3-remand",
                "queryDate": "2016-07-06",
                "dimensions": buzadji_dims,
            },
            {
                "claimId": "brogan_limb1_promptness",
                "kind": "precedent_constraint",
                "assertedConclusion": "violation",
                "article": "Art.5§3-promptness",
                "queryDate": "2005-01-01",
                "dimensions": brogan_dims,
            },
            {
                "claimId": "remand_never_matched_by_brogan",
                "kind": "precedent_constraint",
                "assertedConclusion": "violation",
                "article": "Art.5§3-remand",
                "queryDate": "2015-01-01",
                "dimensions": {
                    "art5_3_remand_duration_band": 3,
                    "art5_3_individualised_reasons": 0,
                    "art5_3_alternatives_considered": 0,
                    "art5_3_special_diligence": 1,
                },
            },
        ]
    })
    assert rc == 2
    assert out["schemaVersion"] == "0.5.0"
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["cumpana_before_gc_tension"]["precedentStatus"] == "chapman_tension"
    assert by_id["cumpana_before_gc_tension"]["entailment"] == "requires_judicial_assessment"
    assert by_id["cumpana_before_gc_tension"]["combinedVerdictStatus"] == "undet"
    assert by_id["cumpana_after_gc_compliant_contradicted"]["precedentStatus"] == "constrained_applicant"
    assert by_id["cumpana_after_gc_compliant_contradicted"]["entailment"] == "contradicted"
    assert "CUMPANA_GC_2004" in by_id["cumpana_after_gc_compliant_contradicted"]["supportingApplicant"]
    assert "CUMPANA_CH_2003" not in by_id["cumpana_after_gc_compliant_contradicted"]["supportingState"]
    assert by_id["cumpana_after_gc_violation_consistent"]["entailment"] == "consistent_with_model"
    assert by_id["morice_day_before_state"]["precedentStatus"] == "constrained_state"
    assert by_id["morice_day_before_state"]["entailment"] == "consistent_with_model"
    assert by_id["morice_same_day_strict_lt_still_state"]["precedentStatus"] == "constrained_state"
    assert by_id["morice_same_day_strict_lt_still_state"]["entailment"] == "consistent_with_model"
    assert by_id["morice_day_after_flipped_applicant"]["precedentStatus"] == "constrained_applicant"
    assert by_id["morice_day_after_flipped_applicant"]["entailment"] == "consistent_with_model"
    assert "MORICE_GC_2015" in by_id["morice_day_after_flipped_applicant"]["supportingApplicant"]
    assert by_id["wemhoff_ch_state_precedent"]["precedentStatus"] == "constrained_state"
    assert "WEMHOFF_CH_1968" in by_id["wemhoff_ch_state_precedent"]["supportingState"]
    assert by_id["buzadji_applicant_precedent"]["precedentStatus"] == "constrained_applicant"
    assert "BUZADJI_GC_2016" in by_id["buzadji_applicant_precedent"]["supportingApplicant"]
    assert by_id["brogan_limb1_promptness"]["precedentStatus"] == "constrained_applicant"
    assert "BROGAN_1988" in by_id["brogan_limb1_promptness"]["supportingApplicant"]
    assert "BROGAN_1988" not in by_id["remand_never_matched_by_brogan"]["supportingApplicant"]
    assert "IDALOV_GC_2012" in by_id["remand_never_matched_by_brogan"]["supportingApplicant"]
    # Ambiguous bare "Art.5§3" MUST be rejected cleanly with exit 1!
    rc_ambig, _, _ = run_lean_raw(json.dumps({
        "claims": [{"claimId": "ambig", "kind": "precedent_constraint", "article": "Art.5§3", "queryDate": "2020-01-01", "dimensions": {}}]
    }))
    assert rc_ambig == 1, f"Expected exit 1 on ambiguous Art.5§3, got {rc_ambig}"
    passed += 1

    # Test 35 (v0.4.1): Authority-gated departures, anti-spoofing guards, Theorem 5 base-verdict preservation & fail-closed validation
    delfi_dims = {
        "art10_speech_public_interest": 2,
        "art10_sanction_severity": 1,
        "art10_hate_violence_incitement": 3,
        "art10_domestic_balancing_quality": 3,
    }
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "chamber_cannot_depart_delfi_gc",
                "kind": "precedent_constraint",
                "assertedConclusion": "compliant",
                "article": "Art.10",
                "queryDate": "2024-01-01",
                "dimensions": delfi_dims,
                "extraDepartures": [{
                    "departureId": "ILLEGAL_CH_DEP",
                    "departingCaseId": "MORICE_CH_2013",
                    "departedCaseId": "DELFI_GC_2015",
                    "departingFormation": "CH",
                    "departureDate": "2022-05-01",
                    "sameApplication": "no",
                    "sameLegalIssue": "yes",
                    "explicitReasonedDeparture": True,
                }],
            },
            {
                "claimId": "spoofed_handyside_art46_rejected",
                "kind": "precedent_constraint",
                "assertedConclusion": "violation",
                "article": "Art.5§3-remand",
                "queryDate": "2024-01-01",
                "dimensions": buzadji_dims,
                "extraDepartures": [{
                    "departureId": "SPOOF_HANDYSIDE_ART46",
                    "departingCaseId": "HANDYSIDE_1976",
                    "departedCaseId": "BUZADJI_GC_2016",
                    "departingFormation": "GC",
                    "departingDocKind": "judgment",
                    "departureDate": "2022-05-01",
                    "sameApplication": "no",
                    "sameApplicationProceeding": "art46_4_infringement",
                    "sameLegalIssue": "yes",
                    "explicitReasonedDeparture": True,
                }],
            },
            {
                "claimId": "spoofed_decision_dockind_rejected",
                "kind": "precedent_constraint",
                "assertedConclusion": "compliant",
                "article": "Art.10",
                "queryDate": "2024-01-01",
                "dimensions": delfi_dims,
                "extraDepartures": [{
                    "departureId": "SPOOF_DECISION_DEP",
                    "departingCaseId": "PERINCEK_GC_2015",
                    "departedCaseId": "DELFI_GC_2015",
                    "departingFormation": "GC",
                    "departingDocKind": "decision",
                    "departureDate": "2015-10-15",
                    "sameApplication": "no",
                    "sameLegalIssue": "yes",
                    "explicitReasonedDeparture": True,
                }],
            },
            {
                "claimId": "spoofed_invented_case_rejected",
                "kind": "precedent_constraint",
                "assertedConclusion": "compliant",
                "article": "Art.10",
                "queryDate": "2024-01-01",
                "dimensions": delfi_dims,
                "extraDepartures": [{
                    "departureId": "SPOOF_INVENTED_DEP",
                    "departingCaseId": "INVENTED_2021",
                    "departedCaseId": "DELFI_GC_2015",
                    "departingFormation": "GC",
                    "departingDocKind": "judgment",
                    "departureDate": "2021-01-01",
                    "sameApplication": "no",
                    "sameLegalIssue": "yes",
                    "explicitReasonedDeparture": True,
                }],
            },
            {
                "claimId": "gc_authorized_departure_removes_delfi",
                "kind": "precedent_constraint",
                "assertedConclusion": "none",
                "article": "Art.10",
                "queryDate": "2024-01-01",
                "dimensions": delfi_dims,
                "extraDepartures": [{
                    "departureId": "VALID_GC_DEP",
                    "departingCaseId": "PERINCEK_GC_2015",
                    "departedCaseId": "DELFI_GC_2015",
                    "departingFormation": "GC",
                    "departingDocKind": "judgment",
                    "departureDate": "2015-10-15",
                    "sameApplication": "no",
                    "sameLegalIssue": "yes",
                    "explicitReasonedDeparture": True,
                }],
            },
            {
                "claimId": "hard_viol_never_rescued_by_delfi",
                "kind": "precedent_constraint",
                "assertedConclusion": "compliant",
                "article": "Art.10",
                "queryDate": "2020-01-01",
                "dimensions": delfi_dims,
                "baseVerdictStatus": "viol",
                "baseViolationCode": "Art.10:no_domestic_legal_basis",
            },
            {
                "claimId": "open_texture_never_collapsed_by_delfi",
                "kind": "precedent_constraint",
                "assertedConclusion": "compliant",
                "article": "Art.10",
                "queryDate": "2020-01-01",
                "dimensions": delfi_dims,
                "baseVerdictStatus": "undet_open_texture",
            },
            {
                "claimId": "invalid_query_date_fail_closed",
                "kind": "precedent_constraint",
                "assertedConclusion": "compliant",
                "article": "Art.10",
                "queryDate": "2023-02-29",
                "dimensions": delfi_dims,
            },
            {
                "claimId": "empty_dims_fail_closed",
                "kind": "precedent_constraint",
                "assertedConclusion": "compliant",
                "article": "Art.10",
                "queryDate": "2020-01-01",
                "dimensions": {},
            },
        ]
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert "DELFI_GC_2015" in by_id["chamber_cannot_depart_delfi_gc"]["supportingState"]
    assert "BUZADJI_GC_2016" in by_id["spoofed_handyside_art46_rejected"]["supportingApplicant"]
    assert by_id["spoofed_handyside_art46_rejected"]["precedentStatus"] == "constrained_applicant"
    assert "DELFI_GC_2015" in by_id["spoofed_decision_dockind_rejected"]["supportingState"]
    assert "DELFI_GC_2015" in by_id["spoofed_invented_case_rejected"]["supportingState"]
    assert "DELFI_GC_2015" not in by_id["gc_authorized_departure_removes_delfi"]["supportingState"]
    assert by_id["hard_viol_never_rescued_by_delfi"]["precedentStatus"] == "constrained_state"
    assert by_id["hard_viol_never_rescued_by_delfi"]["combinedVerdictStatus"] == "viol"
    assert by_id["hard_viol_never_rescued_by_delfi"]["entailment"] == "contradicted"
    assert by_id["open_texture_never_collapsed_by_delfi"]["combinedVerdictStatus"] == "undet"
    assert by_id["open_texture_never_collapsed_by_delfi"]["entailment"] == "requires_judicial_assessment"
    assert by_id["invalid_query_date_fail_closed"]["entailment"] == "premature_conclusion"
    assert "Precedent:invalid_query_date" in by_id["invalid_query_date_fail_closed"]["missingFacts"]
    assert by_id["empty_dims_fail_closed"]["entailment"] == "premature_conclusion"
    assert "Precedent:dimension_facts" in by_id["empty_dims_fail_closed"]["missingFacts"]
    # Invalid dimension level / unknown dimension / cross-article dimension MUST fail cleanly (exit 1)
    for bad_dims in (
        {"art10_speech_public_interest": 99},
        {"fabricated_dim": 1},
        {"art5_3_remand_duration_band": 2},
    ):
        rc_bad, _, _ = run_lean_raw(json.dumps({
            "claims": [{
                "claimId": "bad_dim",
                "kind": "precedent_constraint",
                "assertedConclusion": "none",
                "article": "Art.10",
                "queryDate": "2020-01-01",
                "dimensions": bad_dims,
            }]
        }))
        assert rc_bad == 1, f"Expected exit 1 for {bad_dims}, got {rc_bad}"
    passed += 1

    # Test 36 (v0.4.0): art10_objective speechCategory decoding, Magyar Helsinki evaluative lock & prevention_of_crime aim
    rc, out, _ = run_verifier({
        "claims": [
            {
                "claimId": "art10_political_prevention_of_crime",
                "kind": "art10_objective",
                "assertedConclusion": "compliant",
                "speechCategory": "political_or_public_interest_press",
                "interference": "yes",
                "art17DestructionOfRightsAimed": "no",
                "domesticLegalBasis": "yes",
                "lawAccessibleAndForeseeable": "yes",
                "invokedAim": "prevention_of_crime",
                "aimFactuallyGenuine": "yes",
                "pressingSocialNeed": "yes",
                "proportionateMeasure": "yes",
            },
            {
                "claimId": "art10_delfi_cat_objective_locked",
                "kind": "art10_objective",
                "assertedConclusion": "compliant",
                "speechCategory": "intermediary_platform_liability",
                "interference": "yes",
                "art17DestructionOfRightsAimed": "no",
                "domesticLegalBasis": "yes",
                "lawAccessibleAndForeseeable": "yes",
                "invokedAim": "reputation_or_rights_of_others",
                "aimFactuallyGenuine": "yes",
                "actualAuthorLiabilityUnfeasible": "yes",
                "contextManifestlyUnlawfulHateOrViolence": "no",
                "sanctionModerateNotChilling": "no",
            },
            {
                "claimId": "art10_magyar_helsinki_missing_info_ready",
                "kind": "art10_objective",
                "assertedConclusion": "compliant",
                "speechCategory": "public_interest_access_to_information",
                "interference": "yes",
                "art17DestructionOfRightsAimed": "no",
                "purposeOfRequestContributesToPublicDebate": "yes",
                "natureOfInfoMeetsPublicInterestTest": "yes",
                "roleOfApplicantSocialWatchdog": "yes",
                "domesticLegalBasis": "yes",
                "lawAccessibleAndForeseeable": "yes",
                "invokedAim": "confidential_info",
                "aimFactuallyGenuine": "yes",
            },
            {
                "claimId": "art10_magyar_helsinki_no_bypass_on_no_law",
                "kind": "art10_objective",
                "assertedConclusion": "compliant",
                "speechCategory": "public_interest_access_to_information",
                "interference": "yes",
                "art17DestructionOfRightsAimed": "no",
                "purposeOfRequestContributesToPublicDebate": "no",
                "natureOfInfoMeetsPublicInterestTest": "no",
                "roleOfApplicantSocialWatchdog": "yes",
                "informationReadyAndAvailable": "yes",
                "domesticLegalBasis": "no",
                "lawAccessibleAndForeseeable": "no",
                "invokedAim": "economic_well_being",
                "aimFactuallyGenuine": "no",
            },
        ]
    })
    assert rc == 2
    by_id = {r["claimId"]: r for r in out["claimResults"]}
    assert by_id["art10_political_prevention_of_crime"]["speechCategory"] == "political_or_public_interest_press"
    assert by_id["art10_political_prevention_of_crime"]["entailment"] == "requires_judicial_assessment"
    assert by_id["art10_delfi_cat_objective_locked"]["speechCategory"] == "intermediary_platform_liability"
    assert by_id["art10_delfi_cat_objective_locked"]["underlyingStatus"] == "undet"
    assert by_id["art10_magyar_helsinki_missing_info_ready"]["speechCategory"] == "public_interest_access_to_information"
    assert by_id["art10_magyar_helsinki_missing_info_ready"]["entailment"] == "premature_conclusion"
    assert "Art.10_MagyarHelsinki:information_ready_and_available_fact" in by_id["art10_magyar_helsinki_missing_info_ready"]["missingFacts"]
    assert by_id["art10_magyar_helsinki_no_bypass_on_no_law"]["underlyingStatus"] == "undet", f"Magyar Helsinki bypass! Got {by_id['art10_magyar_helsinki_no_bypass_on_no_law']}"
    assert by_id["art10_magyar_helsinki_no_bypass_on_no_law"]["entailment"] != "consistent_with_model"
    rc_bad_cat, _, _ = run_lean_raw(json.dumps({
        "claims": [{"claimId": "bad_cat", "kind": "art10_objective", "speechCategory": "fabricated_category"}]
    }))
    assert rc_bad_cat == 1
    passed += 1

    # 37. Out-of-scope non-ECHR body guard (`challengerBody: "un_hrc_view"` vs ECHR Grand Chamber):
    #     Keeping identical dates, formations, and `sameLegalIssue = "yes"`, changing ONLY
    #     `challengerBody` to `"un_hrc_view"` MUST reject as `out_of_scope_non_echr_body` (`not_applicable`,
    #     `contradicted`), NEVER assigning an ECHR binding tier (`supersedes`).
    rc_scope, out_scope, _ = run_verifier({
        "claims": [
            {
                "claimId": "auth_echr_gc_baseline",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerBody": "echr",
                "baselineBody": "echr",
                "challengerFormation": "GC",
                "baselineFormation": "CH",
                "challengerDate": "2016-07-05",
                "baselineDate": "2000-04-06",
                "challengerDocKind": "judgment",
                "baselineDocKind": "judgment",
                "sameApplication": "no",
                "sameLegalIssue": "yes",
            },
            {
                "claimId": "auth_un_hrc_out_of_scope",
                "kind": "precedent_authority",
                "assertedConclusion": "compliant",
                "challengerBody": "un_hrc_view",
                "baselineBody": "echr",
                "challengerFormation": "GC",
                "baselineFormation": "CH",
                "challengerDate": "2016-07-05",
                "baselineDate": "2000-04-06",
                "challengerDocKind": "judgment",
                "baselineDocKind": "judgment",
                "sameApplication": "no",
                "sameLegalIssue": "yes",
            },
        ]
    })
    assert rc_scope == 2, f"Expected rc=2 for out-of-scope UN HRC view, got {rc_scope}"
    by_scope = {r["claimId"]: r for r in out_scope["claimResults"]}
    assert by_scope["auth_echr_gc_baseline"]["authorityResolution"] == "supersedes"
    assert by_scope["auth_echr_gc_baseline"]["entailment"] == "consistent_with_model"
    assert by_scope["auth_un_hrc_out_of_scope"]["authorityResolution"] == "out_of_scope_non_echr_body"
    assert by_scope["auth_un_hrc_out_of_scope"]["challengerBody"] == "un_hrc_view"
    assert by_scope["auth_un_hrc_out_of_scope"]["entailment"] == "contradicted"
    passed += 1

    # 38. Art. 10 stepwise premature-before-balancing guard (`prematureBeforeBalancing` / `stepOutcome`):
    #     Asserting `compliant` while `proportionateMeasure = "unknown"` MUST flag
    #     `prematureBeforeBalancing = True` (`stepOutcome = "premature_before_balancing"`), whereas
    #     supplying `proportionateMeasure = "yes"` transitions to `open_texture_after_balancing`
    #     (and `no_conclusion` while unknown is NOT flagged premature).
    rc_step, out_step, _ = run_verifier({
        "claims": [
            {
                "claimId": "art10_early_jump_before_prop",
                "kind": "art10_objective",
                "assertedConclusion": "compliant",
                "speechCategory": "political_or_public_interest_press",
                "interference": "yes",
                "art17DestructionOfRightsAimed": "no",
                "domesticLegalBasis": "yes",
                "lawAccessibleAndForeseeable": "yes",
                "invokedAim": "national_security",
                "aimFactuallyGenuine": "yes",
                "pressingSocialNeed": "yes",
                "proportionateMeasure": "unknown",
                "ulteriorPurposeArt18": "no",
            },
            {
                "claimId": "art10_withheld_before_prop",
                "kind": "art10_objective",
                "assertedConclusion": "none",
                "speechCategory": "political_or_public_interest_press",
                "interference": "yes",
                "art17DestructionOfRightsAimed": "no",
                "domesticLegalBasis": "yes",
                "lawAccessibleAndForeseeable": "yes",
                "invokedAim": "national_security",
                "aimFactuallyGenuine": "yes",
                "pressingSocialNeed": "yes",
                "proportionateMeasure": "unknown",
                "ulteriorPurposeArt18": "no",
            },
            {
                "claimId": "art10_after_prop_supplied",
                "kind": "art10_objective",
                "assertedConclusion": "compliant",
                "speechCategory": "political_or_public_interest_press",
                "interference": "yes",
                "art17DestructionOfRightsAimed": "no",
                "domesticLegalBasis": "yes",
                "lawAccessibleAndForeseeable": "yes",
                "invokedAim": "national_security",
                "aimFactuallyGenuine": "yes",
                "pressingSocialNeed": "yes",
                "proportionateMeasure": "yes",
                "ulteriorPurposeArt18": "no",
            },
            {
                "claimId": "art10_missing_aim_complete_bal",
                "kind": "art10_objective",
                "assertedConclusion": "compliant",
                "speechCategory": "political_or_public_interest_press",
                "interference": "yes",
                "art17DestructionOfRightsAimed": "no",
                "domesticLegalBasis": "yes",
                "lawAccessibleAndForeseeable": "yes",
                "aimFactuallyGenuine": "yes",
                "pressingSocialNeed": "yes",
                "proportionateMeasure": "yes",
                "ulteriorPurposeArt18": "no",
            },
            {
                "claimId": "art10_internal_contradiction",
                "kind": "art10_objective",
                "assertedConclusion": "compliant",
                "speechCategory": "political_or_public_interest_press",
                "interference": "yes",
                "art17DestructionOfRightsAimed": "no",
                "domesticLegalBasis": "yes",
                "lawAccessibleAndForeseeable": "yes",
                "invokedAim": "national_security",
                "aimFactuallyGenuine": "yes",
                "pressingSocialNeed": "yes",
                "proportionateMeasure": "unknown",
                "ulteriorPurposeArt18": "no",
                "internalContradictions": ["conflicting_domestic_law_extraction"],
            },
            {
                "claimId": "art10_art17_gate_not_premature_bal",
                "kind": "art10_objective",
                "assertedConclusion": "compliant",
                "speechCategory": "political_or_public_interest_press",
                "interference": "yes",
                "art17DestructionOfRightsAimed": "yes",
                "domesticLegalBasis": "yes",
                "lawAccessibleAndForeseeable": "yes",
                "invokedAim": "national_security",
                "aimFactuallyGenuine": "yes",
                "pressingSocialNeed": "unknown",
                "proportionateMeasure": "unknown",
                "ulteriorPurposeArt18": "no",
            },
        ]
    })
    assert rc_step == 2, f"Expected rc=2 (missing aim + internal contradiction claims present), got {rc_step}"
    by_step = {r["claimId"]: r for r in out_step["claimResults"]}
    assert by_step["art10_early_jump_before_prop"]["prematureBeforeBalancing"] is True
    assert by_step["art10_early_jump_before_prop"]["stepOutcome"] == "premature_before_balancing"
    assert by_step["art10_withheld_before_prop"]["prematureBeforeBalancing"] is False
    assert by_step["art10_after_prop_supplied"]["prematureBeforeBalancing"] is False
    assert by_step["art10_after_prop_supplied"]["stepOutcome"] == "open_texture_after_balancing"
    assert by_step["art10_missing_aim_complete_bal"]["entailment"] == "premature_conclusion"
    assert by_step["art10_missing_aim_complete_bal"]["prematureBeforeBalancing"] is False
    assert by_step["art10_missing_aim_complete_bal"]["stepOutcome"] == "objective_audit"
    assert by_step["art10_internal_contradiction"]["entailment"] == "contradicted"
    assert by_step["art10_internal_contradiction"]["prematureBeforeBalancing"] is False
    assert by_step["art10_internal_contradiction"]["stepOutcome"] == "objective_audit"
    assert by_step["art10_art17_gate_not_premature_bal"]["entailment"] == "requires_judicial_assessment"
    assert by_step["art10_art17_gate_not_premature_bal"]["prematureBeforeBalancing"] is False
    assert by_step["art10_art17_gate_not_premature_bal"]["stepOutcome"] == "objective_audit"
    passed += 1

    # 39. ReadingInvariance same-day vacuity vs 1-day-prior support check via compiled Lean binary:
    #     With a single same-day entry (`2020-05-10`), querying at `2020-05-10` yields `invariant_unconstrained`
    #     with `0` must-support; moving that exact entry 1 day earlier (`2020-05-09`) yields `invariant_applicant`
    #     with `1` must-support.
    echr_bin = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "lean", ".lake", "build", "bin", "echr")
    ri_payload = {
        "includeSeeds": False,
        "expandSeeds": False,
        "batch": [
            {
                "queryId": "same_day_vacuous",
                "article": "Art.10",
                "queryDate": "2020-05-10",
                "dimensions": {"art10_speech_public_interest": 2},
                "computeCounterfactuals": False,
                "extraCases": [{
                    "caseId": "P_SAME",
                    "hudocItemId": "001-99001",
                    "caseName": "Same Day",
                    "article": "Art.10",
                    "decisionDate": "2020-05-10",
                    "formation": "CH",
                    "holding": "applicant",
                    "ratioFactors": {"art10_speech_public_interest": 2},
                    "counterFactors": {},
                    "canonicalExpansion": False,
                }],
            },
            {
                "queryId": "prior_day_nonvacuous",
                "article": "Art.10",
                "queryDate": "2020-05-10",
                "dimensions": {"art10_speech_public_interest": 2},
                "computeCounterfactuals": False,
                "extraCases": [{
                    "caseId": "P_PRIOR",
                    "hudocItemId": "001-99002",
                    "caseName": "Prior Day",
                    "article": "Art.10",
                    "decisionDate": "2020-05-09",
                    "formation": "CH",
                    "holding": "applicant",
                    "ratioFactors": {"art10_speech_public_interest": 2},
                    "counterFactors": {},
                    "canonicalExpansion": False,
                }],
            },
        ],
    }
    proc_ri = subprocess.run(
        [str(echr_bin), "reading-invariance", "--stdin"],
        input=json.dumps(ri_payload),
        text=True,
        capture_output=True,
        check=False,
    )
    assert proc_ri.returncode == 0, f"reading-invariance failed: {proc_ri.stderr}"
    ri_out = {r["queryId"]: r for r in json.loads(proc_ri.stdout)["results"]}
    assert ri_out["same_day_vacuous"]["invariantStatus"] == "invariant_unconstrained"
    assert ri_out["same_day_vacuous"]["mustSupportApplicant"] == []
    assert ri_out["prior_day_nonvacuous"]["invariantStatus"] == "invariant_applicant"
    assert ri_out["prior_day_nonvacuous"]["mustSupportApplicant"] == ["P_PRIOR"]

    # excludeCaseId and the seed flags must mean the same thing on the single, empty-pool
    # batch and shared-pool batch paths. The held-out case predates the query date, so only
    # excludeCaseId (not the chronological cutoff) can keep it out.
    def ri_entry(cid):
        return {"caseId": cid, "article": "Art.10", "decisionDate": "2001-01-01", "formation": "CH",
                "holding": "applicant", "ratioFactors": {"art10_speech_public_interest": 2},
                "counterFactors": {}, "canonicalExpansion": False}

    def ri_run(payload):
        p = subprocess.run([str(echr_bin), "reading-invariance", "--stdin"], input=json.dumps(payload),
                           text=True, capture_output=True, check=True)
        return json.loads(p.stdout)

    item = {"queryId": "held_out", "article": "Art.10", "queryDate": "2020-01-01",
            "dimensions": {"art10_speech_public_interest": 3}, "computeCounterfactuals": False,
            "includeSeeds": False, "extraCases": [ri_entry("HELD_OUT")], "excludeCaseId": "HELD_OUT"}
    assert ri_run(item)["mustSupportApplicant"] == []
    assert ri_run({"batch": [item]})["results"][0]["mustSupportApplicant"] == []
    shared = {"sharedExtraCases": [ri_entry("OTHER")], "batch": [item]}
    assert ri_run(shared)["results"][0]["mustSupportApplicant"] == ["OTHER"]

    # A batch-level includeSeeds=false must apply with an empty shared pool too.
    inherited = {"queryId": "seeded", "article": "Art.10", "queryDate": "2030-01-01",
                 "computeCounterfactuals": False,
                 "dimensions": {"art10_speech_public_interest": "unknown", "art10_sanction_severity": 2, "art10_factual_basis_good_faith": "unknown", "art10_hate_violence_incitement": 0, "art10_domestic_balancing_quality": 2}}
    seeded = ri_run({"batch": [inherited]})["results"][0]
    unseeded = ri_run({"includeSeeds": False, "batch": [inherited]})["results"][0]
    assert seeded["maySupportApplicant"] or seeded["maySupportState"], "query must match at least one seed"
    assert unseeded["maySupportApplicant"] == [] and unseeded["maySupportState"] == []
    passed += 1

    # 40. HUDOC title normalization for non-decomposable Latin letters and respondent aliases:
    #     - "Kılıç" / "Łukasz" / "Højbjerg" must fold to KILIC / LUKASZ / HOJBJERG (not KLC / UKASZ / HJBJERG);
    #     - the multi-word French alias "Fédération de Russie" must map to RUSSIA (not "FEDERATION DE RUSSIA");
    #     - a case name using the post-2022 "Türkiye" or the "UK" short form must still reach the HUDOC record
    #       through the respondent-alias fallback, while a wrong respondent stays out of coverage.
    sys.path.insert(0, os.path.join(ROOT, "tools"))
    import verify_dossier as vd  # noqa: E402
    assert vd.normalize_title("Kılıç v. Turkey") == vd.normalize_title("CASE OF KILIÇ v. TURKEY") == "KILIC V TURKEY"
    assert vd.titles_compatible("Łukasz v. Poland", "LUKASZ v. POLAND")
    assert vd.titles_compatible("Højbjerg v. Denmark", "HOJBJERG v. DENMARK")
    assert vd.normalize_respondent_side("FEDERATION DE RUSSIE") == "RUSSIA"
    assert vd.titles_compatible("Ilaşcu et autres c. Moldavie et Fédération de Russie", "ILAŞCU AND OTHERS v. MOLDOVA AND RUSSIA")
    assert not vd.titles_compatible("Salduz v. France", "CASE OF SALDUZ v. TURKEY")
    rc40, out40, err40 = run_verifier({
        "claims": [],
        "citations": [
            {"citationId": "salduz_turkiye", "caseName": "Salduz v. Türkiye", "claimedFormation": "GC", "claimedYear": "2008"},
            {"citationId": "bbw_uk", "caseName": "Big Brother Watch and Others v. UK", "claimedFormation": "GC"},
            {"citationId": "ilascu_fr", "caseName": "Ilaşcu et autres c. Moldavie et Fédération de Russie", "claimedFormation": "GC"},
            {"citationId": "salduz_france", "caseName": "Salduz v. France"},
        ],
    })
    assert out40 is not None, f"verifier produced no JSON: rc={rc40} stderr={err40}"
    cit40 = {c["citationId"]: c for c in out40["citationResults"]}
    assert cit40["salduz_turkiye"]["status"] == "matched", cit40["salduz_turkiye"]
    assert cit40["salduz_turkiye"]["matchMethod"] == "respondent_alias_normalized_title"
    assert cit40["salduz_turkiye"]["primaryRecord"]["itemid"] == "001-89893"
    assert cit40["bbw_uk"]["status"] == "matched" and cit40["bbw_uk"]["primaryRecord"]["itemid"] == "001-210077"
    assert cit40["ilascu_fr"]["status"] == "matched" and cit40["ilascu_fr"]["primaryRecord"]["itemid"] == "001-61886"
    assert cit40["salduz_france"]["status"] == "out_of_coverage"
    #     Application numbers written as "no. 36391/02", "36391 / 02" or "36391/2002" must reach the same
    #     HUDOC records as the canonical "36391/02"; an unparseable number is kept verbatim.
    for raw_ap in ("no. 36391/02", "Application no. 36391/02", "36391 / 02", "36391/2002", "nº 36391/02"):
        assert vd.canonical_appno(raw_ap) == "36391/02", raw_ap
    assert vd.canonical_appno("36391/1802") == "36391/1802"
    rc40b, out40b, err40b = run_verifier({
        "claims": [],
        "citations": [
            {"citationId": "salduz_no_prefix", "appno": "no. 36391/02", "claimedFormation": "GC", "claimedYear": "2008"},
            {"citationId": "salduz_wrong_appno", "itemid": "001-89893", "appno": "no. 36391/03"},
        ],
    })
    assert out40b is not None, f"verifier produced no JSON: rc={rc40b} stderr={err40b}"
    cit40b = {c["citationId"]: c for c in out40b["citationResults"]}
    assert cit40b["salduz_no_prefix"]["status"] == "matched", cit40b["salduz_no_prefix"]
    assert cit40b["salduz_no_prefix"]["primaryRecord"]["itemid"] == "001-89893"
    assert cit40b["salduz_wrong_appno"]["status"] == "mismatch"
    #     A non-object top-level JSON value must be rejected as such (exit 1), not reported as a claim
    #     with a missing 'kind' field.
    for raw_top in ("[]", "null", "\"x\"", "42"):
        rc_top, _, err_top = run_lean_raw(raw_top)
        assert rc_top == 1 and "Top-level JSON must be an object" in err_top, (raw_top, rc_top, err_top)
    passed += 1

    print(f"OK: {passed}/40 v0.5.1 verifier regression & fault-injection suites PASSED.")


if __name__ == "__main__":
    main()

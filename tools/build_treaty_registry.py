#!/usr/bin/env python3
"""Validate and inspect the versioned pan-European ECHR & Additional Protocols
Treaty Registry (`data/treaty_registry.json`, schema v2.0.0).

Covers all 46 active Council of Europe Member States plus former Contracting
Party Russian Federation (cessation effective 2022-09-16) across 8 instruments:
  ECHR (ETS 005), P1 (ETS 009), P4 (ETS 046), P6 (ETS 114),
  P7 (ETS 117), P12 (ETS 177), P13 (ETS 187), P16 (CETS 214).

Authoritative primary sources cross-verified in `data/treaty_registry.json`:
  - Netherlands Ministry of Foreign Affairs Treaty Database
    (`verdragenbank.overheid.nl`, mirroring Council of Europe Treaty Office
    depositary notifications through November 2026) — exact signature,
    ratification/succession, entry-into-force, cessation, reservation/declaration,
    and Article 56 territorial-extension tables.
  - United Nations Treaty Series Registration No. 2889 (`treaties.un.org`).
"""
import argparse
import datetime
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REGISTRY_PATH = os.path.join(ROOT, "data", "treaty_registry.json")
INSTRUMENTS = ("ECHR", "P1", "P4", "P6", "P7", "P12", "P13", "P16")
ISO_DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")


def is_valid_iso_date(val) -> bool:
    if not isinstance(val, str) or not ISO_DATE_RE.match(val):
        return False
    y, m, d = int(val[:4]), int(val[5:7]), int(val[8:10])
    try:
        datetime.date(y, m, d)
        return True
    except ValueError:
        return False


def validate_registry(path: str = REGISTRY_PATH) -> dict:
    with open(path, "r", encoding="utf-8") as f:
        reg = json.load(f)

    assert reg.get("schemaVersion") == "2.0.0", f"Unexpected schemaVersion: {reg.get('schemaVersion')}"
    states = reg.get("states", {})
    assert len(states) == 47, f"Expected 47 states (46 active + RUS), got {len(states)}"

    active_members = [iso for iso, s in states.items() if s.get("membership") == "member"]
    former_parties = [iso for iso, s in states.items() if s.get("membership") == "former_party"]
    assert len(active_members) == 46, f"Expected 46 active members, got {len(active_members)}"
    assert former_parties == ["RUS"], f"Expected former_parties=['RUS'], got {former_parties}"

    exact_count = 0
    status_only_count = 0
    decl_count = 0
    ext_count = 0
    treaties = reg.get("treaties", {})

    for iso, st in states.items():
        assert st.get("iso3") == iso
        insts = st.get("instruments", {})
        for p in INSTRUMENTS:
            assert p in insts, f"Missing {p} for {iso}"
            info = insts[p]
            status = info.get("status")
            gen_eif = treaties[p]["generalEntryIntoForce"]
            assert status in ("ratified", "signed_only", "not_signed", "ceased"), f"Bad status {iso} {p}: {status}"
            for date_key in ("signatureDate", "ratificationDate", "entryIntoForce", "effectiveEntryIntoForce", "cessationDate", "continuityEntryIntoForce", "signatoryCessationDate"):
                if info.get(date_key) is not None:
                    assert is_valid_iso_date(info[date_key]), f"Invalid {date_key} for {iso} {p}: {info[date_key]}"
            intervals = info.get("bindingIntervals", [])
            assert isinstance(intervals, list)
            if status in ("ratified", "ceased"):
                assert info.get("datePrecision") == "exact_day", f"Expected exact_day for {iso} {p}"
                assert info.get("entryIntoForce") is not None, f"Missing entryIntoForce for {iso} {p}"
                assert info.get("effectiveEntryIntoForce") is not None, f"Missing effectiveEntryIntoForce for {iso} {p}"
                assert info["entryIntoForce"] >= gen_eif, f"{iso} {p} entryIntoForce {info['entryIntoForce']} precedes general EIF {gen_eif}"
                assert info["effectiveEntryIntoForce"] >= gen_eif, f"{iso} {p} effectiveEntryIntoForce precedes general EIF {gen_eif}"
                cand_eifs = [d for d in (info["entryIntoForce"], info.get("continuityEntryIntoForce")) if d is not None]
                assert info["effectiveEntryIntoForce"] == min(cand_eifs), (
                    f"{iso} {p} effectiveEntryIntoForce {info['effectiveEntryIntoForce']} != min({cand_eifs})"
                )
                assert len(intervals) >= 1, f"Missing bindingIntervals for {iso} {p}"
                for i_iv, iv in enumerate(intervals):
                    assert is_valid_iso_date(iv.get("start")) and iv["start"] >= gen_eif, f"Invalid interval start {iso} {p}: {iv}"
                    if iv.get("end") is not None:
                        assert is_valid_iso_date(iv["end"]) and iv["end"] > iv["start"], f"Invalid interval end {iso} {p}: {iv}"
                    if i_iv + 1 < len(intervals):
                        assert iv.get("end") is not None, f"Non-final interval missing end for {iso} {p}: {iv}"
                        assert intervals[i_iv + 1].get("start") and iv["end"] < intervals[i_iv + 1]["start"], (
                            f"Overlapping or unsorted intervals for {iso} {p}: {intervals}"
                        )
                if len(intervals) == 1:
                    assert intervals[0]["start"] == info["effectiveEntryIntoForce"], (
                        f"{iso} {p} interval start {intervals[0]['start']} != effectiveEntryIntoForce {info['effectiveEntryIntoForce']}"
                    )
                else:
                    assert intervals[-1]["start"] == info["effectiveEntryIntoForce"], (
                        f"{iso} {p} final interval start {intervals[-1]['start']} != effectiveEntryIntoForce {info['effectiveEntryIntoForce']}"
                    )
                if status == "ceased":
                    assert info.get("cessationDate") is not None, f"Ceased {iso} {p} missing cessationDate"
                    assert intervals[-1].get("end") == info["cessationDate"], (
                        f"Ceased {iso} {p} final interval end {intervals[-1].get('end')} != cessationDate {info['cessationDate']}"
                    )
                else:
                    assert info.get("cessationDate") is None, f"Active ratified {iso} {p} must not set cessationDate"
                    assert intervals[-1].get("end") is None, (
                        f"Active ratified {iso} {p} final interval must be open-ended (end=None): {intervals[-1]}"
                    )
                exact_count += 1
            else:
                assert info.get("datePrecision") == "not_ratified", f"Expected not_ratified for {iso} {p}"
                assert info.get("entryIntoForce") is None
                assert info.get("effectiveEntryIntoForce") is None
                assert info.get("cessationDate") is None, f"Non-ratified {iso} {p} must not set cessationDate"
                assert intervals == []
            if info.get("datePrecision") == "status_only":
                status_only_count += 1
            if iso == "RUS" and status == "ceased":
                assert info.get("cessationDate") == "2022-09-16", f"RUS {p} must record cessationDate 2022-09-16"
                assert intervals[-1].get("end") == "2022-09-16", f"RUS {p} interval end must be 2022-09-16"
            decls = info.get("declarations", [])
            assert isinstance(decls, list) and len(decls) == info.get("declarationsCount", 0)
            for d in decls:
                if d.get("date") is not None:
                    assert is_valid_iso_date(d["date"]), f"Bad decl date {iso} {p}: {d}"
            decl_count += len(decls)
            exts = info.get("territorialExtensions", [])
            assert isinstance(exts, list)
            for e in exts:
                if e.get("entryIntoForce") is not None:
                    assert is_valid_iso_date(e["entryIntoForce"]), f"Bad ext date {iso} {p}: {e}"
                if e.get("termination") is not None:
                    assert is_valid_iso_date(e["termination"]), f"Bad ext term {iso} {p}: {e}"
            ext_count += len(exts)

    expected_active = {"ECHR": 46, "P1": 44, "P4": 42, "P6": 46, "P7": 43, "P12": 20, "P13": 45, "P16": 26}
    actual_active = {
        p: sum(1 for st in states.values() if st["membership"] == "member" and st["instruments"][p]["status"] == "ratified")
        for p in INSTRUMENTS
    }
    assert actual_active == expected_active, f"Active ratification counts drift: {actual_active} vs {expected_active}"
    assert reg.get("activeRatificationCounts") == expected_active
    assert reg.get("activeMemberCount") == 46
    assert reg.get("formerPartyCount") == 1
    assert status_only_count == 0 and reg.get("statusOnlyBindingCount") == 0, (
        f"statusOnlyBindingCount mismatch: actual={status_only_count}, header={reg.get('statusOnlyBindingCount')}"
    )
    assert exact_count == 316 and exact_count == reg.get("exactDayBindingCount"), f"exactDayBindingCount mismatch: {exact_count}"
    assert decl_count == 230 and decl_count == reg.get("totalDeclarationEntries"), f"totalDeclarationEntries mismatch: {decl_count}"
    assert ext_count == 83 and ext_count == reg.get("totalTerritorialExtensions"), f"totalTerritorialExtensions mismatch: {ext_count}"
    assert len(states["GBR"]["instruments"]["ECHR"]["territorialExtensions"]) == 55

    # Spot-check landmark anchor dates, succession continuity, and historical intervals
    assert states["GBR"]["instruments"]["ECHR"]["entryIntoForce"] == "1953-09-03"
    assert states["GBR"]["instruments"]["P4"]["status"] == "signed_only"
    assert states["RUS"]["instruments"]["ECHR"]["cessationDate"] == "2022-09-16"
    assert states["RUS"]["instruments"]["P4"]["bindingIntervals"] == [{"start": "1998-05-05", "end": "2022-09-16"}]
    assert states["RUS"]["instruments"]["P6"]["cessationDate"] is None
    assert states["RUS"]["instruments"]["P12"]["cessationDate"] is None
    assert states["MLT"]["instruments"]["P4"]["entryIntoForce"] == "2002-06-05"
    assert states["MLT"]["instruments"]["P4"]["bindingIntervals"] == [{"start": "2002-06-05", "end": None}]
    assert states["AND"]["instruments"]["P12"]["entryIntoForce"] == "2008-09-01"
    assert states["LVA"]["instruments"]["P16"]["entryIntoForce"] == "2026-03-01"
    assert states["TUR"]["instruments"]["P7"]["entryIntoForce"] == "2016-08-01"
    assert states["MLT"]["instruments"]["P12"]["entryIntoForce"] == "2016-04-01"
    assert states["PRT"]["instruments"]["P12"]["entryIntoForce"] == "2017-05-01"
    assert states["MNE"]["instruments"]["ECHR"]["bindingIntervals"] == [{"start": "2004-03-03", "end": None}]
    assert states["MNE"]["instruments"]["P1"]["bindingIntervals"] == [{"start": "2004-03-03", "end": None}]
    assert states["CZE"]["instruments"]["ECHR"]["bindingIntervals"] == [{"start": "1992-03-18", "end": None}]
    assert states["CZE"]["instruments"]["P1"]["bindingIntervals"] == [{"start": "1992-03-18", "end": None}]
    assert states["SVK"]["instruments"]["ECHR"]["bindingIntervals"] == [{"start": "1992-03-18", "end": None}]
    assert states["SVK"]["instruments"]["P1"]["bindingIntervals"] == [{"start": "1992-03-18", "end": None}]
    assert states["GRC"]["instruments"]["ECHR"]["bindingIntervals"] == [
        {"start": "1953-09-03", "end": "1970-06-13"},
        {"start": "1974-11-28", "end": None},
    ]
    assert states["GRC"]["instruments"]["P1"]["bindingIntervals"] == [
        {"start": "1954-05-18", "end": "1970-06-13"},
        {"start": "1974-11-28", "end": None},
    ]

    return {
        "states": len(states),
        "exactDayBindings": exact_count,
        "statusOnlyBindings": status_only_count,
        "declarations": decl_count,
        "territorialExtensions": ext_count,
    }


def main():
    parser = argparse.ArgumentParser(description="Validate data/treaty_registry.json (schema v2.0.0)")
    parser.add_argument("--validate", action="store_true", help="Run full schema & date validation")
    args = parser.parse_args()
    summary = validate_registry()
    print(f"OK treaty_registry.json v2.0.0: {json.dumps(summary)}")


if __name__ == "__main__":
    main()

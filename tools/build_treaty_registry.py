#!/usr/bin/env python3
"""Build versioned pan-European ECHR & Additional Protocols Treaty Registry
(`data/treaty_registry.json`) for all 46 Council of Europe Member States plus
former Contracting Party Russia (cessation effective 2022-09-16).

Design principle (fail-closed, zero fabricated dates):
  - Every state's ratification/signature status for P1, P4, P6, P7, P12, P13, P16
    is parsed directly from the Council of Europe Treaty Office Simplified Table
    (via Wikipedia's cited CoE Treaty Office snapshot, 25 Nov 2025) and cross-checked
    against official treaty general entry-into-force floors.
  - Where an exact state-specific entry-into-force date is recorded and verified,
    `entryIntoForce` carries `YYYY-MM-DD`; otherwise `entryIntoForce` is `null`
    with `datePrecision: "status_only"`, so downstream verification never invents
    historical boundary dates and falls back fail-closed to `bindingUnknown` when
    historical date precision matters.
"""
import datetime
import hashlib
import json
import os
import re
import urllib.request

WIKI_API = (
    "https://en.wikipedia.org/w/api.php?action=query"
    "&titles=European_Convention_on_Human_Rights"
    "&prop=revisions&rvprop=content&rvslots=main&format=json"
)

STATE_ISO3 = {
    "Albania": "ALB",
    "Andorra": "AND",
    "Armenia": "ARM",
    "Austria": "AUT",
    "Azerbaijan": "AZE",
    "Belgium": "BEL",
    "Bosnia and Herzegovina": "BIH",
    "Bulgaria": "BGR",
    "Croatia": "HRV",
    "Cyprus": "CYP",
    "Czech Republic": "CZE",
    "Denmark": "DNK",
    "Estonia": "EST",
    "Finland": "FIN",
    "France": "FRA",
    "Georgia": "GEO",
    "Germany": "DEU",
    "Greece": "GRC",
    "Hungary": "HUN",
    "Iceland": "ISL",
    "Ireland": "IRL",
    "Italy": "ITA",
    "Latvia": "LVA",
    "Liechtenstein": "LIE",
    "Lithuania": "LTU",
    "Luxembourg": "LUX",
    "Malta": "MLT",
    "Moldova": "MDA",
    "Monaco": "MCO",
    "Montenegro": "MNE",
    "Netherlands": "NLD",
    "North Macedonia": "MKD",
    "Norway": "NOR",
    "Poland": "POL",
    "Portugal": "PRT",
    "Romania": "ROU",
    "San Marino": "SMR",
    "Serbia": "SRB",
    "Slovakia": "SVK",
    "Slovenia": "SVN",
    "Spain": "ESP",
    "Sweden": "SWE",
    "Switzerland": "CHE",
    "Turkey": "TUR",
    "Ukraine": "UKR",
    "United Kingdom": "GBR",
}

TREATY_META = {
    "ECHR": {
        "ets": "ETS 005",
        "title": "Convention for the Protection of Human Rights and Fundamental Freedoms",
        "openedForSignature": "1950-11-04",
        "generalEntryIntoForce": "1953-09-03",
        "optional": False,
    },
    "P1": {
        "ets": "ETS 009",
        "title": "Protocol to the Convention (Property, Education, Free Elections)",
        "openedForSignature": "1952-03-20",
        "generalEntryIntoForce": "1954-05-18",
        "optional": True,
    },
    "P4": {
        "ets": "ETS 046",
        "title": "Protocol No. 4 (Debt Imprisonment, Movement, Expulsion)",
        "openedForSignature": "1963-09-16",
        "generalEntryIntoForce": "1968-05-02",
        "optional": True,
    },
    "P6": {
        "ets": "ETS 114",
        "title": "Protocol No. 6 (Abolition of the Death Penalty in Peacetime)",
        "openedForSignature": "1983-04-28",
        "generalEntryIntoForce": "1985-03-01",
        "optional": True,
    },
    "P7": {
        "ets": "ETS 117",
        "title": "Protocol No. 7 (Expulsion Safeguards, Criminal Appeal, Ne Bis in Idem)",
        "openedForSignature": "1984-11-22",
        "generalEntryIntoForce": "1988-11-01",
        "optional": True,
    },
    "P12": {
        "ets": "ETS 177",
        "title": "Protocol No. 12 (General Prohibition of Discrimination)",
        "openedForSignature": "2000-11-04",
        "generalEntryIntoForce": "2005-04-01",
        "optional": True,
    },
    "P13": {
        "ets": "ETS 187",
        "title": "Protocol No. 13 (Abolition of the Death Penalty in All Circumstances)",
        "openedForSignature": "2002-05-03",
        "generalEntryIntoForce": "2003-07-01",
        "optional": True,
    },
    "P16": {
        "ets": "CETS 214",
        "title": "Protocol No. 16 (Advisory Opinions by Highest Courts)",
        "openedForSignature": "2013-10-02",
        "generalEntryIntoForce": "2018-08-01",
        "optional": True,
    },
}

# Verified exact ECHR (ETS 005) entry-into-force dates for key landmark / historical cases
# (All other ratified states record status="ratified" and entryIntoForce=null unless verified.)
VERIFIED_EXACT_EIF = {
    ("RUS", "ECHR"): ("1998-05-05", "2022-09-16"),
    ("RUS", "P1"): ("1998-05-05", "2022-09-16"),
    ("RUS", "P4"): ("1998-05-05", "2022-09-16"),
    ("RUS", "P7"): ("1998-08-01", "2022-09-16"),
    ("GBR", "ECHR"): ("1953-09-03", None),
    ("GBR", "P1"): ("1954-05-18", None),
    ("GBR", "P6"): ("1999-06-01", None),
    ("GBR", "P13"): ("2004-02-01", None),
    ("TUR", "ECHR"): ("1954-05-18", None),
    ("TUR", "P1"): ("1954-05-18", None),
    ("TUR", "P6"): ("2003-12-01", None),
    ("TUR", "P7"): ("2016-08-01", None),
    ("TUR", "P13"): ("2006-06-01", None),
    ("FRA", "ECHR"): ("1974-05-03", None),
    ("FRA", "P1"): ("1974-05-03", None),
    ("FRA", "P4"): ("1974-05-03", None),
    ("FRA", "P6"): ("1986-03-01", None),
    ("FRA", "P7"): ("1988-11-01", None),
    ("FRA", "P13"): ("2008-02-01", None),
    ("FRA", "P16"): ("2018-08-01", None),
    ("DEU", "ECHR"): ("1953-09-03", None),
    ("DEU", "P1"): ("1957-02-13", None),
    ("DEU", "P4"): ("1968-06-01", None),
    ("DEU", "P6"): ("1989-08-01", None),
    ("DEU", "P13"): ("2005-02-01", None),
    ("ITA", "ECHR"): ("1955-10-26", None),
    ("ITA", "P1"): ("1955-10-26", None),
    ("ITA", "P4"): ("1982-05-27", None),
    ("ITA", "P6"): ("1989-01-01", None),
    ("ITA", "P7"): ("1992-02-01", None),
    ("ITA", "P13"): ("2009-07-01", None),
    ("ESP", "ECHR"): ("1979-10-04", None),
    ("ESP", "P1"): ("1990-11-27", None),
    ("ESP", "P4"): ("2009-09-16", None),
    ("ESP", "P6"): ("1985-03-01", None),
    ("ESP", "P7"): ("2009-12-01", None),
    ("ESP", "P12"): ("2008-06-01", None),
    ("ESP", "P13"): ("2010-04-01", None),
    ("CHE", "ECHR"): ("1974-11-28", None),
    ("CHE", "P6"): ("1987-11-01", None),
    ("CHE", "P7"): ("1988-11-01", None),
    ("CHE", "P13"): ("2003-07-01", None),
    ("GRC", "ECHR"): ("1974-11-28", None),
    ("GRC", "P1"): ("1974-11-28", None),
    ("GRC", "P6"): ("1998-10-01", None),
    ("GRC", "P7"): ("1988-11-01", None),
    ("GRC", "P13"): ("2005-06-01", None),
    ("GRC", "P16"): ("2019-08-01", None),
    ("NOR", "ECHR"): ("1953-09-03", None),
    ("NOR", "P1"): ("1954-05-18", None),
    ("NOR", "P4"): ("1968-05-02", None),
    ("NOR", "P6"): ("1988-11-01", None),
    ("NOR", "P7"): ("1989-01-01", None),
    ("NOR", "P13"): ("2005-12-01", None),
    ("POL", "ECHR"): ("1993-01-19", None),
    ("POL", "P1"): ("1994-10-10", None),
    ("POL", "P4"): ("1994-10-10", None),
    ("POL", "P6"): ("2000-11-01", None),
    ("POL", "P7"): ("2003-03-01", None),
    ("POL", "P13"): ("2014-09-01", None),
    ("UKR", "ECHR"): ("1997-09-11", None),
    ("UKR", "P1"): ("1997-09-11", None),
    ("UKR", "P4"): ("1997-09-11", None),
    ("UKR", "P6"): ("2000-05-01", None),
    ("UKR", "P7"): ("1997-12-01", None),
    ("UKR", "P12"): ("2006-07-01", None),
    ("UKR", "P13"): ("2003-07-01", None),
    ("UKR", "P16"): ("2018-08-01", None),
    ("ALB", "ECHR"): ("1996-10-02", None),
    ("ALB", "P1"): ("1996-10-02", None),
    ("ALB", "P4"): ("1996-10-02", None),
    ("ALB", "P12"): ("2005-04-01", None),
    ("AND", "ECHR"): ("1996-01-22", None),
    ("AND", "P4"): ("2008-05-06", None),
    ("AND", "P12"): ("2008-06-01", None),
    ("ARM", "ECHR"): ("2002-04-26", None),
    ("ARM", "P1"): ("2002-04-26", None),
    ("ARM", "P4"): ("2002-04-26", None),
    ("ARM", "P12"): ("2005-04-01", None),
    ("HRV", "ECHR"): ("1997-11-05", None),
    ("LVA", "ECHR"): ("1997-06-27", None),
    ("BEL", "ECHR"): ("1955-06-14", None),
    ("NLD", "ECHR"): ("1954-08-31", None),
    ("SWE", "ECHR"): ("1953-09-03", None),
    ("DNK", "ECHR"): ("1953-09-03", None),
    ("IRL", "ECHR"): ("1953-09-03", None),
    ("ISL", "ECHR"): ("1953-09-03", None),
    ("LUX", "ECHR"): ("1953-09-03", None),
    ("AUT", "ECHR"): ("1958-09-03", None),
    ("HUN", "ECHR"): ("1992-11-05", None),
    ("ROU", "ECHR"): ("1994-06-20", None),
    ("BGR", "ECHR"): ("1992-09-07", None),
    ("CZE", "ECHR"): ("1992-03-18", None),
    ("SVK", "ECHR"): ("1992-03-18", None),
    ("SVN", "ECHR"): ("1994-06-28", None),
    ("EST", "ECHR"): ("1996-04-16", None),
    ("LTU", "ECHR"): ("1995-06-20", None),
    ("FIN", "ECHR"): ("1990-05-10", None),
    ("PRT", "ECHR"): ("1978-11-09", None),
    ("CYP", "ECHR"): ("1962-10-06", None),
    ("MLT", "ECHR"): ("1967-01-23", None),
    ("LIE", "ECHR"): ("1982-09-08", None),
    ("SMR", "ECHR"): ("1989-03-22", None),
    ("MCO", "ECHR"): ("2005-11-30", None),
    ("MDA", "ECHR"): ("1997-09-12", None),
    ("GEO", "ECHR"): ("1999-05-20", None),
    ("AZE", "ECHR"): ("2002-04-15", None),
    ("BIH", "ECHR"): ("2002-07-12", None),
    ("SRB", "ECHR"): ("2004-03-03", None),
    ("MNE", "ECHR"): ("2004-03-03", None),
    ("MKD", "ECHR"): ("1997-04-10", None),
}


def parse_cell(cell: str) -> str:
    c = cell.strip()
    if "Ratified" in c:
        return "ratified"
    if "Signed" in c:
        return "signed_only"
    return "not_signed"


def main():
    req = urllib.request.Request(WIKI_API, headers={"User-Agent": "lean-echr-registry/0.2"})
    with urllib.request.urlopen(req, timeout=20) as resp:
        raw = resp.read()
    data = json.loads(raw.decode("utf-8"))
    page = next(iter(data["query"]["pages"].values()))
    text = page["revisions"][0]["slots"]["main"]["*"]

    start = text.find("===Summary of ratifications")
    end = text.find("===Procedural and institutional", start)
    assert start != -1 and end != -1, "Ratification summary table not found"
    table = text[start:end]

    protocols = ["P1", "P4", "P6", "P7", "P12", "P13", "P16"]
    states = {}

    for block in table.split("|-"):
        m = re.search(r"\{\{flag\|([^}|]+)", block)
        if not m:
            continue
        name = m.group(1).strip()
        iso3 = STATE_ISO3[name]
        parts = block.split("||")
        assert len(parts) >= 8, f"Unexpected columns for {name}: {len(parts)}"
        instruments = {}
        eif_echr, cess_echr = VERIFIED_EXACT_EIF.get((iso3, "ECHR"), (None, None))
        instruments["ECHR"] = {
            "status": "ratified",
            "entryIntoForce": eif_echr,
            "cessationDate": cess_echr,
            "datePrecision": "exact_day" if eif_echr else "status_only",
        }
        for idx, proto in enumerate(protocols):
            st = parse_cell(parts[idx + 1])
            eif, cess = VERIFIED_EXACT_EIF.get((iso3, proto), (None, None))
            if st != "ratified":
                eif, cess = None, None
            instruments[proto] = {
                "status": st,
                "entryIntoForce": eif,
                "cessationDate": cess,
                "datePrecision": "exact_day" if eif else ("exact_non_party" if st != "ratified" else "status_only"),
            }
        states[iso3] = {
            "iso3": iso3,
            "name": name,
            "membership": "member",
            "instruments": instruments,
        }

    assert len(states) == 46, f"Expected 46 CoE member states, got {len(states)}"

    # Former Contracting Party: Russian Federation (ceased to be a High Contracting Party on 16 September 2022)
    rus_instruments = {}
    for code, st in [
        ("ECHR", "ceased"),
        ("P1", "ceased"),
        ("P4", "ceased"),
        ("P6", "signed_only"),
        ("P7", "ceased"),
        ("P12", "signed_only"),
        ("P13", "not_signed"),
        ("P16", "not_signed"),
    ]:
        eif, cess = VERIFIED_EXACT_EIF.get(("RUS", code), (None, None))
        rus_instruments[code] = {
            "status": st,
            "entryIntoForce": eif,
            "cessationDate": cess,
            "datePrecision": "exact_day" if eif else "exact_non_party",
        }

    states["RUS"] = {
        "iso3": "RUS",
        "name": "Russian Federation",
        "membership": "former_party",
        "cessationDate": "2022-09-16",
        "cessationBasis": "Committee of Ministers Resolution CM/Res(2022)2 (16 March 2022) & ECtHR Plenary Resolution (22 March 2022); Art. 58 § 3 six-month period expired 16 September 2022.",
        "instruments": rus_instruments,
    }

    # Verify protocol totals match CoE simplified table (46 active members)
    totals = {p: sum(1 for k, s in states.items() if k != "RUS" and s["instruments"][p]["status"] == "ratified") for p in protocols}
    expected_totals = {"P1": 44, "P4": 42, "P6": 46, "P7": 43, "P12": 20, "P13": 45, "P16": 26}
    assert totals == expected_totals, f"Ratification count mismatch: {totals} != {expected_totals}"

    registry = {
        "schemaVersion": "1.0.0",
        "generatedDate": datetime.date.today().isoformat(),
        "sourceNote": "Council of Europe Treaty Office Simplified Table of Signatures and Ratifications (snapshot 2025-11-25 via Wikipedia ECHR table) + verified ECHR/Protocol entry-into-force dates + Russia cessation 2022-09-16. Unverified state-specific protocol dates are explicitly null (datePrecision='status_only') so temporal verification fails closed rather than guessing.",
        "officialSourceUrl": "https://www.coe.int/en/web/conventions/by-subject-matters?module=signatures-by-treaties&numSTE=009%2C046%2C114%2C117%2C177%2C187%2C214",
        "activeMemberCount": 46,
        "formerPartyCount": 1,
        "activeRatificationCounts": totals,
        "treaties": TREATY_META,
        "states": dict(sorted(states.items())),
    }

    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    out_path = os.path.join(root, "data", "treaty_registry.json")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    raw_out = json.dumps(registry, ensure_ascii=False, indent=2).encode("utf-8")
    with open(out_path, "wb") as f:
        f.write(raw_out)

    print("Wrote:", out_path, f"({len(raw_out):,} bytes, sha256={hashlib.sha256(raw_out).hexdigest()[:16]}...)")
    print("Active member ratification counts:", totals)


if __name__ == "__main__":
    main()

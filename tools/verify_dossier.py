#!/usr/bin/env python3
"""Unified Layer 1 + Layer 2 Neuro-Symbolic Verifier CLI (`verify_dossier.py`).

Combines:
  1) Layer 1 Treaty Registry lookup (`data/treaty_registry.json`, 46 active CoE
     States + former Contracting Party Russia) -> authoritatively overrides
     caller-supplied dates/statuses and flags any conflict as an internal contradiction.
  2) Layer 2 Compiled Lean 4 Verifier (`lean/.lake/build/bin/echr verify --stdin`)
     covering Vertical A (M3 x M6 x M2 x M4) and Vertical B (M5 x M4 x M9 x M2 + M8).
  3) Layer 1 Exhaustive HUDOC Citation Checker (`data/hudoc_complete_catalog.json.gz`,
     83,089 official judgments, decisions, and advisory-opinion collection records,
     1955-2026) with 6-tier `originatingbody` institutional formation hierarchy
     (`GC`, `PL_COURT`, `CH`, `AO`, `CM`, `COMM`, plus `OT` unclassified), strict
     single-record joint matching, and authoritative `precedent_authority` enrichment.

Exit codes:
  0 = no contradicted/premature claims and no citation mismatches
  2 = at least one contradicted/premature claim or citation mismatch detected
  1 = invalid JSON / schema / runtime error
"""
import argparse
import datetime
import gzip
import hashlib
import json
import os
import re
import subprocess
import sys
import unicodedata

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_BIN = os.path.join(ROOT, "lean", ".lake", "build", "bin", "echr")
TREATY_PATH = os.path.join(ROOT, "data", "treaty_registry.json")
HUDOC_PATH = os.path.join(ROOT, "data", "hudoc_complete_catalog.json.gz")


def is_valid_calendar_date(s: str) -> bool:
    if not s or not re.match(r"^\d{4}-\d{2}-\d{2}$", s):
        return False
    try:
        datetime.date(int(s[0:4]), int(s[5:7]), int(s[8:10]))
        return True
    except ValueError:
        return False


def load_treaty_registry():
    with open(TREATY_PATH, "r", encoding="utf-8") as f:
        return json.load(f)


# Letters that NFKD does not decompose into an ASCII base letter; without this map they would be
# silently dropped by the ASCII fold ("Kılıç" -> "KLC", "Łukasz" -> "UKASZ"), so a lower-case
# Turkish/Polish/Nordic/South-Slavic case name would never match its upper-case HUDOC title.
_TITLE_FOLD_MAP = str.maketrans({
    "ı": "i", "İ": "I",
    "ł": "l", "Ł": "L",
    "đ": "d", "Đ": "D", "ð": "d", "Ð": "D",
    "ø": "o", "Ø": "O",
    "þ": "th", "Þ": "TH",
    "æ": "ae", "Æ": "AE",
    "œ": "oe", "Œ": "OE",
    "ħ": "h", "Ħ": "H",
    "ß": "ss",
})


def normalize_title(t: str) -> str:
    s = (t or "").translate(_TITLE_FOLD_MAP)
    s = unicodedata.normalize("NFKD", s).encode("ascii", "ignore").decode("ascii").upper()
    s = re.sub(r"^CASE OF\s+", "", s)
    s = re.sub(r"^AFFAIRE\s+", "", s)
    s = re.sub(r"\s*\(DEC\.?\)", "", s)
    s = re.sub(r"\s*\[GC\]", "", s)
    s = re.sub(r"[^A-Z0-9]+", " ", s).strip()
    return s


RESPONDENT_ALIASES = {
    "TURKIYE": "TURKEY",
    "TURQUIE": "TURKEY",
    "ROYAUME UNI": "UNITED KINGDOM",
    "UK": "UNITED KINGDOM",
    "RUSSIAN FEDERATION": "RUSSIA",
    "RUSSIE": "RUSSIA",
    "FEDERATION DE RUSSIE": "RUSSIA",
    "ALLEMAGNE": "GERMANY",
    "ITALIE": "ITALY",
    "ESPAGNE": "SPAIN",
    "POLOGNE": "POLAND",
    "GRECE": "GREECE",
    "BELGIQUE": "BELGIUM",
    "PAYS BAS": "NETHERLANDS",
    "THE NETHERLANDS": "NETHERLANDS",
    "SUISSE": "SWITZERLAND",
    "SUEDE": "SWEDEN",
    "NORVEGE": "NORWAY",
    "AUTRICHE": "AUSTRIA",
    "HONGRIE": "HUNGARY",
    "ROUMANIE": "ROMANIA",
    "BULGARIE": "BULGARIA",
    "CROATIE": "CROATIA",
    "SERBIE": "SERBIA",
    "SLOVAQUIE": "SLOVAKIA",
    "SLOVENIE": "SLOVENIA",
    "REPUBLIQUE TCHEQUE": "CZECH REPUBLIC",
    "CZECHIA": "CZECH REPUBLIC",
    "LITUANIE": "LITHUANIA",
    "LETTONIE": "LATVIA",
    "ESTONIE": "ESTONIA",
    "FINLANDE": "FINLAND",
    "IRLANDE": "IRELAND",
    "ISLANDE": "ICELAND",
    "CHYPRE": "CYPRUS",
    "ARMENIE": "ARMENIA",
    "AZERBAIDJAN": "AZERBAIJAN",
    "GEORGIE": "GEORGIA",
    "MOLDAVIE": "MOLDOVA",
    "REPUBLIC OF MOLDOVA": "MOLDOVA",
    "REPUBLIQUE DE MOLDOVA": "MOLDOVA",
    "BOSNIE HERZEGOVINE": "BOSNIA AND HERZEGOVINA",
    "MACEDOINE DU NORD": "NORTH MACEDONIA",
    "ALBANIE": "ALBANIA",
    "DANEMARK": "DENMARK",
}

TITLE_STOPWORDS = {
    "V", "C", "THE", "AND", "OTHERS", "AUTRES", "OF", "NO", "IN", "RE",
    "CASE", "AFFAIRE", "ET", "DE", "LA", "LE", "LES", "DU", "DES",
}


def split_parties(norm_title: str) -> tuple[str, str | None]:
    """Split a normalized title into (applicant_side, respondent_side_or_None)."""
    if norm_title.startswith("V ") or norm_title.startswith("C "):
        return "", norm_title[2:].strip()
    for sep in (" V ", " C "):
        if sep in norm_title:
            left, right = norm_title.split(sep, 1)
            return left.strip(), right.strip()
    return norm_title, None


# One longest-first alternation so that a multi-word alias ("FEDERATION DE RUSSIE") is rewritten
# before any shorter alias it contains ("RUSSIE"); applying the aliases one by one in dict order
# turned "FEDERATION DE RUSSIE" into the unmatched "FEDERATION DE RUSSIA".
_RESPONDENT_ALIAS_RE = re.compile(
    r"\b(?:" + "|".join(re.escape(k) for k in sorted(RESPONDENT_ALIASES, key=len, reverse=True)) + r")\b"
)


def normalize_respondent_side(resp: str) -> str:
    s = resp.strip()
    # Strip trailing parenthetical-turned-tokens like "AND OTHERS" / "ET AUTRES"
    s = re.sub(r"\b(AND OTHERS|ET AUTRES)\b", "", s).strip()
    s = re.sub(r"\s+", " ", s).strip()
    s = _RESPONDENT_ALIAS_RE.sub(lambda m: RESPONDENT_ALIASES[m.group(0)], s)
    return s.strip()


_CANON_DROP_WORDS = frozenset({"THE", "AND", "ET"})
_CANON_APPLICANT_WORDS = {"ET": "AND", "AUTRES": "OTHERS"}


def canonical_title_key(norm_title: str) -> str:
    """Respondent-alias-insensitive lookup key ("SALDUZ V TURKIYE" == "SALDUZ V TURKEY",
    "X C ROYAUME UNI" == "X V UNITED KINGDOM"), used only as a fallback when the exact
    normalized title has no HUDOC record (e.g. across the 2022 Turkey/Turkiye renaming)."""
    applicant, respondent = split_parties(norm_title)
    if not applicant or respondent is None:
        return norm_title
    resp = normalize_respondent_side(respondent)
    resp = " ".join(w for w in resp.split() if w not in _CANON_DROP_WORDS)
    appl = " ".join(_CANON_APPLICANT_WORDS.get(w, w) for w in applicant.split())
    return f"{appl} V {resp}" if resp else norm_title


def sides_compatible(a: str, b: str) -> bool:
    if not a or not b:
        return False
    if a == b:
        return True
    ta = [w for w in a.split() if w not in TITLE_STOPWORDS]
    tb = [w for w in b.split() if w not in TITLE_STOPWORDS]
    if not ta or not tb:
        return a == b
    sa, sb = set(ta), set(tb)
    common = sa & sb
    if not common:
        return False
    return (len(common) / min(len(sa), len(sb))) >= 0.5


def titles_compatible(claimed_title: str, record_title: str) -> bool:
    nc = normalize_title(claimed_title)
    nr = normalize_title(record_title)
    if not nc or not nr:
        return True
    if nc == nr:
        return True
    ac, rc = split_parties(nc)
    ar, rr = split_parties(nr)
    # Applicant side MUST be non-empty and match the record's applicant side
    # (prevents bare respondent names like "Turkey" or "v. Turkey" from matching "Salduz v. Turkey").
    if not ac or not sides_compatible(ac, ar):
        return False
    # If the caller named a respondent state, every claimed respondent token must appear
    # in the record's normalized respondent side (prevents "Salduz v. France" and
    # "Salduz v. France and Turkey" from matching "Salduz v. Turkey").
    if rc is not None:
        if rr is None:
            return False
        nrc = normalize_respondent_side(rc)
        nrr = normalize_respondent_side(rr)
        if not nrc or not nrr:
            return False
        tc = {w for w in nrc.split() if w not in TITLE_STOPWORDS}
        tr = {w for w in nrr.split() if w not in TITLE_STOPWORDS}
        if not tc or not tr or not tc.issubset(tr):
            return False
    return True


def load_hudoc_index():
    with gzip.open(HUDOC_PATH, "rt", encoding="utf-8") as f:
        records = json.load(f)
    by_id = {}
    by_appno = {}
    by_norm_title = {}
    by_canon_title = {}
    for rec in records:
        by_id[rec["id"]] = rec
        app_raw = rec.get("a") or ""
        for part in app_raw.split(";"):
            p = part.strip().rstrip("+").strip()
            if p:
                by_appno.setdefault(p, []).append(rec)
        nt = normalize_title(rec.get("t") or "")
        if nt:
            by_norm_title.setdefault(nt, []).append(rec)
            by_canon_title.setdefault(canonical_title_key(nt), []).append(rec)
    return records, by_id, by_appno, by_norm_title, by_canon_title


def select_binding_interval(inst: dict, ev: str) -> tuple[str | None, str | None, list[dict]]:
    """Select the authoritative (start, end) binding interval for `ev` from `inst['bindingIntervals']`.
    Handles successor-state continuity (e.g. MNE 2004-03-03, CZE/SVK 1992-03-18) and historical
    denunciation/re-ratification intervals (e.g. GRC ECHR 1953-09-03..1970-06-13 & 1974-11-28..null).
    Boundary rule matches Lean `deriveProtocolBinding`: bound iff `start <= ev` and `(end is None or ev < end)`.
    """
    intervals = inst.get("bindingIntervals") or []
    if not intervals:
        eff_eif = inst.get("effectiveEntryIntoForce") or inst.get("entryIntoForce")
        return eff_eif, inst.get("cessationDate"), []
    if ev and re.match(r"^\d{4}-\d{2}-\d{2}$", ev):
        # 1. If event falls inside any active binding interval, return that exact interval.
        for iv in intervals:
            st = iv.get("start")
            en = iv.get("end")
            if st and st <= ev and (en is None or ev < en):
                return st, en, intervals
        # 2. If event falls on/after an interval's end (historical denunciation gap or final cessation),
        #    return the latest ended interval prior to/at `ev` so Lean derives not_ratified_or_not_yet_in_force.
        ended = [iv for iv in intervals if iv.get("end") is not None and iv["end"] <= ev]
        if ended:
            last_ended = sorted(ended, key=lambda x: x["end"])[-1]
            return last_ended.get("start"), last_ended.get("end"), intervals
        # 3. Otherwise event is strictly before the earliest interval start.
        first_iv = sorted(intervals, key=lambda x: x.get("start") or "")[0]
        return first_iv.get("start"), first_iv.get("end"), intervals
    eff_eif = inst.get("effectiveEntryIntoForce") or inst.get("entryIntoForce")
    return eff_eif, inst.get("cessationDate"), intervals


def enrich_protocol_claims(claims: list, treaty_reg: dict) -> tuple[list, dict]:
    """Authoritatively bind `protocol_binding`, `p7_art4_ne_bis_in_idem`, and
    `art57_reservation` claims to `data/treaty_registry.json` (schema v2.0.0,
    316 exact-day ratified/ceased bindings across 46 active CoE States + former party Russia).
    Caller-supplied fields can NEVER override official registry values; any conflicting
    user-supplied status or date is recorded in `internalContradictions`.
    """
    enriched = []
    registry_meta_by_idx = {}
    treaties = treaty_reg["treaties"]
    states = treaty_reg["states"]
    for idx, c in enumerate(claims):
        if not isinstance(c, dict):
            raise SchemaError(f"claims[{idx}] must be a JSON object")
        c2 = dict(c)
        kind = parse_strict_opt_str(c2, "kind")
        if kind in ("protocol_binding", "p7_art4_ne_bis_in_idem"):
            sc = parse_strict_opt_str(c2, "stateCode").upper()
            pr = "P7" if kind == "p7_art4_ne_bis_in_idem" else parse_strict_opt_str(c2, "protocol").upper()
            if sc:
                c2["stateCode"] = sc
            if pr and kind == "protocol_binding":
                c2["protocol"] = pr
            st_obj = states.get(sc) if sc else None
            tr_obj = treaties.get(pr) if pr else None
            conflicts = parse_strict_str_list(c2, "internalContradictions")
            if st_obj and pr and pr in st_obj["instruments"]:
                inst = st_obj["instruments"][pr]
                auth_status = inst["status"] if inst["datePrecision"] != "status_only" else "status_only"
                ev = parse_strict_opt_str(c2, "eventDate")
                auth_eif, auth_den, intervals = select_binding_interval(inst, ev)

                # General treaty entry-into-force floor check (fallback if status_only ever appeared)
                gen_eif = tr_obj.get("generalEntryIntoForce") if tr_obj else None
                if ev and gen_eif and re.match(r"^\d{4}-\d{2}-\d{2}$", ev) and ev < gen_eif and auth_status == "status_only":
                    auth_status = "ratified"
                    auth_eif = gen_eif

                # Detect any caller attempt to contradict authoritative treaty registry
                user_status = parse_strict_opt_str(c2, "registryStatus")
                if user_status and user_status != auth_status:
                    conflicts.append(
                        f"TreatyRegistry:caller_status '{user_status}' conflicts with authoritative registry '{auth_status}' for {sc}/{pr}"
                    )
                valid_eifs = {
                    x for x in (
                        [inst.get("entryIntoForce"), inst.get("effectiveEntryIntoForce"), inst.get("continuityEntryIntoForce")]
                        + [iv.get("start") for iv in intervals]
                    )
                    if x
                }
                user_eif = parse_strict_opt_str(c2, "entryIntoForceDate")
                if user_eif and (not valid_eifs or user_eif not in valid_eifs):
                    conflicts.append(
                        f"TreatyRegistry:caller_entryIntoForceDate '{user_eif}' conflicts with authoritative registry '{auth_eif}' for {sc}/{pr}"
                    )
                valid_dens = {
                    x for x in ([inst.get("cessationDate")] + [iv.get("end") for iv in intervals])
                    if x
                }
                user_den = parse_strict_opt_str(c2, "denunciationEffectiveDate")
                if user_den and (not valid_dens or user_den not in valid_dens):
                    conflicts.append(
                        f"TreatyRegistry:caller_denunciationEffectiveDate '{user_den}' conflicts with authoritative registry '{auth_den}' for {sc}/{pr}"
                    )

                # Authoritatively overwrite with official registry interval values
                c2["registryStatus"] = auth_status
                if auth_eif is not None:
                    c2["entryIntoForceDate"] = auth_eif
                else:
                    c2.pop("entryIntoForceDate", None)
                if auth_den is not None:
                    c2["denunciationEffectiveDate"] = auth_den
                else:
                    c2.pop("denunciationEffectiveDate", None)
                if conflicts:
                    c2["internalContradictions"] = conflicts
                registry_meta_by_idx[idx] = {
                    "stateCode": sc,
                    "stateName": st_obj["name"],
                    "protocol": pr,
                    "status": inst["status"],
                    "signatureDate": inst.get("signatureDate"),
                    "ratificationDate": inst.get("ratificationDate"),
                    "entryIntoForce": inst.get("entryIntoForce"),
                    "effectiveEntryIntoForce": inst.get("effectiveEntryIntoForce"),
                    "cessationDate": inst.get("cessationDate"),
                    "continuityEntryIntoForce": inst.get("continuityEntryIntoForce"),
                    "bindingIntervals": intervals,
                    "declarationsCount": inst.get("declarationsCount", 0),
                    "territorialExtensionsCount": len(inst.get("territorialExtensions", [])),
                }
            else:
                # Missing or unknown state/protocol: NEVER trust caller-supplied treaty dates!
                if (
                    parse_strict_opt_str(c2, "entryIntoForceDate")
                    or parse_strict_opt_str(c2, "denunciationEffectiveDate")
                    or parse_strict_opt_str(c2, "registryStatus")
                ):
                    conflicts.append(
                        f"TreatyRegistry:unverified_caller_dates_rejected_for_missing_or_unknown_entry '{sc or 'MISSING'}/{pr or 'MISSING'}'"
                    )
                c2["registryStatus"] = "unknown_state_or_protocol"
                c2.pop("entryIntoForceDate", None)
                c2.pop("denunciationEffectiveDate", None)
                if conflicts:
                    c2["internalContradictions"] = conflicts
        elif kind == "art57_reservation":
            sc = parse_strict_opt_str(c2, "stateCode").upper()
            inst_code = parse_strict_opt_str(c2, "instrument").upper()
            # Strictly validate optional date fields and contradiction list so non-string spoofing fails cleanly (exit 1)
            ev = parse_strict_opt_str(c2, "eventDate")
            user_eif = parse_strict_opt_str(c2, "entryIntoForceDate")
            user_den = parse_strict_opt_str(c2, "denunciationEffectiveDate")
            conflicts = parse_strict_str_list(c2, "internalContradictions")
            raw_active = c2.get("inForceAndNotWithdrawnAtEventDate")
            claims_active_res = (raw_active is True) or (
                isinstance(raw_active, str) and raw_active.strip().lower() == "yes"
            )
            if sc:
                c2["stateCode"] = sc
                if sc not in states:
                    conflicts.append(
                        f"TreatyRegistry:unknown_stateCode '{sc}' not found in 47-state Treaty Registry"
                    )
                elif inst_code and inst_code not in states[sc]["instruments"]:
                    conflicts.append(
                        f"TreatyRegistry:unknown_instrument '{inst_code}' for state '{sc}'"
                    )
                elif inst_code:
                    inst = states[sc]["instruments"][inst_code]
                    intervals = inst.get("bindingIntervals") or []
                    if inst["status"] in ("signed_only", "not_signed"):
                        conflicts.append(
                            f"TreatyRegistry:state '{sc}' has not ratified '{inst_code}' (status='{inst['status']}'); Art. 57 reservation cannot operate on an unratified instrument"
                        )
                    elif claims_active_res and inst.get("declarationsCount", 0) == 0:
                        conflicts.append(
                            f"TreatyRegistry:state '{sc}' has 0 recorded reservations/declarations for '{inst_code}' in official registry; cannot assert active Art. 57 reservation"
                        )
                    valid_eifs = {
                        x for x in (
                            [inst.get("entryIntoForce"), inst.get("effectiveEntryIntoForce"), inst.get("continuityEntryIntoForce")]
                            + [iv.get("start") for iv in intervals]
                        )
                        if x
                    }
                    if user_eif and (not valid_eifs or user_eif not in valid_eifs):
                        conflicts.append(
                            f"TreatyRegistry:caller_entryIntoForceDate '{user_eif}' conflicts with authoritative registry '{inst.get('entryIntoForce')}' for {sc}/{inst_code}"
                        )
                    valid_dens = {
                        x for x in ([inst.get("cessationDate")] + [iv.get("end") for iv in intervals])
                        if x
                    }
                    if user_den and (not valid_dens or user_den not in valid_dens):
                        conflicts.append(
                            f"TreatyRegistry:caller_denunciationEffectiveDate '{user_den}' conflicts with authoritative registry '{inst.get('cessationDate')}' for {sc}/{inst_code}"
                        )
                    if ev:
                        if not is_valid_calendar_date(ev):
                            conflicts.append(
                                f"TreatyRegistry:invalid_calendar_eventDate '{ev}' for {sc}/{inst_code} (expected valid YYYY-MM-DD)"
                            )
                        elif inst["status"] in ("ratified", "ceased"):
                            bound_on_ev = any(
                                iv.get("start") and iv["start"] <= ev and (iv.get("end") is None or ev < iv["end"])
                                for iv in intervals
                            )
                            if not bound_on_ev:
                                conflicts.append(
                                    f"TreatyRegistry:state '{sc}' was not bound to '{inst_code}' on eventDate '{ev}'; Art. 57 reservation cannot operate outside binding intervals"
                                )
                    registry_meta_by_idx[idx] = {
                        "stateCode": sc,
                        "stateName": states[sc]["name"],
                        "instrument": inst_code,
                        "status": inst["status"],
                        "entryIntoForce": inst.get("entryIntoForce"),
                        "effectiveEntryIntoForce": inst.get("effectiveEntryIntoForce"),
                        "bindingIntervals": intervals,
                        "declarationsCount": inst.get("declarationsCount", 0),
                        "declarationsSourceUrl": inst.get("declarationsSourceUrl"),
                        "declarations": inst.get("declarations", []),
                    }
            elif ev and not is_valid_calendar_date(ev):
                conflicts.append(
                    f"TreatyRegistry:invalid_calendar_eventDate '{ev}' (expected valid YYYY-MM-DD)"
                )
            if conflicts:
                c2["internalContradictions"] = conflicts
        enriched.append(c2)
    return enriched, registry_meta_by_idx


FORMATION_ALIASES = {
    "GC": "GC",
    "GRANDCHAMBER": "GC",
    "GRAND_CHAMBER": "GC",
    "PL_COURT": "PL_COURT",
    "PLENARY_COURT": "PL_COURT",
    "PLENARYCOURT": "PL_COURT",
    "CH": "CH",
    "CHAMBER": "CH",
    "AO": "AO",
    "ADVISORY": "AO",
    "ADVISORY_OPINION": "AO",
    "ADVISORYOPINION": "AO",
    "CM": "CM",
    "COMMITTEE": "CM",
    "COMM": "COMM",
    "COMMISSION": "COMM",
    "OT": "OT",
    "UNCLASSIFIED": "OT",
    "UNKNOWN": "OT",
}


def normalize_formation_alias(val: str) -> str:
    raw = (val or "").strip().upper()
    return FORMATION_ALIASES.get(raw, raw)


_APPNO_PREFIX_RE = re.compile(r"^(?:(?:application|requ[eê]te|req\.?|app\.?)\s*)?(?:n(?:o|os|°|º)\.?\s*)?", re.I)
_APPNO_CORE_RE = re.compile(r"^(\d{1,6})\s*/\s*(\d{2}|\d{4})$")


def canonical_appno(raw: str) -> str:
    """Map common citation spellings of an application number onto HUDOC's canonical
    `NNNNN/YY` form: "no. 36391/02", "Application no. 36391/02", "36391 / 02" and
    "36391/2002" all become "36391/02". Anything that does not parse is returned stripped
    and unchanged, so a malformed number still surfaces as an appno mismatch."""
    s = (raw or "").strip()
    core = _APPNO_PREFIX_RE.sub("", s, count=1).strip()
    m = _APPNO_CORE_RE.match(core)
    if not m:
        return s
    num, year = m.group(1), m.group(2)
    if len(year) == 4:
        if not (1950 <= int(year) <= 2099):
            return s
        year = year[2:]
    return f"{num}/{year}"


def extract_appno_set(app_raw: str) -> set[str]:
    return {p.strip().rstrip("+").strip() for p in (app_raw or "").split(";") if p.strip()}


class SchemaError(ValueError):
    """Raised when caller JSON violates field-type schema (mapped cleanly to exit 1)."""


# The only two Article 46 § 4 infringement judgments ever delivered by the ECtHR Grand Chamber:
#   - 001-193543: Ilgar Mammadov v. Azerbaijan (Art. 46 § 4, 2019-05-29)
#   - 001-218516: Kavala v. Türkiye (Art. 46 § 4, 2022-07-11)
KNOWN_ART46_4_ITEMIDS = {"001-193543", "001-218516"}


def parse_strict_opt_str(obj: dict, key: str, allow_int: bool = False) -> str:
    if key not in obj or obj[key] is None:
        return ""
    val = obj[key]
    if isinstance(val, str):
        return val.strip()
    if allow_int and isinstance(val, int) and not isinstance(val, bool):
        return str(val).strip()
    raise SchemaError(f"Field '{key}': expected string (got {type(val).__name__})")


def parse_strict_str_list(obj: dict, key: str) -> list[str]:
    raw = obj.get(key)
    if raw is None:
        return []
    if not isinstance(raw, list):
        raise SchemaError(f"Field '{key}': expected array of strings (got {type(raw).__name__})")
    out: list[str] = []
    for i, item in enumerate(raw):
        if not isinstance(item, str):
            raise SchemaError(f"Field '{key}[{i}]': expected string (got {type(item).__name__})")
        out.append(item)
    return out


def parse_strict_bool_flag(obj: dict, key: str) -> bool:
    """Strictly parse optional boolean flags (`claimedBinding`, `claimedNovelPrecedent`, etc.).
    Accepts bool, 'true'/'false'/'yes'/'no' strings, and 1/0 integers; rejects anything else (exit 1).
    Prevents string/int coercion bypasses like `"claimedBinding": "true"` silently reading as False.
    """
    if key not in obj or obj[key] is None:
        return False
    val = obj[key]
    if isinstance(val, bool):
        return val
    if isinstance(val, int) and val in (0, 1):
        return bool(val)
    if isinstance(val, str):
        lo = val.strip().lower()
        if lo in ("true", "yes", "1"):
            return True
        if lo in ("false", "no", "0", ""):
            return False
    raise SchemaError(f"Field '{key}': expected boolean (got {val!r})")


def classify_hudoc_doc_kind(rec: dict) -> str:
    k = rec.get("k") or ""
    if k == "J":
        return "judgment"
    if k == "D":
        return "decision"
    if k == "A":
        tl = (rec.get("t") or "").lower()
        if "legal summary" in tl or "résumé juridique" in tl or "resume juridique" in tl:
            return "advisory_legal_summary"
        if (tl.startswith("decision ") or tl.startswith("décision ")) and "summary" not in tl and "résumé" not in tl:
            return "advisory_request_decision"
        return "advisory_opinion_text"
    return "unknown"


def is_non_referral_gc_title(title: str) -> bool:
    tl = (title or "").lower()
    return any(
        kw in tl
        for kw in (
            "just satisfaction",
            "satisfaction équitable",
            "satisfaction equitable",
            "article 41",
            "art. 41",
            "article 50",
            "art. 50",
            "article 46",
            "art. 46",
            "infringement",
            "revision",
            "révision",
            "interpretation",
            "interprétation",
            "striking out",
            "radiation",
        )
    )


def is_art43_merits_gc_candidate(rec: dict) -> bool:
    """True when a Grand Chamber judgment is a plausible Art. 43 referral judgment
    (including GC judgments overturning a Chamber judgment on admissibility/preliminary
    objections where HUDOC violation/nonviolation lists are empty, e.g. Kovacevic, CGAS,
    Lautsi, Hirst, Zolotukhin; excludes Art. 46 § 4 infringement judgments, Art. 41/50
    just-satisfaction judgments, Rule 79-80 revision/interpretation, and striking-out titles)."""
    if rec.get("f") != "GC" or rec.get("k") != "J":
        return False
    if rec["id"] in KNOWN_ART46_4_ITEMIDS:
        return False
    v_list = rec.get("v") or []
    if any(x == "46-4" or x.startswith("46-4") for x in v_list):
        return False
    if is_non_referral_gc_title(rec.get("t") or ""):
        return False
    return True


def infer_non_referral_proceeding(c_rec: dict, b_rec: dict | None = None) -> str | None:
    """Detect definite non-referral same-application proceedings directly from HUDOC metadata.
    Runs even when only `challengerItemId` is supplied (without `baselineItemId`)."""
    cid = c_rec["id"]
    cv = c_rec.get("v") or []
    ct = (c_rec.get("t") or "").lower()
    if cid in KNOWN_ART46_4_ITEMIDS or any(x == "46-4" or x.startswith("46-4") for x in cv) or "article 46" in ct:
        return "art46_4_infringement"
    if any(kw in ct for kw in ("just satisfaction", "satisfaction équitable", "satisfaction equitable", "article 50")):
        return "art41_just_satisfaction"
    if any(kw in ct for kw in ("revision", "révision", "interpretation", "interprétation")):
        return "revision_or_interpretation"
    if b_rec is not None and c_rec.get("k") != b_rec.get("k") and {c_rec.get("k"), b_rec.get("k")} == {"D", "J"}:
        return "admissibility_vs_merits"
    return None


def enrich_precedent_authority_claims(claims: list, by_id: dict) -> list:
    """Authoritatively bind `precedent_authority` claims referencing HUDOC itemids
    (`challengerItemId`, `baselineItemId`) to the official 83,089-record HUDOC catalog.
    Caller-supplied formations, dates, doc kinds, or `sameApplication` flags can NEVER
    override official HUDOC metadata; conflicts are recorded in `internalContradictions`.
    Both itemid fields are popped after authoritative resolution before invoking Lean.
    """
    enriched = []
    for c in claims:
        if not isinstance(c, dict):
            raise SchemaError("Each entry in 'claims' must be a JSON object")
        c2 = dict(c)
        if c2.get("kind") == "precedent_authority":
            conflicts = parse_strict_str_list(c2, "internalContradictions")
            c_rec = None
            b_rec = None
            for role, id_key, form_key, date_key, kind_key in (
                ("challenger", "challengerItemId", "challengerFormation", "challengerDate", "challengerDocKind"),
                ("baseline", "baselineItemId", "baselineFormation", "baselineDate", "baselineDocKind"),
            ):
                if id_key in c2:
                    raw_id = c2.pop(id_key)
                    if not isinstance(raw_id, str) or not raw_id.strip():
                        conflicts.append(
                            f"HUDOC:invalid_or_null_{role}_itemid ({raw_id!r}); authoritative HUDOC binding failed"
                        )
                        c2[form_key] = "OT"
                        c2.pop(date_key, None)
                    else:
                        iid = raw_id.strip()
                        if iid not in by_id:
                            conflicts.append(
                                f"HUDOC:unknown_{role}_itemid '{iid}' not found in {len(by_id):,}-record HUDOC catalog"
                            )
                            c2[form_key] = "OT"
                            c2.pop(date_key, None)
                        else:
                            rec = by_id[iid]
                            if role == "challenger":
                                c_rec = rec
                            else:
                                b_rec = rec
                            auth_f = rec.get("f") or "OT"
                            auth_d = rec.get("d") or ""
                            auth_dk = classify_hudoc_doc_kind(rec)
                            user_f_raw = parse_strict_opt_str(c2, form_key)
                            user_f = normalize_formation_alias(user_f_raw)
                            if user_f and user_f != auth_f:
                                conflicts.append(
                                    f"HUDOC:caller_{form_key} '{user_f_raw}' conflicts with official HUDOC formation '{auth_f}' for {iid}"
                                )
                            user_d = parse_strict_opt_str(c2, date_key)
                            if user_d and auth_d and user_d != auth_d:
                                conflicts.append(
                                    f"HUDOC:caller_{date_key} '{user_d}' conflicts with official HUDOC date '{auth_d}' for {iid}"
                                )
                            user_dk = parse_strict_opt_str(c2, kind_key).lower()
                            if user_dk and user_dk != auth_dk:
                                conflicts.append(
                                    f"HUDOC:caller_{kind_key} '{user_dk}' conflicts with official HUDOC document kind '{auth_dk}' for {iid}"
                                )
                            c2[form_key] = auth_f
                            c2[kind_key] = auth_dk
                            if auth_d:
                                c2[date_key] = auth_d
                            else:
                                c2.pop(date_key, None)
            if c_rec is not None and b_rec is not None:
                c_apps = extract_appno_set(c_rec.get("a") or "")
                b_apps = extract_appno_set(b_rec.get("a") or "")
                if c_apps and b_apps:
                    auth_same = "yes" if bool(c_apps & b_apps) else "no"
                    raw_user_same = c2.get("sameApplication")
                    user_same = None
                    if raw_user_same is True or (isinstance(raw_user_same, str) and raw_user_same.strip().lower() == "yes"):
                        user_same = "yes"
                    elif raw_user_same is False or (isinstance(raw_user_same, str) and raw_user_same.strip().lower() == "no"):
                        user_same = "no"
                    if user_same is not None and user_same != auth_same:
                        conflicts.append(
                            f"HUDOC:caller_sameApplication '{raw_user_same}' conflicts with official appno comparison '{auth_same}' ({c_rec['id']} vs {b_rec['id']})"
                        )
                    c2["sameApplication"] = auth_same
            # Always enforce challenger non-referral proceeding posture (e.g. Art. 46 § 4
            # Kavala/Ilgar Mammadov, Art. 41 just satisfaction, revision) even when ONLY
            # challengerItemId is given without baselineItemId!
            if c_rec is not None:
                eff_same = c2.get("sameApplication")
                is_same_app = eff_same is True or (isinstance(eff_same, str) and eff_same.strip().lower() == "yes")
                inferred_proc = infer_non_referral_proceeding(c_rec, b_rec)
                if inferred_proc is not None and (is_same_app or c2.get("sameApplicationProceeding")):
                    user_proc = parse_strict_opt_str(c2, "sameApplicationProceeding").lower()
                    if user_proc and user_proc != inferred_proc:
                        conflicts.append(
                            f"HUDOC:caller_sameApplicationProceeding '{user_proc}' conflicts with official non-referral proceeding '{inferred_proc}' ({c_rec['id']})"
                        )
                    c2["sameApplicationProceeding"] = inferred_proc
            if conflicts:
                c2["internalContradictions"] = conflicts
        enriched.append(c2)
    return enriched


def evaluate_record_against_citation(
    rec: dict, cit: dict, all_candidates: list, by_appno: dict | None = None
) -> tuple[list[str], list[str]]:
    """Check ALL supplied citation fields jointly against ONE single HUDOC record."""
    mismatches = []
    notes = []

    appno = canonical_appno(parse_strict_opt_str(cit, "appno"))
    case_name = parse_strict_opt_str(cit, "caseName")
    claimed_formation = normalize_formation_alias(parse_strict_opt_str(cit, "claimedFormation"))
    claimed_resp = parse_strict_opt_str(cit, "claimedRespondent").upper()
    claimed_year = parse_strict_opt_str(cit, "claimedYear", allow_int=True)
    claimed_kind = parse_strict_opt_str(cit, "claimedKind").upper()
    claimed_viol = parse_strict_opt_str(cit, "claimedViolationArticle", allow_int=True)
    claimed_nonviol = parse_strict_opt_str(cit, "claimedNonViolationArticle", allow_int=True)
    claimed_binding = parse_strict_bool_flag(cit, "claimedBinding")
    claimed_novel_precedent = parse_strict_bool_flag(cit, "claimedNovelPrecedent")
    allow_superseded_chamber = parse_strict_bool_flag(cit, "allowSupersededChamber")

    if appno:
        rec_apps = [p.strip().rstrip("+").strip() for p in (rec.get("a") or "").split(";") if p.strip()]
        if rec_apps and appno not in rec_apps:
            mismatches.append(
                f"appno_mismatch: claimed '{appno}', HUDOC record {rec['id']} has appno '{rec.get('a')}'."
            )

    if case_name and not titles_compatible(case_name, rec.get("t") or ""):
        mismatches.append(
            f"case_name_mismatch: claimed '{case_name}', HUDOC record {rec['id']} is titled '{rec.get('t')}'."
        )

    # Check both candidate list and same-appno records in HUDOC for a superseding Art. 43
    # Grand Chamber merits judgment (explicitly excluding Art. 46 § 4 infringement, Art. 41
    # just-satisfaction, and Rule 79-80 revision/interpretation judgments!).
    gc_pool = list(all_candidates)
    if by_appno:
        for ap in extract_appno_set(rec.get("a") or ""):
            gc_pool.extend(by_appno.get(ap, []))
    seen_gc = set()
    merits_gc_judgments = []
    for r in gc_pool:
        if is_art43_merits_gc_candidate(r) and r["id"] not in seen_gc:
            seen_gc.add(r["id"])
            merits_gc_judgments.append(r)

    if claimed_formation == "CH" and merits_gc_judgments and rec.get("k") == "J":
        gc = sorted(merits_gc_judgments, key=lambda x: x.get("d", ""), reverse=True)[0]
        if rec.get("f") == "GC" or (claimed_year and gc.get("d", "").startswith(claimed_year)):
            mismatches.append(
                f"formation_mismatch: {gc['t']} ({gc['d']}, {gc['id']}) is a Grand Chamber (GC) judgment, not Chamber (CH)."
            )
        elif not allow_superseded_chamber and (
            (rec.get("d") and gc.get("d", "") > rec.get("d", ""))
            or (not claimed_year or claimed_year < gc.get("d", "")[:4])
        ):
            mismatches.append(
                f"chamber_superseded_by_grand_chamber: Grand Chamber merits judgment exists for appno {gc['a']} ({gc['d']}, {gc['id']})."
            )
    elif claimed_formation and rec.get("f") != claimed_formation:
        mismatches.append(
            f"formation_mismatch: claimed '{claimed_formation}', HUDOC record {rec['id']} has '{rec.get('f')}'."
        )
    elif (
        claimed_formation == "CH"
        and not allow_superseded_chamber
        and rec.get("f") == "CH"
        and rec.get("k") == "D"
        and not parse_strict_opt_str(cit, "itemid")
        and claimed_kind != "D"
        and merits_gc_judgments
    ):
        # When citing by appno + claimedFormation='CH' (without pinning an itemid or claimedKind='D'),
        # do NOT let an earlier Chamber admissibility decision mask a superseded Chamber merits judgment
        # on the same application (e.g. Salduz 36391/02 has CH-D 001-73406, superseded CH-J 001-80303,
        # and GC-J 001-89893; whereas Parrillo 46470/11 relinquished under Art. 30 and has NO CH-J).
        superseded_ch_js = [
            r for r in gc_pool
            if r.get("f") == "CH" and r.get("k") == "J"
            and any(r.get("d") and g.get("d", "") > r.get("d", "") for g in merits_gc_judgments)
        ]
        if superseded_ch_js:
            sup_ch = sorted(superseded_ch_js, key=lambda x: x.get("d", ""), reverse=True)[0]
            later_gcs = [g for g in merits_gc_judgments if sup_ch.get("d") and g.get("d", "") > sup_ch.get("d", "")]
            gc = sorted(later_gcs, key=lambda x: x.get("d", ""), reverse=True)[0]
            mismatches.append(
                f"chamber_superseded_by_grand_chamber: Application {rec['a']} has Chamber judgment {sup_ch['id']} ({sup_ch.get('d')}) superseded by Grand Chamber judgment {gc['id']} ({gc['d']}); specify itemid or claimedKind='D' if citing admissibility decision {rec['id']}."
            )
    elif (
        not allow_superseded_chamber
        and rec.get("f") == "CH"
        and rec.get("k") == "J"
        and merits_gc_judgments
    ):
        # Even when claimedFormation is omitted (or claimedBinding=true), citing a superseded
        # Chamber judgment by itemid/appno without allowSupersededChamber=true flags supersession!
        later_gcs = [g for g in merits_gc_judgments if rec.get("d") and g.get("d", "") > rec.get("d", "")]
        if later_gcs:
            gc = sorted(later_gcs, key=lambda x: x.get("d", ""), reverse=True)[0]
            mismatches.append(
                f"chamber_superseded_by_grand_chamber: Chamber judgment {rec['id']} ({rec.get('d')}) was superseded by Grand Chamber merits judgment {gc['id']} ({gc['d']})."
            )

    if claimed_binding and rec.get("f") == "AO":
        mismatches.append(
            f"advisory_opinion_non_binding_p16_art5: HUDOC record {rec['id']} is an Advisory Opinion collection record (AO); under Protocol No. 16 Art. 5 advisory opinions are not legally binding."
        )
    if claimed_binding and rec.get("f") == "COMM":
        mismatches.append(
            f"commission_pre_p11_not_binding_court_judgment: HUDOC record {rec['id']} is a pre-Protocol 11 European Commission of Human Rights (COMM) decision, not a binding Court judgment."
        )
    if claimed_novel_precedent and rec.get("f") == "CM":
        mismatches.append(
            f"committee_wecl_only_art28_1b: HUDOC record {rec['id']} is a 3-judge Committee (CM) ruling confined to Art. 28 § 1(a)-(b) (inadmissibility / WECL); it cannot establish novel precedent."
        )
    if claimed_novel_precedent and rec.get("f") == "COMM":
        mismatches.append(
            f"commission_pre_p11_not_court_precedent: HUDOC record {rec['id']} is a pre-Protocol 11 European Commission of Human Rights (COMM) decision; it cannot establish binding Court precedent."
        )

    if claimed_kind and rec.get("k") != claimed_kind:
        mismatches.append(
            f"kind_mismatch: claimed '{claimed_kind}', HUDOC record {rec['id']} has '{rec.get('k')}'."
        )

    if claimed_resp:
        resps = [x.strip().upper() for x in (rec.get("r") or "").split(";") if x.strip()]
        if resps and claimed_resp not in resps:
            mismatches.append(
                f"respondent_mismatch: claimed '{claimed_resp}', HUDOC record {rec['id']} has respondent '{rec.get('r')}'."
            )

    if claimed_year and rec.get("d") and not rec["d"].startswith(claimed_year):
        mismatches.append(
            f"year_mismatch: claimed '{claimed_year}', HUDOC record {rec['id']} is dated '{rec.get('d')}'."
        )

    v_list = rec.get("v") or []
    nv_list = rec.get("nv") or []
    if claimed_viol:
        if not v_list and not nv_list:
            notes.append(f"article_outcome_out_of_coverage: HUDOC metadata for {rec['id']} has empty violation/nonviolation lists.")
        else:
            in_v = any(x == claimed_viol or x.startswith(claimed_viol + "-") for x in v_list)
            in_nv = any(x == claimed_viol or x.startswith(claimed_viol + "-") for x in nv_list)
            if not in_v and in_nv:
                mismatches.append(
                    f"article_outcome_mismatch: claimed violation of Art. {claimed_viol}, but HUDOC {rec['id']} lists Art. {claimed_viol} only under non-violation ({nv_list})."
                )
            elif not in_v:
                mismatches.append(
                    f"article_outcome_mismatch: claimed violation of Art. {claimed_viol}, not present in HUDOC violation list ({v_list})."
                )
            elif in_v and in_nv:
                notes.append(
                    f"dual_article_outcome_in_hudoc: Art. {claimed_viol} appears in BOTH violation and non-violation lists for {rec['id']} (distinct sub-complaints)."
                )

    if claimed_nonviol:
        if not v_list and not nv_list:
            notes.append(f"article_outcome_out_of_coverage: HUDOC metadata for {rec['id']} has empty violation/nonviolation lists.")
        else:
            in_v = any(x == claimed_nonviol or x.startswith(claimed_nonviol + "-") for x in v_list)
            in_nv = any(x == claimed_nonviol or x.startswith(claimed_nonviol + "-") for x in nv_list)
            if not in_nv and in_v:
                mismatches.append(
                    f"article_outcome_mismatch: claimed non-violation of Art. {claimed_nonviol}, but HUDOC {rec['id']} lists Art. {claimed_nonviol} only under violation ({v_list})."
                )
            elif not in_nv:
                mismatches.append(
                    f"article_outcome_mismatch: claimed non-violation of Art. {claimed_nonviol}, not present in HUDOC non-violation list ({nv_list})."
                )

    return mismatches, notes


def verify_citation(
    cit: dict,
    by_id: dict,
    by_appno: dict,
    by_norm_title: dict,
    by_canon_title: dict | None = None,
) -> dict:
    if not isinstance(cit, dict):
        raise SchemaError("Each entry in 'citations' must be a JSON object")
    cit_id = parse_strict_opt_str(cit, "citationId") or "cit"
    itemid = parse_strict_opt_str(cit, "itemid")
    appno = canonical_appno(parse_strict_opt_str(cit, "appno"))
    case_name = parse_strict_opt_str(cit, "caseName")
    # Validate remaining citation fields up front so invalid types fail cleanly with exit 1
    # even when lookup returns out_of_coverage.
    parse_strict_opt_str(cit, "claimedFormation")
    parse_strict_opt_str(cit, "claimedRespondent")
    parse_strict_opt_str(cit, "claimedYear", allow_int=True)
    parse_strict_opt_str(cit, "claimedKind")
    parse_strict_opt_str(cit, "claimedViolationArticle", allow_int=True)
    parse_strict_opt_str(cit, "claimedNonViolationArticle", allow_int=True)
    parse_strict_bool_flag(cit, "claimedBinding")
    parse_strict_bool_flag(cit, "claimedNovelPrecedent")
    parse_strict_bool_flag(cit, "allowSupersededChamber")

    candidates = []
    match_method = "none"
    if itemid:
        if itemid in by_id:
            candidates = [by_id[itemid]]
            match_method = "itemid"
        elif appno and appno in by_appno:
            known_ids = [r["id"] for r in by_appno[appno][:5]]
            return {
                "citationId": cit_id,
                "status": "mismatch",
                "matchMethod": "appno_with_invalid_itemid",
                "mismatches": [
                    f"itemid_mismatch: claimed HUDOC itemid '{itemid}' does not exist in catalog; appno '{appno}' corresponds to {known_ids}."
                ],
                "notes": [],
                "primaryRecord": {
                    "itemid": by_appno[appno][0]["id"],
                    "title": by_appno[appno][0]["t"],
                    "appno": by_appno[appno][0]["a"],
                    "date": by_appno[appno][0]["d"],
                    "respondent": by_appno[appno][0]["r"],
                    "kind": by_appno[appno][0]["k"],
                    "formation": by_appno[appno][0]["f"],
                    "hudocUrl": f"https://hudoc.echr.coe.int/eng?i={by_appno[appno][0]['id']}",
                },
                "totalMatchingRecords": len(by_appno[appno]),
            }
        else:
            return {
                "citationId": cit_id,
                "status": "out_of_coverage",
                "reason": f"Claimed HUDOC itemid '{itemid}' not found in {len(by_id):,}-record HUDOC catalog.",
                "matchedRecords": [],
            }
    elif appno and appno in by_appno:
        candidates = by_appno[appno]
        match_method = "appno"
    elif case_name:
        nt = normalize_title(case_name)
        if nt and nt in by_norm_title:
            candidates = by_norm_title[nt]
            match_method = "exact_normalized_title"
        elif nt:
            canon = (by_canon_title or {}).get(canonical_title_key(nt))
            if canon:
                candidates = canon
                match_method = "respondent_alias_normalized_title"

    if not candidates:
        return {
            "citationId": cit_id,
            "status": "out_of_coverage",
            "reason": f"No exact match by itemid, appno, or normalized title in {len(by_id):,}-record HUDOC catalog (pending/communicated cases and single-judge decisions are not published in HUDOC).",
            "matchedRecords": [],
        }

    # Evaluate every candidate jointly on ALL supplied fields; pick the record with fewest mismatches
    # (preferring records matching claimedFormation, then judgments over decisions when claimedKind is omitted,
    # then Grand Chamber > Plenary Court > Chamber > Advisory Opinion > Committee > Commission).
    rank = {"GC": 0, "PL_COURT": 1, "CH": 2, "AO": 3, "CM": 4, "COMM": 5, "OT": 6}
    cf_norm = normalize_formation_alias(parse_strict_opt_str(cit, "claimedFormation"))
    ck_norm = parse_strict_opt_str(cit, "claimedKind").upper()
    scored = []
    for rec in candidates:
        mm, nt = evaluate_record_against_citation(rec, cit, candidates, by_appno=by_appno)
        form_tie = 0 if (cf_norm and rec.get("f") == cf_norm) else 1
        kind_tie = 0 if (not ck_norm and rec.get("k") == "J") else 1
        scored.append((len(mm), form_tie, kind_tie, rank.get(rec.get("f", "OT"), 9), rec, mm, nt))
    scored.sort(key=lambda x: (x[0], x[1], x[2], x[3], x[4].get("d", "")))
    _, _, _, _, primary, mismatches, notes = scored[0]

    v_list = primary.get("v") or []
    nv_list = primary.get("nv") or []
    claimed_viol = str(cit.get("claimedViolationArticle") or "").strip()
    claimed_nonviol = str(cit.get("claimedNonViolationArticle") or "").strip()

    if mismatches:
        status = "mismatch"
    elif (claimed_viol or claimed_nonviol) and not v_list and not nv_list:
        status = "out_of_coverage"
    else:
        status = "matched"

    return {
        "citationId": cit_id,
        "status": status,
        "matchMethod": match_method,
        "mismatches": mismatches,
        "notes": notes,
        "primaryRecord": {
            "itemid": primary["id"],
            "title": primary["t"],
            "appno": primary["a"],
            "date": primary["d"],
            "respondent": primary["r"],
            "kind": primary["k"],
            "formation": primary["f"],
            "violation": primary["v"],
            "nonviolation": primary["nv"],
            "disposition": primary.get("disp", ""),
            "hudocUrl": f"https://hudoc.echr.coe.int/eng?i={primary['id']}",
        },
        "totalMatchingRecords": len(candidates),
    }


def main():
    ap = argparse.ArgumentParser(description="lean-echr v0.5.0 Layer 1 + Layer 2 Neuro-Symbolic Verifier")
    ap.add_argument("--input", help="Path to JSON dossier file")
    ap.add_argument("--stdin", action="store_true", help="Read JSON dossier from stdin")
    args = ap.parse_args()

    if args.stdin:
        raw = sys.stdin.read()
    elif args.input:
        with open(args.input, "r", encoding="utf-8") as f:
            raw = f.read()
    else:
        ap.error("Provide --input <file.json> or --stdin")

    try:
        dossier = json.loads(raw)
        if not isinstance(dossier, dict):
            raise SchemaError("Top-level dossier must be a JSON object")
        raw_claims = dossier.get("claims", [])
        raw_citations = dossier.get("citations", [])
        if not isinstance(raw_claims, list):
            raise SchemaError("Field 'claims' must be a JSON array")
        if not isinstance(raw_citations, list):
            raise SchemaError("Field 'citations' must be a JSON array")

        treaty_reg = load_treaty_registry()
        claims, registry_meta_by_idx = enrich_protocol_claims(raw_claims, treaty_reg)
        citations = raw_citations

        needs_hudoc = bool(citations) or any(
            isinstance(c, dict)
            and c.get("kind") == "precedent_authority"
            and ("challengerItemId" in c or "baselineItemId" in c)
            for c in claims
        )
        hudoc_count = None
        by_id = by_appno = by_norm_title = None
        if needs_hudoc:
            recs, by_id, by_appno, by_norm_title, by_canon_title = load_hudoc_index()
            hudoc_count = len(recs)
            claims = enrich_precedent_authority_claims(claims, by_id)
        else:
            manifest_path = os.path.join(ROOT, "results", "hudoc_catalog_manifest.json")
            if os.path.exists(manifest_path):
                hudoc_count = json.load(open(manifest_path, "r", encoding="utf-8")).get("totalRecords", 83089)
            else:
                hudoc_count = 83089

        citation_results = []
        if citations:
            for cit in citations:
                citation_results.append(verify_citation(cit, by_id, by_appno, by_norm_title, by_canon_title))
    except SchemaError as e:
        print(f"Schema error: {e}", file=sys.stderr)
        sys.exit(1)
    except Exception as e:
        print(f"JSON parse error: {e}", file=sys.stderr)
        sys.exit(1)

    lean_payload = json.dumps({"claims": claims}, ensure_ascii=False)
    proc = subprocess.run(
        [LEAN_BIN, "verify", "--stdin"],
        input=lean_payload,
        capture_output=True,
        text=True,
    )
    if proc.returncode == 1:
        print(proc.stderr or proc.stdout, file=sys.stderr)
        sys.exit(1)

    lean_report = json.loads(proc.stdout)
    for idx, res in enumerate(lean_report.get("results", [])):
        if idx in registry_meta_by_idx:
            res["treatyRegistryRecord"] = registry_meta_by_idx[idx]

    cit_mismatches = sum(1 for c in citation_results if c["status"] == "mismatch")
    cit_matched = sum(1 for c in citation_results if c["status"] == "matched")
    cit_ooc = sum(1 for c in citation_results if c["status"] == "out_of_coverage")

    final_exit = 2 if (lean_report["exitCode"] == 2 or cit_mismatches > 0) else 0
    input_sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()

    out = {
        "schemaVersion": "0.5.0",
        "reproducibility": {
            "inputSha256": input_sha,
            "treatyRegistryVersion": treaty_reg["schemaVersion"],
            "treatyRegistryDate": treaty_reg["generatedDate"],
            "hudocCatalog": f"data/hudoc_complete_catalog.json.gz ({hudoc_count:,} records, 1955-2026)",
            "leanBinary": "lean/.lake/build/bin/echr",
        },
        "exitCode": final_exit,
        "summary": {
            "leanClaims": lean_report["summary"],
            "citations": {
                "total": len(citation_results),
                "matched": cit_matched,
                "mismatch": cit_mismatches,
                "outOfCoverage": cit_ooc,
            },
        },
        "claimResults": lean_report["results"],
        "citationResults": citation_results,
    }
    print(json.dumps(out, ensure_ascii=False, indent=2))
    sys.exit(final_exit)


if __name__ == "__main__":
    main()

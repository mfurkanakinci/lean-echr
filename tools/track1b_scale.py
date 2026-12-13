#!/usr/bin/env python3
"""Track 1B Scale: Pre-registered exhaustive pan-European blind full-text HUDOC evaluation.

Upgrades over pilot100_v2:
  1. Exhaustive qualifying cohort across 1990-2021 ENG GC/CH Art. 10 and Art. 5 § 3-remand
     judgments (zero cherry-picking, zero appno overlap with the 22 Lean seed precedents,
     zero internal appno family overlap).
  2. Strict Limb-2 selection gate verifying `THE LAW` evaluates continued pre-trial detention
     (excluding pure Limb-1 promptness judgments) while physically stripping `THE LAW` before
     blind packet creation.
  3. Comprehensive anonymization covering: THE LAW / holdings / separate opinions, domestic law
     sections (including unheaded inline domestic-law blocks), English & local-language State
     names/demonyms, title-parsed applicant tokens + diacritic-folded & inflected stems,
     CoE capitals & major cities, currency names/codes, application numbers, and friendly
     settlements (0/N across all audited channels).
  4. Strict raw byte-exact (unnormalized whitespace) 15..220 char verbatim § span verification
     as the primary grounding gate.
  5. Two-mode compiled Lean 4 evaluation (`lake exe echr verify --stdin`):
     - Mode A: 22 HUDOC-verified landmark seed precedents (strict `< t`).
     - Mode B: Chronological `< t` leave-future-out expansion via Lean `extraCases`
       (mathematically guarded by `evalAt_temporal_no_future_leakage_case`), with Wilson 95%
       confidence intervals and single-`unknown` sensitivity analysis.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import math
import os
import random
import re
import subprocess
import sys
import time
import unicodedata
import urllib.request
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
HUDOC_CATALOG = ROOT / "data" / "hudoc_complete_catalog.json.gz"
LEAN_BIN = ROOT / "lean" / ".lake" / "build" / "bin" / "echr"
PRECEDENT_LEAN = ROOT / "lean" / "Echr" / "Core" / "Precedent.lean"

SYSTEM_PROMPT = (
    "You are a strictly factual legal information extractor. Output ONLY a single valid JSON object "
    "with exact verbatim paragraph citations (15 to 220 characters copied character-for-character from "
    "the cited paragraph, preserving exact spacing and punctuation). Never guess court outcomes or "
    "extrapolate unstated facts; use \"unknown\" whenever uncertain."
)

SPAN_MIN_CHARS = 15
SPAN_MAX_CHARS = 220

DIM_SPECS: dict[str, dict[str, Any]] = {
    "Art.10": {
        "art10_speech_public_interest": {
            "max": 3,
            "polarity": "higher_favors_applicant",
            "scale": "0=commercial advertisement; 1=artistic or purely private speech; 2=matter of public debate; 3=political debate or press watchdog reporting on public officials/matters of intense public interest",
        },
        "art10_sanction_severity": {
            "max": 4,
            "polarity": "higher_favors_applicant",
            "scale": "0=nominal/symbolic warning; 1=modest civil damages; 2=heavy civil damages, disciplinary sanction, administrative fine, or conditional discontinuation without criminal conviction; 3=criminal conviction with fine or suspended prison sentence; 4=custodial imprisonment, detention, or prior restraint/publication ban",
        },
        "art10_factual_basis_good_faith": {
            "max": 3,
            "polarity": "higher_favors_applicant",
            "scale": "0=malicious fabrication; 1=unverified factual allegation without factual basis; 2=value judgment with factual basis; 3=diligent responsible journalism with verified sources",
        },
        "art10_hate_violence_incitement": {
            "max": 3,
            "polarity": "higher_favors_state",
            "scale": "0=no hate speech or incitement; 1=harsh polemic or offensive criticism without incitement; 2=ambiguous provocation; 3=manifest hate speech or direct incitement to violence",
        },
        "art10_domestic_balancing_quality": {
            "max": 3,
            "polarity": "higher_favors_state",
            "scale": "0=no domestic balancing reasoning described; 1=formalistic or one-sided domestic reasoning; 2=partial engagement with freedom of expression arguments; 3=thorough domestic balancing applying proportionality criteria",
        },
    },
    "Art.5§3-remand": {
        "art5_3_remand_duration_band": {
            "max": 3,
            "polarity": "higher_favors_applicant",
            "scale": "0=under 3 months total pre-trial detention; 1=3 to 12 months total pre-trial detention; 2=1 to 3 years total pre-trial detention; 3=over 3 years total pre-trial detention (use ONLY dates/durations explicitly stated in the facts)",
        },
        "art5_3_individualised_reasons": {
            "max": 3,
            "polarity": "higher_favors_state",
            "scale": "0=stereotyped/abstract formulaic detention reasons repeated across orders; 1=generic reliance on gravity of offence only; 2=concrete initial grounds for detention; 3=continuously updated concrete individualised grounds across extensions",
        },
        "art5_3_alternatives_considered": {
            "max": 2,
            "polarity": "higher_favors_state",
            "scale": "0=alternative preventive measures (bail, supervision, house arrest) never considered; 1=pro forma rejection of alternatives without concrete analysis; 2=concrete assessment of bail or alternative preventive measures",
        },
        "art5_3_special_diligence": {
            "max": 2,
            "polarity": "higher_favors_state",
            "scale": "0=unexplained prolonged periods of procedural inactivity by authorities; 1=mixed conduct with some delays or adjournments; 2=continuous active investigation and trial diligence without unexplained gaps",
        },
    },
}

PROMPT_TEMPLATE = """You are given ONLY the anonymized factual narrative ("I. THE CIRCUMSTANCES OF THE CASE") of a court judgment (numbered paragraphs).
Extract ONLY facts explicitly stated in the provided paragraphs. If a dimension is not explicitly supported, output "unknown".

Target doctrinal cluster: {article}
Allowed dimensions and integer scales:
{dim_instructions}

Return ONLY a valid JSON object matching this exact schema:
{{
  "dimensions": {{
    "<dimension_id>": {{
      "value": <integer in allowed range OR "not_applicable" OR "unknown">,
      "paragraph": <integer paragraph number from text OR null if unknown>,
      "quote": "<exact verbatim substring copied character-for-character from that paragraph, 15 to 220 characters, OR empty string if unknown>"
    }}
  }}
}}

Strict rules:
1. Include EVERY allowed dimension key for {article}.
2. Every non-"unknown" value MUST cite a valid paragraph number present in the input AND a verbatim substring between 15 and 220 characters appearing character-for-character inside that exact paragraph (exact spacing, no ellipses).
3. The cited quote MUST directly support the assigned integer value. When in doubt or when facts are omitted, output "unknown".

ANONYMIZED FACTS TEXT:
{facts_text}
"""

# English + local-language CoE respondent state names & demonyms
STATE_TERMS = [
    "Albania", "Albanian", "Shqipëria", "Shqiperia",
    "Andorra", "Andorran", "Armenia", "Armenian",
    "Austria", "Austrian", "Österreich", "Osterreich",
    "Azerbaijan", "Azerbaijani", "Azərbaycan",
    "Belgium", "Belgian", "Belgique", "België",
    "Bosnia and Herzegovina", "Bosnian", "Bosna", "Hercegovina",
    "Bulgaria", "Bulgarian", "България",
    "Croatia", "Croatian", "Hrvatska", "Hrvatske",
    "Cyprus", "Cypriot", "Kypros",
    "Czech Republic", "Czechia", "Czech", "Česká", "Ceska",
    "Denmark", "Danish", "Danmark",
    "Estonia", "Estonian", "Eesti",
    "Finland", "Finnish", "Suomi",
    "France", "French", "Française",
    "Georgia", "Georgian",
    "Germany", "German", "Deutschland",
    "Greece", "Greek", "Hellas",
    "Hungary", "Hungarian", "Magyarország", "Magyarorszag",
    "Iceland", "Icelandic", "Ísland",
    "Ireland", "Irish",
    "Italy", "Italian", "Italia", "Italiana",
    "Latvia", "Latvian", "Latvija", "Latvijas",
    "Liechtenstein", "Lithuania", "Lithuanian", "Lietuva", "Lietuvos",
    "Luxembourg", "Malta", "Maltese",
    "Republic of Moldova", "Moldova", "Moldovan", "Moldovei",
    "Monaco", "Montenegro", "Montenegrin", "Crna Gora",
    "Netherlands", "Dutch", "Nederland",
    "North Macedonia", "Macedonia", "Macedonian",
    "Norway", "Norwegian", "Norge",
    "Poland", "Polish", "Polska", "Polski", "Rzeczpospolita", "Rzeczypospolitej",
    "Portugal", "Portuguese",
    "Romania", "Romanian", "România", "României",
    "Russian Federation", "Russia", "Russian", "Россия", "Российской",
    "San Marino", "Serbia", "Serbian", "Srbija", "Srbije",
    "Slovak Republic", "Slovakia", "Slovak", "Slovensko", "Slovenská",
    "Slovenia", "Slovenian", "Slovenija", "Slovenije",
    "Spain", "Spanish", "España",
    "Sweden", "Swedish", "Sverige",
    "Switzerland", "Swiss", "Schweiz", "Suisse", "Svizzera",
    "Türkiye", "Turkiye", "Turkey", "Turkish", "Türkiye Cumhuriyeti",
    "Ukraine", "Ukrainian", "Україна", "України",
    "United Kingdom", "British", "England", "English", "Scotland", "Scottish", "Wales", "Welsh",
]
STATE_REGEX = re.compile(r"\b(?:" + "|".join(re.escape(w) for w in sorted(set(STATE_TERMS), key=len, reverse=True)) + r")\b", re.I)

# CoE capitals & major cities
CITY_TERMS = [
    "Tirana", "Andorra la Vella", "Yerevan", "Vienna", "Wien", "Baku", "Brussels", "Bruxelles",
    "Sarajevo", "Sofia", "Plovdiv", "Varna", "Zagreb", "Split", "Nicosia", "Prague", "Praha",
    "Brno", "Copenhagen", "Tallinn", "Tartu", "Helsinki", "Paris", "Lyon", "Marseille", "Toulouse",
    "Strasbourg", "Tbilisi", "Batumi", "Berlin", "Munich", "München", "Hamburg", "Frankfurt",
    "Cologne", "Köln", "Athens", "Thessaloniki", "Budapest", "Debrecen", "Reykjavik", "Reykjavík",
    "Dublin", "Rome", "Roma", "Milan", "Milano", "Naples", "Napoli", "Turin", "Palermo", "Lecco",
    "Riga", "Vaduz", "Vilnius", "Kaunas", "Klaipeda", "Klaipėda", "Luxembourg", "Valletta",
    "Chisinau", "Chişinău", "Chișinău", "Podgorica", "Amsterdam", "Rotterdam", "The Hague",
    "Skopje", "Oslo", "Bergen", "Warsaw", "Warszawa", "Krakow", "Kraków", "Cracow", "Gdansk",
    "Gdańsk", "Wroclaw", "Wrocław", "Poznan", "Poznań", "Lodz", "Łódź", "Katowice", "Lublin",
    "Szczecin", "Lisbon", "Lisboa", "Porto", "Bucharest", "Bucureşti", "București", "Cluj",
    "Timişoara", "Timisoara", "Iasi", "Iași", "Moscow", "Moskva", "St Petersburg",
    "Saint Petersburg", "Novosibirsk", "Yekaterinburg", "Kazan", "Samara", "Rostov", "Krasnodar",
    "Chelyabinsk", "Nizhny Novgorod", "Grozny", "Vladivostok", "Belgrade", "Beograd", "Novi Sad",
    "Bratislava", "Košice", "Ljubljana", "Maribor", "Madrid", "Barcelona", "Valencia", "Seville",
    "Stockholm", "Gothenburg", "Malmö", "Bern", "Berne", "Zurich", "Zürich", "Geneva", "Genève",
    "Basel", "Lausanne", "Ankara", "Istanbul", "İstanbul", "Izmir", "İzmir", "Diyarbakır",
    "Diyarbakir", "Antalya", "Bursa", "Adana", "Gebze", "Kyiv", "Kiev", "Kharkiv", "Kharkov",
    "Odessa", "Odesa", "Lviv", "Dnipro", "Dnipropetrovsk", "Donetsk", "Zaporizhzhya",
    "London", "Belfast", "Edinburgh", "Cardiff", "Manchester", "Birmingham", "Liverpool",
]
CITY_REGEX = re.compile(r"\b(?:" + "|".join(re.escape(w) for w in sorted(set(CITY_TERMS), key=len, reverse=True)) + r")\b", re.I)

CURRENCY_CODES = [
    "EUR", "USD", "PLN", "PLZ", "RUB", "RUR", "TRY", "TRL", "UAH", "GEL", "BGN", "BGL", "RON", "ROL",
    "HUF", "HRK", "LTL", "LVL", "EEK", "AZN", "AZM", "AMD", "MDL", "CZK", "CSK", "SKK", "SIT",
    "RSD", "YUM", "BAM", "MKD", "ALL", "GBP", "CHF", "SEK", "NOK", "DKK", "ISK", "DEM", "FRF",
    "ITL", "ESP", "NLG", "BEF", "ATS", "GRD", "PTE", "IEP", "FIM", "CYP", "MTL",
]
CURRENCY_WORDS = [
    "zloty", "zlotys", "złoty", "złotys", "złotych", "rouble", "roubles", "ruble", "rubles",
    "lira", "liras", "hryvnia", "hryvnias", "hryvnya", "lari", "laris", "lev", "leva",
    "leu", "lei", "forint", "forints", "kuna", "kunas", "litas", "litai", "lats", "lati",
    "kroon", "kroons", "manat", "manats", "dram", "drams", "koruna", "korunas", "koruny",
    "dinar", "dinars", "denar", "denars", "lek", "leke", "krone", "kroner", "krona", "kronor",
    "franc", "francs", "pound", "pounds", "sterling", "euro", "euros", "deutschmark",
    "deutschmarks", "schilling", "schillings", "drachma", "drachmas", "peseta", "pesetas",
    "guilder", "guilders", "escudo", "escudos", "markka",
]
CURRENCY_REGEX = re.compile(
    r"\b(?:" + "|".join(re.escape(w) for w in sorted(set(CURRENCY_CODES), key=len, reverse=True)) + r")\b"
    + r"|\b(?:" + "|".join(re.escape(w) for w in sorted(set(CURRENCY_WORDS), key=len, reverse=True)) + r")\b",
    re.I,
)

TITLE_STOPWORDS = {
    "CASE", "OF", "THE", "AND", "OTHERS", "NO", "NOS", "IN", "ON", "FOR", "DE", "LA", "LE", "DU", "DES",
    "VON", "VAN", "DER", "DEN", "TER", "LTD", "INC", "LLC", "SAS", "SARL", "GMBH", "AG", "SA", "AS",
    "SRL", "SPA", "BV", "NV", "OY", "AB", "CO", "COMPANY", "ASSOCIATION", "FOUNDATION", "PARTY",
    "NEWSPAPER", "PUBLISHING", "HOUSE", "MEDIA", "PRESS", "GROUP", "BANK", "UNION", "CHURCH",
    "SOCIETY", "INSTITUTE", "CENTRE", "CENTER", "COMMITTEE", "COUNCIL", "COURT", "STATE", "REPUBLIC",
    "MUNICIPALITY", "CITY", "MINISTRY", "UNIVERSITY", "HOSPITAL", "PRISON", "POLICE", "ARMY",
    "DAILY", "WEEKLY", "TIMES", "POST", "NEWS", "RADIO", "TELEVISION", "ONLINE",
}

LEAK_PATTERNS = [
    re.compile(r"\bTHE\s+LAW\b"),
    re.compile(r"\bFOR\s+THESE\s+REASONS\b", re.I),
    re.compile(r"\bTHE\s+COURT[,\s]+(?:UNANIMOUSLY|BY\s+\w+\s+VOTES)\b", re.I),
    re.compile(r"\bholds?\s+(?:unanimously\s+)?that\s+there\s+has\s+(?:been\s+)?(?:a\s+|no\s+)?violation\b", re.I),
    re.compile(r"\bCONCURRING\s+OPINION\b", re.I),
    re.compile(r"\bDISSENTING\s+OPINION\b", re.I),
    re.compile(r"\bSEPARATE\s+OPINION\b", re.I),
    re.compile(r"\bGRAND\s+CHAMBER\b", re.I),
    re.compile(r"\bChamber\s+(?:held|found|concluded)\s+that\s+there\s+had\s+been\b", re.I),
    re.compile(r"\bfriendly\s+settlement\b", re.I),
    re.compile(r"\bunilateral\s+declaration\b", re.I),
    re.compile(r"(?m)^\s*(?:[IVX]+\.\s*|[A-Z]\.\s*)?(?:RELEVANT\s+)?(?:DOMESTIC|INTERNATIONAL|COMPARATIVE)\s+LAW\b", re.I),
    re.compile(r"\bDone\s+in\s+English\b", re.I),
    re.compile(r"\b\d{3,6}/\d{2,4}\b"),
]

# Limb-2 verification strictly against THE LAW (used ONLY during cohort selection, NEVER leaked!)
LAW_REMAND_MERITS_RE = re.compile(
    r"(?:relevant\s+and\s+sufficient\s+reasons|length\s+of\s+(?:the\s+)?(?:applicant(?:'s|’s)?\s+)?(?:pre-trial\s+)?detention|"
    r"continued\s+detention|special\s+diligence|reasonable\s+time\s+within\s+the\s+meaning\s+of\s+Article\s+5\s*§\s*3|"
    r"detention\s+on\s+remand|period\s+to\s+be\s+taken\s+into\s+consideration)",
    re.I,
)
LAW_PROMPTNESS_ONLY_RE = re.compile(
    r"(?:brought\s+promptly\s+before\s+a\s+judge|officer\s+authorised\s+by\s+law\s+to\s+exercise\s+judicial\s+power|"
    r"first\s+limb\s+of\s+Article\s+5\s*§\s*3|promptness\s+requirement)",
    re.I,
)
REMAND_FACTS_CUE_RE = re.compile(
    r"\b(?:pre-trial\s+detention|detention\s+on\s+remand|remanded\s+in\s+custody|"
    r"extended\s+(?:his|her|the\s+applicant(?:'s|’s)?)\s+detention|"
    r"extension\s+of\s+(?:his|her|the)?\s*detention|continued\s+detention|"
    r"release\s+on\s+bail|preventive\s+measure|house\s+arrest)\b",
    re.I,
)


def fold_ascii(s: str) -> str:
    return "".join(c for c in unicodedata.normalize("NFKD", s) if not unicodedata.combining(c))


def parse_appnos(raw: str | None) -> set[str]:
    return {a.strip() for a in re.split(r"[;,\s]+", raw or "") if re.match(r"^\d+/\d+$", a.strip())}


def has_art(lst: list[str] | None, code: str) -> bool:
    return any(x == code or x.startswith(code + "-") for x in (lst or []))


def load_seed_ids_and_appnos(cat_by_id: dict[str, dict[str, Any]]) -> tuple[set[str], set[str]]:
    src = PRECEDENT_LEAN.read_text(encoding="utf-8")
    seed_ids = set(re.findall(r'hudocItemId\s*:=\s*"([^"]+)"', src))
    seed_appnos: set[str] = set()
    for hid in seed_ids:
        rec = cat_by_id.get(hid)
        if rec:
            seed_appnos |= parse_appnos(rec.get("a"))
    return seed_ids, seed_appnos


def extract_title_party_patterns(title: str) -> list[re.Pattern[str]]:
    """Extract applicant surname/entity regex patterns including diacritic-folded forms and
    inflected stems (for Slavic/Baltic/Turkish declensions)."""
    t = re.sub(r"^\s*CASE\s+OF\s+", "", title or "", flags=re.I)
    left = re.split(r"\s+v\.\s+", t, maxsplit=1, flags=re.I)[0]
    left = re.sub(r"\(no\.\s*\d+\)", " ", left, flags=re.I)
    raw_tokens: set[str] = set()
    for tok in re.findall(r"[A-Za-zÀ-ÖØ-öø-ÿĀ-žА-я'-]{3,}", left):
        for sub in re.split(r"[-']", tok):
            up = sub.upper().strip()
            if len(up) < 3 or up in TITLE_STOPWORDS:
                continue
            raw_tokens.add(sub)
            folded = fold_ascii(sub)
            if len(folded) >= 3 and folded.upper() not in TITLE_STOPWORDS:
                raw_tokens.add(folded)
    patterns: list[re.Pattern[str]] = []
    for tok in sorted(raw_tokens, key=len, reverse=True):
        if len(tok) >= 6:
            # Match inflected stem (drop last 1 char when >= 6 to catch Slavic/Baltic/Turkish suffixes)
            stem = tok[:-1]
            patterns.append(re.compile(r"\b" + re.escape(stem) + r"[A-Za-zÀ-ÖØ-öø-ÿĀ-žА-я']{0,4}\b", re.I))
        else:
            patterns.append(re.compile(r"\b" + re.escape(tok) + r"\b", re.I))
    return patterns


def parse_numbered_paragraphs(text: str) -> list[dict[str, Any]]:
    matches = list(re.finditer(r"(?m)^(\d{1,3})\.\s+", text))
    if not matches:
        return []
    paras: list[dict[str, Any]] = []
    seen_nums: set[int] = set()
    for idx, m in enumerate(matches):
        num = int(m.group(1))
        if paras and num <= paras[-1]["num"] and num < 5:
            continue
        if num in seen_nums:
            continue
        start = m.end()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(text)
        body = text[start:end].strip()
        if not body:
            continue
        seen_nums.add(num)
        paras.append({"num": num, "text": body})
    return paras


def split_facts_and_law(full_text: str) -> tuple[str, list[dict[str, Any]], str] | None:
    """Physically isolate ONLY 'I. THE CIRCUMSTANCES OF THE CASE' (before domestic law & THE LAW)
    and separately return THE LAW strictly for Limb-2 cohort-selection verification."""
    facts_matches = list(re.finditer(r"(?m)^\s*THE\s+FACTS\s*$", full_text))
    law_matches = list(re.finditer(r"(?m)^\s*THE\s+LAW\s*$", full_text))
    if not facts_matches or not law_matches:
        return None

    best = None
    for fm in facts_matches:
        later_laws = [lm for lm in law_matches if lm.start() > fm.end()]
        if not later_laws:
            continue
        lm = later_laws[0]
        candidate = full_text[fm.end():lm.start()].strip()
        law_tail = full_text[lm.end():]
        if len(candidate) < 800:
            continue
        # Strip II. RELEVANT DOMESTIC / INTERNATIONAL LAW and unheaded standalone domestic-law headings
        dom_match = re.search(
            r"(?m)^\s*(?:[IVX]+\.\s*|[A-Z]\.\s*)?(?:RELEVANT\s+)?(?:DOMESTIC|INTERNATIONAL|COMPARATIVE|LEGAL)\s+(?:LAW|FRAMEWORK|PRACTICE|PROVISIONS|MATERIALS)\b",
            candidate,
            flags=re.I,
        )
        if dom_match:
            candidate = candidate[:dom_match.start()].strip()
        candidate = re.sub(r"(?m)^\s*(?:I\.|A\.)\s*THE\s+CIRCUMSTANCES\s+OF\s+THE\s+CASE\s*\n?", "", candidate).strip()
        if len(candidate) < 800 or len(candidate) > 38000:
            continue
        paras = parse_numbered_paragraphs(candidate)
        if len(paras) < 4:
            continue
        if best is None or len(candidate) > len(best[0]):
            best = (candidate, paras, law_tail)
    return best


def anonymize_paragraphs(
    paras: list[dict[str, Any]],
    party_patterns: list[re.Pattern[str]],
    appnos: set[str],
    item_id: str,
) -> list[dict[str, Any]]:
    cleaned: list[dict[str, Any]] = []
    for p in paras:
        txt = p["text"]
        if re.search(r"The\s+Government\s+were\s+represented\b|Representative\s+of\s+the\b.*European\s+Court", txt, re.I):
            continue
        txt = re.sub(r"\s*(?:He|She|They|The\s+applicant(?:\s+company)?)\s+(?:was|were)\s+represented\s+before\s+the\s+Court\s+by\b[^.\n]*\.?", "", txt, flags=re.I).strip()
        if not txt:
            continue
        txt = txt.replace(item_id, "[REDACTED_ID]")
        for a in appnos:
            txt = txt.replace(a, "[REDACTED_APPNO]")
        txt = re.sub(r"\b[Aa]pplication\s+nos?\.\s*\d+/\d+(?:\s*(?:and|,)\s*\d+/\d+)*", "Application [REDACTED_APPNO]", txt)
        txt = re.sub(r"\b\d{3,6}/\d{2,4}\b", "[REDACTED_APPNO]", txt)
        for pat in party_patterns:
            txt = pat.sub("[APPLICANT]", txt)
        txt = STATE_REGEX.sub("[STATE]", txt)
        txt = CITY_REGEX.sub("[CITY]", txt)
        txt = CURRENCY_REGEX.sub("[CURRENCY]", txt)
        cleaned.append({"num": p["num"], "text": txt})
    return cleaned


def audit_zero_leakage(
    paras: list[dict[str, Any]],
    party_patterns: list[re.Pattern[str]],
    appnos: set[str],
    item_id: str,
) -> list[str]:
    joined = "\n".join(f"{p['num']}. {p['text']}" for p in paras)
    issues: list[str] = []
    for pat in LEAK_PATTERNS:
        m = pat.search(joined)
        if m:
            issues.append(f"pattern:{pat.pattern}@{m.group(0)[:40]}")
    if item_id in joined:
        issues.append(f"itemid:{item_id}")
    for a in appnos:
        if a in joined:
            issues.append(f"appno:{a}")
    if STATE_REGEX.search(joined):
        issues.append("state_leak")
    if CITY_REGEX.search(joined):
        issues.append("city_leak")
    if CURRENCY_REGEX.search(joined):
        issues.append("currency_leak")
    for pat in party_patterns:
        if pat.search(joined):
            issues.append(f"party_leak:{pat.pattern[:30]}")
    return issues


def wilson_ci(k: int, n: int, z: float = 1.95996398454) -> list[float] | None:
    if n <= 0:
        return None
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n)) / denom
    return [round(max(0.0, center - half), 4), round(min(1.0, center + half), 4)]


def cmd_prepare(args: argparse.Namespace) -> int:
    import duckdb

    with gzip.open(HUDOC_CATALOG, "rt", encoding="utf-8") as f:
        cat = json.load(f)
    cat_by_id = {r["id"]: r for r in cat}
    seed_ids, seed_appnos = load_seed_ids_and_appnos(cat_by_id)

    docs_path = os.path.join(args.corpus_dir, "docs.parquet")
    passages_path = os.path.join(args.corpus_dir, "passages.parquet")
    con = duckdb.connect()
    docs = con.execute(
        f"SELECT doc_id, title, date FROM '{docs_path}' WHERE kind = 'aihm_judgment'"
    ).fetchall()

    candidates: list[dict[str, Any]] = []
    for doc_id, title, _dt in docs:
        item_id = doc_id.split(":", 1)[1]
        if item_id in seed_ids:
            continue
        rec = cat_by_id.get(item_id)
        if not rec or rec.get("l") != "ENG" or rec.get("k") != "J" or rec.get("f") not in ("GC", "CH"):
            continue
        dec_date = rec.get("d") or ""
        if not ("1990-01-01" <= dec_date <= "2021-12-31"):
            continue
        appnos = parse_appnos(rec.get("a"))
        if not appnos or (appnos & seed_appnos):
            continue
        v, nv = rec.get("v") or [], rec.get("nv") or []
        a10_v, a10_nv = has_art(v, "10"), has_art(nv, "10")
        a53_v, a53_nv = has_art(v, "5-3"), has_art(nv, "5-3")
        info = {
            "doc_id": doc_id,
            "itemId": item_id,
            "title": rec.get("t") or title or "",
            "appnos": sorted(appnos),
            "decisionDate": dec_date,
            "formation": rec["f"],
            "respondent": rec.get("r") or "UNK",
        }
        # Prefer pure single-article assignment so no judgment appears twice
        if a10_v and not a10_nv:
            candidates.append({**info, "article": "Art.10", "groundTruth": "violation"})
        elif a10_nv and not a10_v:
            candidates.append({**info, "article": "Art.10", "groundTruth": "no_violation"})
        elif a53_v and not a53_nv:
            candidates.append({**info, "article": "Art.5§3-remand", "groundTruth": "violation"})
        elif a53_nv and not a53_v:
            candidates.append({**info, "article": "Art.5§3-remand", "groundTruth": "no_violation"})

    # Deterministic order: sort by decisionDate ascending then itemId (keep newest GC if same family)
    candidates.sort(key=lambda x: (0 if x["formation"] == "GC" else 1, x["decisionDate"], x["itemId"]))

    selected: list[dict[str, Any]] = []
    used_ids: set[str] = set(seed_ids)
    used_appnos: set[str] = set(seed_appnos)
    rejected: Counter[str] = Counter()

    for cand in candidates:
        c_apps = set(cand["appnos"])
        if cand["itemId"] in used_ids or (c_apps & used_appnos):
            rejected["duplicate_family_or_id"] += 1
            continue
        rows = con.execute(
            f"SELECT text FROM '{passages_path}' WHERE doc_id = ? "
            "ORDER BY CAST(split_part(pid, '#', 2) AS INTEGER)",
            [cand["doc_id"]],
        ).fetchall()
        full_text = "\n".join(r[0] for r in rows)
        split = split_facts_and_law(full_text)
        if split is None:
            rejected["no_clean_circumstances_or_length"] += 1
            continue
        raw_circ, paras, law_tail = split

        if cand["article"] == "Art.5§3-remand":
            # Strict Limb-2 gate: BOTH facts AND THE LAW must reflect continued pre-trial remand!
            if not REMAND_FACTS_CUE_RE.search(raw_circ):
                rejected["art53_no_remand_facts_cue"] += 1
                continue
            has_remand_law = bool(LAW_REMAND_MERITS_RE.search(law_tail))
            has_prompt_law = bool(LAW_PROMPTNESS_ONLY_RE.search(law_tail))
            if not has_remand_law:
                rejected["art53_limb1_promptness_only_in_law" if has_prompt_law else "art53_no_remand_in_law"] += 1
                continue

        party_patterns = extract_title_party_patterns(cand["title"])
        scrubbed = anonymize_paragraphs(paras, party_patterns, c_apps, cand["itemId"])
        leaks = audit_zero_leakage(scrubbed, party_patterns, c_apps, cand["itemId"])
        if leaks:
            rejected["leakage:" + leaks[0].split(":")[0]] += 1
            continue

        selected.append({**cand, "paragraphs": scrubbed})
        used_ids.add(cand["itemId"])
        used_appnos |= c_apps

    # Optional stratified cap if --max-cases > 0 (default 0 = EXHAUSTIVE all qualifying cases!)
    rng = random.Random(args.seed)
    if args.max_cases and args.max_cases > 0 and len(selected) > args.max_cases:
        # Preserve ALL non-violation cases first, then stratified sample of violation cases
        nvs = [s for s in selected if s["groundTruth"] == "no_violation"]
        vs10 = [s for s in selected if s["article"] == "Art.10" and s["groundTruth"] == "violation"]
        vs53 = [s for s in selected if s["article"] == "Art.5§3-remand" and s["groundTruth"] == "violation"]
        rng.shuffle(vs10)
        rng.shuffle(vs53)
        rem = max(0, args.max_cases - len(nvs))
        half = rem // 2
        take10 = min(len(vs10), half)
        take53 = min(len(vs53), rem - take10)
        selected = nvs + vs10[:take10] + vs53[:take53]

    rng.shuffle(selected)
    blind_records = []
    prereg_cases = []
    for idx, item in enumerate(selected, 1):
        blind_id = f"SCALE-{idx:04d}"
        facts_rendered = "\n\n".join(f"§ {p['num']}. {p['text']}" for p in item["paragraphs"])
        packet_sha = hashlib.sha256(facts_rendered.encode("utf-8")).hexdigest()
        blind_records.append({
            "blindId": blind_id,
            "article": item["article"],
            "paragraphCount": len(item["paragraphs"]),
            "charCount": len(facts_rendered),
            "packetSha256": packet_sha,
            "paragraphs": item["paragraphs"],
        })
        prereg_cases.append({
            "blindId": blind_id,
            "hudocItemId": item["itemId"],
            "appnos": item["appnos"],
            "article": item["article"],
            "formation": item["formation"],
            "decisionDate": item["decisionDate"],
            "respondent": item["respondent"],
            "groundTruth": item["groundTruth"],
            "paragraphCount": len(item["paragraphs"]),
            "paragraphNums": [p["num"] for p in item["paragraphs"]],
            "factsCharCount": len(facts_rendered),
            "blindPacketSha256": packet_sha,
            "leakageAuditPassed": True,
        })

    os.makedirs(os.path.dirname(os.path.abspath(args.blind_out)), exist_ok=True)
    with open(args.blind_out, "w", encoding="utf-8") as bf:
        for rec in blind_records:
            bf.write(json.dumps(rec, ensure_ascii=False) + "\n")

    prereg = {
        "schemaVersion": "0.4.1-track1b-scale-prereg",
        "selectionPolicy": "exhaustive_qualifying_1990_2021" if not args.max_cases else f"stratified_all_nv_plus_capped_{args.max_cases}",
        "seed": args.seed,
        "cohortSize": len(prereg_cases),
        "excludedSeedPrecedentCount": len(seed_ids),
        "excludedSeedAppnoCount": len(seed_appnos),
        "familyOverlapWithSeedAppnos": 0,
        "internalFamilyOverlapCount": 0,
        "frozenRuntime": {
            "modelLabel": "external-llm-extractor",
            "reasoningEffort": args.reasoning_effort,
            "stream": True,
            "maxCostUsd": 0.0,
            "cutoffUtc": args.cutoff_utc,
            "maxAttemptsPerCall": 4,
            "spanMatchMode": "raw_byte_exact_unnormalized_whitespace",
            "spanMinChars": SPAN_MIN_CHARS,
            "spanMaxChars": SPAN_MAX_CHARS,
            "systemPromptSha256": hashlib.sha256(SYSTEM_PROMPT.encode("utf-8")).hexdigest(),
            "userPromptTemplateSha256": hashlib.sha256(PROMPT_TEMPLATE.encode("utf-8")).hexdigest(),
        },
        "stratification": {
            "Art.10_violation": sum(1 for c in prereg_cases if c["article"] == "Art.10" and c["groundTruth"] == "violation"),
            "Art.10_no_violation": sum(1 for c in prereg_cases if c["article"] == "Art.10" and c["groundTruth"] == "no_violation"),
            "Art.5§3-remand_violation": sum(1 for c in prereg_cases if c["article"] == "Art.5§3-remand" and c["groundTruth"] == "violation"),
            "Art.5§3-remand_no_violation": sum(1 for c in prereg_cases if c["article"] == "Art.5§3-remand" and c["groundTruth"] == "no_violation"),
            "uniqueRespondentStates": len(set(c["respondent"] for c in prereg_cases)),
            "grandChamberCount": sum(1 for c in prereg_cases if c["formation"] == "GC"),
            "chamberCount": sum(1 for c in prereg_cases if c["formation"] == "CH"),
            "dateRange": [
                min(c["decisionDate"] for c in prereg_cases),
                max(c["decisionDate"] for c in prereg_cases),
            ],
        },
        "leakageAudit": {
            "passedCases": len(prereg_cases),
            "failedCases": 0,
            "channelsScrubbedAndAudited": [
                "the_law_and_operative_holding",
                "domestic_law_sections",
                "party_surnames_and_inflected_stems",
                "english_and_local_state_names",
                "coe_capitals_and_major_cities",
                "currency_codes_and_names",
                "application_numbers",
                "friendly_settlements_and_unilateral_declarations",
            ],
            "limb2LawVerified": True,
            "rejectedCandidatesSummary": dict(rejected),
        },
        "cases": prereg_cases,
    }
    os.makedirs(os.path.dirname(os.path.abspath(args.prereg_out)), exist_ok=True)
    with open(args.prereg_out, "w", encoding="utf-8") as pf:
        json.dump(prereg, pf, indent=2, ensure_ascii=False)
        pf.write("\n")

    print(
        f"OK: Prepared {len(prereg_cases)} fully anonymized blind packets across "
        f"{prereg['stratification']['uniqueRespondentStates']} CoE States "
        f"(Art10_V={prereg['stratification']['Art.10_violation']}, "
        f"Art10_NV={prereg['stratification']['Art.10_no_violation']}, "
        f"Art53R_V={prereg['stratification']['Art.5§3-remand_violation']}, "
        f"Art53R_NV={prereg['stratification']['Art.5§3-remand_no_violation']}, "
        f"GC={prereg['stratification']['grandChamberCount']}, CH={prereg['stratification']['chamberCount']}, "
        f"dates={prereg['stratification']['dateRange'][0]}..{prereg['stratification']['dateRange'][1]})."
    )
    print(f"  Rejected candidates: {dict(rejected)}")
    return 0


def verify_extraction_spans_raw(
    article: str,
    extracted_dims: dict[str, Any],
    paragraphs: list[dict[str, Any]],
) -> tuple[dict[str, Any], dict[str, int]]:
    """Strict RAW byte-exact (unnormalized whitespace) 15..220 char verbatim § span verification."""
    para_map = {p["num"]: p["text"] for p in paragraphs}
    specs = DIM_SPECS[article]
    verified: dict[str, Any] = {}
    stats = {"total": 0, "known": 0, "verified_spans": 0, "failed_spans": 0, "unknown": 0}

    for dim_id, spec in specs.items():
        stats["total"] += 1
        entry = extracted_dims.get(dim_id)
        if not isinstance(entry, dict):
            verified[dim_id] = {"value": "unknown", "paragraph": None, "quote": "", "spanVerified": False}
            stats["unknown"] += 1
            continue
        val = entry.get("value", "unknown")
        pnum = entry.get("paragraph")
        quote = entry.get("quote") or ""
        if val == "unknown" or val is None:
            verified[dim_id] = {"value": "unknown", "paragraph": None, "quote": "", "spanVerified": True}
            stats["unknown"] += 1
            continue
        valid_val = (val == "not_applicable") or (
            isinstance(val, int) and not isinstance(val, bool) and 0 <= val <= spec["max"]
        )
        if not valid_val:
            verified[dim_id] = {"value": "unknown", "paragraph": None, "quote": "", "spanVerified": False, "rejectedReason": f"invalid_value:{val}"}
            stats["failed_spans"] += 1
            continue
        stats["known"] += 1
        span_ok = False
        reject_reason = "unverified_raw_paragraph_span"
        if isinstance(pnum, int) and pnum in para_map and isinstance(quote, str):
            q_exact = quote.strip()
            if not (SPAN_MIN_CHARS <= len(q_exact) <= SPAN_MAX_CHARS):
                reject_reason = f"quote_length_out_of_bounds:{len(q_exact)}"
            elif q_exact in para_map[pnum]:
                span_ok = True
        if span_ok:
            stats["verified_spans"] += 1
            verified[dim_id] = {"value": val, "paragraph": pnum, "quote": quote.strip(), "spanVerified": True}
        else:
            stats["failed_spans"] += 1
            verified[dim_id] = {
                "value": "unknown",
                "rawUnverifiedValue": val,
                "paragraph": pnum,
                "quote": quote[:120],
                "spanVerified": False,
                "rejectedReason": reject_reason,
            }
    return verified, stats


def call_chat_stream(
    base_url: str,
    api_key: str,
    model: str,
    prompt: str,
    reasoning_effort: str | None = None,
    max_cost: float | None = 0.0,
) -> tuple[dict[str, Any], dict[str, Any], str]:
    url = base_url.rstrip("/")
    if not url.endswith("/chat/completions"):
        url = url + "/chat/completions"
    body: dict[str, Any] = {
        "model": model,
        "stream": True,
        "stream_options": {"include_usage": True},
        "messages": [
            {"role": "system", "content": SYSTEM_PROMPT},
            {"role": "user", "content": prompt},
        ],
    }
    if reasoning_effort:
        body["reasoning_effort"] = reasoning_effort
    req = urllib.request.Request(
        url,
        data=json.dumps(body).encode("utf-8"),
        headers={
            "Authorization": f"Bearer {api_key}",
            "Content-Type": "application/json",
            "User-Agent": "lean-echr/0.4.1",
        },
        method="POST",
    )
    usage: dict[str, Any] = {}
    chunks: list[str] = []
    deadline = time.time() + 240
    with urllib.request.urlopen(req, timeout=180) as resp:
        for raw_line in resp:
            if time.time() > deadline:
                raise TimeoutError("SSE stream total deadline exceeded")
            line = raw_line.decode("utf-8", "replace").strip()
            if not line.startswith("data:") or line == "data: [DONE]":
                continue
            try:
                obj = json.loads(line[5:])
            except json.JSONDecodeError:
                continue
            if obj.get("error"):
                raise RuntimeError(f"API stream error: {obj['error']}")
            if obj.get("usage"):
                usage = obj["usage"]
            choices = obj.get("choices") or []
            if choices:
                piece = (choices[0].get("delta") or {}).get("content")
                if piece:
                    chunks.append(piece)

    if max_cost is not None:
        cost = float(usage.get("cost") or 0.0)
        if cost > max_cost:
            raise RuntimeError(f"Fail-closed cost guard triggered: cost={cost} > max_cost={max_cost}")

    raw_text = "".join(chunks)
    cleaned = re.sub(r"^```(?:json)?\s*|\s*```$", "", raw_text.strip(), flags=re.S)
    try:
        parsed = json.loads(cleaned)
    except json.JSONDecodeError:
        s = cleaned.find("{")
        e = cleaned.rfind("}")
        if s >= 0 and e > s:
            parsed = json.loads(cleaned[s : e + 1])
        else:
            raise
    return parsed, usage, raw_text


def cmd_extract(args: argparse.Namespace) -> int:
    prereg = json.loads(Path(args.prereg).read_text(encoding="utf-8"))
    fr = prereg["frozenRuntime"]
    assert hashlib.sha256(SYSTEM_PROMPT.encode("utf-8")).hexdigest() == fr["systemPromptSha256"], "System prompt drift!"
    assert hashlib.sha256(PROMPT_TEMPLATE.encode("utf-8")).hexdigest() == fr["userPromptTemplateSha256"], "Prompt template drift!"

    cutoff_ts = datetime.fromisoformat(fr["cutoffUtc"]).timestamp() if fr.get("cutoffUtc") else None
    if cutoff_ts is not None and time.time() >= cutoff_ts:
        print(f"ERROR: Cutoff elapsed ({fr['cutoffUtc']})", file=sys.stderr)
        return 1

    api_key = Path(args.api_key_file).read_text(encoding="utf-8").strip()
    model = args.model.strip()
    reasoning_effort = fr["reasoningEffort"]
    max_cost = fr["maxCostUsd"]

    blind_rows = [json.loads(l) for l in Path(args.blind_in).read_text(encoding="utf-8").splitlines() if l.strip()]
    if args.limit and args.limit > 0:
        blind_rows = blind_rows[: args.limit]

    done_ids: set[str] = set()
    if os.path.exists(args.out):
        for l in Path(args.out).read_text(encoding="utf-8").splitlines():
            if l.strip():
                done_ids.add(json.loads(l)["blindId"])
    todo = [r for r in blind_rows if r["blindId"] not in done_ids]
    if not todo:
        print(f"OK: All {len(blind_rows)} packets already extracted.")
        return 0

    def run_retry(prompt: str) -> tuple[dict[str, Any], dict[str, Any], int, str]:
        last_err: Exception | None = None
        for attempt in range(1, fr["maxAttemptsPerCall"] + 1):
            if cutoff_ts is not None and time.time() >= cutoff_ts:
                raise RuntimeError("Cutoff elapsed mid-run")
            try:
                parsed, usage, raw_txt = call_chat_stream(
                    args.base_url, api_key, model, prompt,
                    reasoning_effort=reasoning_effort, max_cost=max_cost,
                )
                return parsed, usage, attempt, raw_txt
            except Exception as exc:
                last_err = exc
                if "cost guard" in str(exc).lower() or "cutoff" in str(exc).lower():
                    raise
                time.sleep(min(25, 2 ** attempt))
        assert last_err is not None
        raise last_err

    def process_one(rec: dict[str, Any]) -> dict[str, Any]:
        bid = rec["blindId"]
        article = rec["article"]
        specs = DIM_SPECS[article]
        dim_lines = [f"- {k} (0..{v['max']}): {v['scale']}" for k, v in specs.items()]
        facts_rendered = "\n\n".join(f"§ {p['num']}. {p['text']}" for p in rec["paragraphs"])

        p1_prompt = PROMPT_TEMPLATE.format(article=article, dim_instructions="\n".join(dim_lines), facts_text=facts_rendered)
        p2_prompt = PROMPT_TEMPLATE.format(article=article, dim_instructions="\n".join(reversed(dim_lines)), facts_text=facts_rendered)

        p1_raw, u1, att1, rtxt1 = run_retry(p1_prompt)
        p2_raw, u2, att2, rtxt2 = run_retry(p2_prompt)

        p1_ver, p1_stats = verify_extraction_spans_raw(article, p1_raw.get("dimensions", {}), rec["paragraphs"])
        p2_ver, p2_stats = verify_extraction_spans_raw(article, p2_raw.get("dimensions", {}), rec["paragraphs"])

        consensus: dict[str, Any] = {}
        agree = 0
        for dim_id in specs:
            v1, v2 = p1_ver[dim_id]["value"], p2_ver[dim_id]["value"]
            if v1 == v2:
                agree += 1
                consensus[dim_id] = v1
            else:
                consensus[dim_id] = "unknown"

        return {
            "blindId": bid,
            "article": article,
            "modelLabel": "external-llm-extractor",
            "reasoningEffort": reasoning_effort,
            "pass1PromptSha256": hashlib.sha256(p1_prompt.encode("utf-8")).hexdigest(),
            "pass2PromptSha256": hashlib.sha256(p2_prompt.encode("utf-8")).hexdigest(),
            "pass1Attempts": att1,
            "pass2Attempts": att2,
            "pass1RawSha256": hashlib.sha256(rtxt1.encode("utf-8")).hexdigest(),
            "pass2RawSha256": hashlib.sha256(rtxt2.encode("utf-8")).hexdigest(),
            "pass1": p1_ver,
            "pass2": p2_ver,
            "pass1Stats": p1_stats,
            "pass2Stats": p2_stats,
            "usage": {"pass1": u1, "pass2": u2},
            "agreementCount": agree,
            "totalDimensions": len(specs),
            "consensusDimensions": consensus,
        }

    done_count = len(done_ids)
    total_count = len(blind_rows)
    failed: list[str] = []
    with open(args.out, "a", encoding="utf-8") as out_f:
        with ThreadPoolExecutor(max_workers=max(1, args.concurrency)) as pool:
            futs = {pool.submit(process_one, r): r["blindId"] for r in todo}
            for fut in as_completed(futs):
                bid = futs[fut]
                try:
                    res = fut.result()
                except Exception as exc:
                    if "cost guard" in str(exc).lower() or "cutoff" in str(exc).lower():
                        raise
                    failed.append(f"{bid}:{exc}")
                    print(f"[ERR] {bid}: {exc}", file=sys.stderr, flush=True)
                    continue
                out_f.write(json.dumps(res, ensure_ascii=False) + "\n")
                out_f.flush()
                done_count += 1
                if done_count % 25 == 0 or done_count == total_count:
                    p1s, p2s = res["pass1Stats"], res["pass2Stats"]
                    print(
                        f"[{done_count:04d}/{total_count}] {res['blindId']} ({res['article']}): "
                        f"agree={res['agreementCount']}/{res['totalDimensions']}, "
                        f"p1={p1s['verified_spans']}/{p1s['known']}, p2={p2s['verified_spans']}/{p2s['known']}",
                        flush=True,
                    )
    if failed:
        print(f"WARNING: {len(failed)} cases failed (re-run extract to resume): {failed[:10]}", file=sys.stderr)
        return 2
    print(f"OK: Extracted all {done_count}/{total_count} cases cleanly.")
    return 0


def build_extra_case_from_consensus(c: dict[str, Any], ext: dict[str, Any]) -> dict[str, Any] | None:
    art = c["article"]
    specs = DIM_SPECS[art]
    cons = ext["consensusDimensions"]
    holding = "applicant" if c["groundTruth"] == "violation" else "state"
    ratio: dict[str, Any] = {}
    counter: dict[str, Any] = {}
    for dim_id, sp in specs.items():
        val = cons.get(dim_id, "unknown")
        if not isinstance(val, int):
            return None
        pol = sp["polarity"]
        favors_holding = (holding == "applicant" and pol == "higher_favors_applicant") or (
            holding == "state" and pol == "higher_favors_state"
        )
        if favors_holding:
            ratio[dim_id] = val
        else:
            counter[dim_id] = val
    if not ratio:
        return None
    return {
        "caseId": c["blindId"],
        "hudocItemId": c["hudocItemId"],
        "caseName": c["blindId"],
        "article": art,
        "decisionDate": c["decisionDate"],
        "formation": c["formation"],
        "docKind": "judgment",
        "holding": holding,
        "margin": "moderate",
        "ratioFactors": ratio,
        "counterFactors": counter,
    }


def run_lean_batch_chunked(claims: list[dict[str, Any]], chunk_size: int = 100) -> dict[str, dict[str, Any]]:
    results: dict[str, dict[str, Any]] = {}
    for i in range(0, len(claims), chunk_size):
        chunk = claims[i : i + chunk_size]
        proc = subprocess.run(
            [str(LEAN_BIN), "verify", "--stdin"],
            input=json.dumps({"claims": chunk}),
            capture_output=True,
            text=True,
        )
        if proc.returncode not in (0, 2):
            raise RuntimeError(f"Lean verifier exited {proc.returncode}: {proc.stderr[:500]}")
        out = json.loads(proc.stdout)
        for r in out["results"]:
            results[r["claimId"]] = r
    return results


def summarize_mode(rows: list[dict[str, Any]], key_status: str, key_aligned: str) -> dict[str, Any]:
    def agg(sub: list[dict[str, Any]]) -> dict[str, Any]:
        counts = Counter(r[key_status] for r in sub)
        c_tot = sum(1 for r in sub if r[key_aligned] is not None)
        c_ok = sum(1 for r in sub if r[key_aligned] is True)
        app_tot = sum(1 for r in sub if r[key_status] == "constrained_applicant")
        app_ok = sum(1 for r in sub if r[key_status] == "constrained_applicant" and r[key_aligned] is True)
        st_tot = sum(1 for r in sub if r[key_status] == "constrained_state")
        st_ok = sum(1 for r in sub if r[key_status] == "constrained_state" and r[key_aligned] is True)
        return {
            "n": len(sub),
            "statusCounts": dict(counts),
            "coverage": round(c_tot / len(sub), 4) if sub else 0.0,
            "constrainedTotal": c_tot,
            "constrainedCorrect": c_ok,
            "precision": round(c_ok / c_tot, 4) if c_tot else None,
            "precisionWilson95CI": wilson_ci(c_ok, c_tot),
            "applicantConstrainedPrecision": f"{app_ok}/{app_tot}" if app_tot else "0/0",
            "stateConstrainedPrecision": f"{st_ok}/{st_tot}" if st_tot else "0/0",
        }

    return {
        "overall": agg(rows),
        "byArticle": {
            art: agg([r for r in rows if r["article"] == art])
            for art in ("Art.10", "Art.5§3-remand")
        },
    }


def cmd_evaluate(args: argparse.Namespace) -> int:
    prereg = json.loads(Path(args.prereg).read_text(encoding="utf-8"))
    ext_rows = [json.loads(l) for l in Path(args.extractions).read_text(encoding="utf-8").splitlines() if l.strip()]
    ext_by_blind = {r["blindId"]: r for r in ext_rows}
    ordered = [(c, ext_by_blind[c["blindId"]]) for c in prereg["cases"] if c["blindId"] in ext_by_blind]

    claims_a = [
        {
            "claimId": c["blindId"],
            "kind": "precedent_constraint",
            "assertedConclusion": "none",
            "article": c["article"],
            "queryDate": c["decisionDate"],
            "dimensions": ext["consensusDimensions"],
        }
        for c, ext in ordered
    ]
    lean_a = run_lean_batch_chunked(claims_a, chunk_size=100)

    all_extra_pool = [
        ec for c, ext in ordered
        if (ec := build_extra_case_from_consensus(c, ext)) is not None
    ]
    claims_b = [
        {
            "claimId": c["blindId"],
            "kind": "precedent_constraint",
            "assertedConclusion": "none",
            "article": c["article"],
            "queryDate": c["decisionDate"],
            "dimensions": ext["consensusDimensions"],
            "extraCases": [
                ec for ec in all_extra_pool
                if ec["caseId"] != c["blindId"] and ec["article"] == c["article"] and ec["decisionDate"] < c["decisionDate"]
            ],
        }
        for c, ext in ordered
    ]
    lean_b = run_lean_batch_chunked(claims_b, chunk_size=40)

    # Single-unknown sensitivity on Mode A
    sens_claims = []
    sens_map: list[tuple[str, str, int]] = []
    for c, ext in ordered:
        bid = c["blindId"]
        if lean_a[bid]["precedentStatus"] != "unconstrained":
            continue
        cons = ext["consensusDimensions"]
        specs = DIM_SPECS[c["article"]]
        for dim_id, sp in specs.items():
            if cons.get(dim_id) == "unknown":
                for lvl in (0, sp["max"]):
                    mod_dims = dict(cons)
                    mod_dims[dim_id] = lvl
                    cid = f"{bid}__{dim_id}__{lvl}"
                    sens_claims.append({
                        "claimId": cid,
                        "kind": "precedent_constraint",
                        "assertedConclusion": "none",
                        "article": c["article"],
                        "queryDate": c["decisionDate"],
                        "dimensions": mod_dims,
                    })
                    sens_map.append((bid, dim_id, lvl))
    lean_sens = run_lean_batch_chunked(sens_claims, chunk_size=200) if sens_claims else {}
    fragile_cases: dict[str, list[str]] = {}
    for bid, dim_id, lvl in sens_map:
        st = lean_sens[f"{bid}__{dim_id}__{lvl}"]["precedentStatus"]
        if st != "unconstrained":
            fragile_cases.setdefault(bid, []).append(f"{dim_id}={lvl}->{st}")

    p1_v = sum(ext["pass1Stats"]["verified_spans"] for _, ext in ordered)
    p1_k = sum(ext["pass1Stats"]["known"] for _, ext in ordered)
    p2_v = sum(ext["pass2Stats"]["verified_spans"] for _, ext in ordered)
    p2_k = sum(ext["pass2Stats"]["known"] for _, ext in ordered)
    tot_agree = sum(ext["agreementCount"] for _, ext in ordered)
    tot_dims = sum(ext["totalDimensions"] for _, ext in ordered)

    case_reports = []
    for c, ext in ordered:
        bid = c["blindId"]
        ra = lean_a[bid]
        rb = lean_b[bid]

        def check_align(pstat: str) -> bool | None:
            if pstat == "constrained_applicant":
                return c["groundTruth"] == "violation"
            if pstat == "constrained_state":
                return c["groundTruth"] == "no_violation"
            return None

        case_reports.append({
            "blindId": bid,
            "hudocItemId": c["hudocItemId"],
            "article": c["article"],
            "formation": c["formation"],
            "decisionDate": c["decisionDate"],
            "respondent": c["respondent"],
            "groundTruth": c["groundTruth"],
            "consensusDimensions": ext["consensusDimensions"],
            "passAgreement": f"{ext['agreementCount']}/{ext['totalDimensions']}",
            "modeA_status": ra["precedentStatus"],
            "modeA_supportingApplicant": ra["supportingApplicant"],
            "modeA_supportingState": ra["supportingState"],
            "modeA_aligned": check_align(ra["precedentStatus"]),
            "modeB_status": rb["precedentStatus"],
            "modeB_supportingApplicant": rb["supportingApplicant"],
            "modeB_supportingState": rb["supportingState"],
            "modeB_aligned": check_align(rb["precedentStatus"]),
            "singleUnknownSensitivityCount": len(fragile_cases.get(bid, [])),
        })

    summary = {
        "schemaVersion": "0.4.1-track1b-scale-eval",
        "evaluatedCases": len(ordered),
        "frozenRuntime": prereg["frozenRuntime"],
        "leakageAudit": prereg["leakageAudit"],
        "groundingMetrics": {
            "spanMatchMode": "raw_byte_exact_unnormalized_whitespace",
            "pass1RawSpanVerified": p1_v,
            "pass1KnownTotal": p1_k,
            "pass1RawSpanRate": round(p1_v / p1_k, 4) if p1_k else None,
            "pass2RawSpanVerified": p2_v,
            "pass2KnownTotal": p2_k,
            "pass2RawSpanRate": round(p2_v / p2_k, 4) if p2_k else None,
            "dualPassExactAgreement": f"{tot_agree}/{tot_dims}",
            "dualPassExactAgreementRate": round(tot_agree / tot_dims, 4) if tot_dims else None,
        },
        "modeA_seedBase22": summarize_mode(case_reports, "modeA_status", "modeA_aligned"),
        "modeB_chronologicalLFO": {
            "eligibleCompleteExtractedPoolSize": len(all_extra_pool),
            **summarize_mode(case_reports, "modeB_status", "modeB_aligned"),
        },
        "singleUnknownSensitivitySummary": {
            "unconstrainedCasesFlippingOnSingleUnknown": len(fragile_cases),
            "byArticle": {
                art: sum(1 for r in case_reports if r["article"] == art and r["singleUnknownSensitivityCount"] > 0)
                for art in ("Art.10", "Art.5§3-remand")
            },
        },
        "cases": case_reports,
    }
    Path(args.out).write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in summary.items() if k != "cases"}, indent=2, ensure_ascii=False))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_prep = sub.add_parser("prepare")
    p_prep.add_argument("--corpus-dir", required=True)
    p_prep.add_argument("--blind-out", required=True)
    p_prep.add_argument("--prereg-out", required=True)
    p_prep.add_argument("--max-cases", type=int, default=0)
    p_prep.add_argument("--seed", type=int, default=202612133)
    p_prep.add_argument("--reasoning-effort", default="high")
    p_prep.add_argument("--cutoff-utc", default="2026-12-15T23:00:00+00:00")

    p_ext = sub.add_parser("extract")
    p_ext.add_argument("--prereg", required=True)
    p_ext.add_argument("--blind-in", required=True)
    p_ext.add_argument("--out", required=True)
    p_ext.add_argument("--api-key-file", required=True)
    p_ext.add_argument("--base-url", required=True)
    p_ext.add_argument("--model", required=True)
    p_ext.add_argument("--concurrency", type=int, default=16)
    p_ext.add_argument("--limit", type=int, default=0)

    p_eval = sub.add_parser("evaluate")
    p_eval.add_argument("--prereg", required=True)
    p_eval.add_argument("--extractions", required=True)
    p_eval.add_argument("--out", required=True)

    args = ap.parse_args()
    if args.cmd == "prepare":
        return cmd_prepare(args)
    if args.cmd == "extract":
        return cmd_extract(args)
    if args.cmd == "evaluate":
        return cmd_evaluate(args)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())

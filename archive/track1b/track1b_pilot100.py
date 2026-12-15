#!/usr/bin/env python3
"""Track 1B v2: Pre-registered 100-case anonymized zero-leakage full-text HUDOC pilot.

Fixes every Track 1B v1 audit finding prior to scaling:
  1. Strict Art. 5 § 3 Limb-2 (`Art.5§3-remand`) separation matching Lean 4 `v0.4.1` (`NC34`).
  2. Strict case-family deduplication via parsed application-number sets (0 shared appnos with
     the 22 seed precedents in `Echr.Core.Precedent` AND 0 shared appnos across the 100 cases).
  3. Physical isolation of ONLY `I. THE CIRCUMSTANCES OF THE CASE` (stripping header, PROCEDURE,
     II. RELEVANT DOMESTIC LAW, THE LAW, FOR THESE REASONS, separate opinions, and friendly
     settlements), plus real scrubbing of applicant surnames/entities, respondent state names/
     demonyms, and all application numbers (`0/100` identity/state/outcome leakage audit).
  4. Complete pre-registration manifest freezing system prompt, user prompt template, model,
     reasoning_effort, transport, retry policy, and `15..220` char verbatim § quote bounds
     BEFORE any API call.
  5. Two-mode compiled Lean 4 evaluation (`lake exe echr verify --stdin`):
     - Mode A: 22-case HUDOC-verified landmark seed base (strict `< t`).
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
    "with exact verbatim paragraph citations (15 to 220 characters copied word-for-word from the cited paragraph). "
    "Never guess court outcomes or extrapolate unstated facts; use \"unknown\" whenever uncertain."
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
            "scale": "0=nominal/symbolic warning; 1=modest civil damages; 2=heavy civil damages, disciplinary sanction, administrative fine, or conditional discontinuation of proceedings without criminal conviction; 3=criminal conviction with fine or suspended prison sentence; 4=custodial imprisonment, detention, or prior restraint/publication ban",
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

PROMPT_TEMPLATE = """You are given ONLY the anonymized "I. THE CIRCUMSTANCES OF THE CASE" factual section of a court judgment (numbered paragraphs).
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
      "quote": "<exact verbatim substring copied word-for-word from that paragraph, 15 to 220 characters, OR empty string if unknown>"
    }}
  }}
}}

Strict rules:
1. Include EVERY allowed dimension key for {article}.
2. Every non-"unknown" value MUST cite a valid paragraph number present in the input AND a verbatim substring between 15 and 220 characters appearing word-for-word inside that exact paragraph.
3. The cited quote MUST directly support the assigned integer value. When in doubt or when facts are omitted, output "unknown".

ANONYMIZED FACTS TEXT:
{facts_text}
"""

# CoE respondent state names & demonyms to scrub for blind identity hygiene
STATE_TERMS = [
    "Albania", "Albanian", "Andorra", "Andorran", "Armenia", "Armenian",
    "Austria", "Austrian", "Azerbaijan", "Azerbaijani", "Belgium", "Belgian",
    "Bosnia and Herzegovina", "Bosnian", "Bulgaria", "Bulgarian", "Croatia", "Croatian",
    "Cyprus", "Cypriot", "Czech Republic", "Czechia", "Czech", "Denmark", "Danish",
    "Estonia", "Estonian", "Finland", "Finnish", "France", "French",
    "Georgia", "Georgian", "Germany", "German", "Greece", "Greek",
    "Hungary", "Hungarian", "Iceland", "Icelandic", "Ireland", "Irish",
    "Italy", "Italian", "Latvia", "Latvian", "Liechtenstein", "Lithuania", "Lithuanian",
    "Luxembourg", "Malta", "Maltese", "Republic of Moldova", "Moldova", "Moldovan",
    "Monaco", "Montenegro", "Montenegrin", "Netherlands", "Dutch",
    "North Macedonia", "Macedonia", "Macedonian", "Norway", "Norwegian",
    "Poland", "Polish", "Portugal", "Portuguese", "Romania", "Romanian",
    "Russian Federation", "Russia", "Russian", "San Marino", "Serbia", "Serbian",
    "Slovak Republic", "Slovakia", "Slovak", "Slovenia", "Slovenian",
    "Spain", "Spanish", "Sweden", "Swedish", "Switzerland", "Swiss",
    "Türkiye", "Turkey", "Turkish", "Ukraine", "Ukrainian",
    "United Kingdom", "British",
]
STATE_TERMS_SORTED = sorted(STATE_TERMS, key=len, reverse=True)
STATE_REGEX = re.compile(r"\b(?:" + "|".join(re.escape(w) for w in STATE_TERMS_SORTED) + r")\b", re.I)

TITLE_STOPWORDS = {
    "CASE", "OF", "THE", "AND", "OTHERS", "NO", "NOS", "IN", "ON", "FOR", "DE", "LA", "LE", "DU", "DES",
    "VON", "VAN", "DER", "DEN", "TER", "LTD", "INC", "LLC", "SAS", "SARL", "GMBH", "AG", "SA", "AS",
    "SRL", "SPA", "BV", "NV", "OY", "AB", "CO", "COMPANY", "ASSOCIATION", "FOUNDATION", "PARTY",
    "NEWSPAPER", "PUBLISHING", "HOUSE", "MEDIA", "PRESS", "GROUP", "BANK", "UNION", "CHURCH",
    "SOCIETY", "INSTITUTE", "CENTRE", "CENTER", "COMMITTEE", "COUNCIL", "COURT", "STATE", "REPUBLIC",
    "MUNICIPALITY", "CITY", "MINISTRY", "UNIVERSITY", "HOSPITAL", "PRISON", "POLICE", "ARMY",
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
    re.compile(r"\bRELEVANT\s+(?:DOMESTIC|INTERNATIONAL)\s+LAW\b", re.I),
    re.compile(r"\bDone\s+in\s+English\b", re.I),
    re.compile(r"\b\d{3,6}/\d{2,4}\b"),
]

REMAND_CUE_RE = re.compile(
    r"\b(?:pre-trial\s+detention|detention\s+on\s+remand|remanded\s+in\s+custody|"
    r"extended\s+(?:his|her|the\s+applicant(?:'s|’s)?)\s+detention|"
    r"extension\s+of\s+(?:his|her|the)?\s*detention|continued\s+detention|"
    r"release\s+on\s+bail|preventive\s+measure|house\s+arrest)\b",
    re.I,
)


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


def extract_title_party_tokens(title: str) -> list[str]:
    """Extract applicant surname / entity tokens from 'CASE OF X v. Y'."""
    t = re.sub(r"^\s*CASE\s+OF\s+", "", title or "", flags=re.I)
    left = re.split(r"\s+v\.\s+", t, maxsplit=1, flags=re.I)[0]
    left = re.sub(r"\(no\.\s*\d+\)", " ", left, flags=re.I)
    tokens: list[str] = []
    for tok in re.findall(r"[A-Za-zÀ-ÖØ-öø-ÿĀ-žА-я'-]{3,}", left):
        up = tok.upper().strip("'-")
        if len(up) < 3 or up in TITLE_STOPWORDS:
            continue
        tokens.append(tok.strip("'-"))
    # Deduplicate longest-first
    return sorted(set(tokens), key=len, reverse=True)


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


def extract_circumstances_only(full_text: str) -> tuple[str, list[dict[str, Any]]] | None:
    """Physically isolate ONLY 'I. THE CIRCUMSTANCES OF THE CASE' inside THE FACTS (strictly before
    II. RELEVANT DOMESTIC LAW and strictly before THE LAW)."""
    facts_matches = list(re.finditer(r"(?m)^\s*THE\s+FACTS\s*$", full_text))
    law_matches = list(re.finditer(r"(?m)^\s*THE\s+LAW\s*$", full_text))
    if not facts_matches or not law_matches:
        return None

    best_slice = None
    for fm in facts_matches:
        later_laws = [lm for lm in law_matches if lm.start() > fm.end()]
        if not later_laws:
            continue
        lm = later_laws[0]
        candidate = full_text[fm.end():lm.start()].strip()
        if len(candidate) < 800:
            continue
        # Physically strip II. RELEVANT DOMESTIC / INTERNATIONAL LAW
        dom_match = re.search(
            r"(?m)^\s*(?:II\.|B\.|III\.)?\s*RELEVANT\s+(?:DOMESTIC|INTERNATIONAL|COMPARATIVE|LEGAL|LAW)",
            candidate,
        )
        if dom_match:
            candidate = candidate[:dom_match.start()].strip()
        # Strip leading "I. THE CIRCUMSTANCES OF THE CASE" header line if present
        candidate = re.sub(r"(?m)^\s*(?:I\.|A\.)\s*THE\s+CIRCUMSTANCES\s+OF\s+THE\s+CASE\s*\n?", "", candidate).strip()
        if len(candidate) < 800 or len(candidate) > 40000:
            continue
        paras = parse_numbered_paragraphs(candidate)
        if len(paras) < 4:
            continue
        if best_slice is None or len(candidate) > len(best_slice[0]):
            best_slice = (candidate, paras)
    return best_slice


def anonymize_paragraphs(
    paras: list[dict[str, Any]],
    party_tokens: list[str],
    appnos: set[str],
    item_id: str,
) -> list[dict[str, Any]]:
    party_re = (
        re.compile(r"\b(?:" + "|".join(re.escape(tok) for tok in party_tokens) + r")\b", re.I)
        if party_tokens
        else None
    )
    cleaned: list[dict[str, Any]] = []
    for p in paras:
        txt = p["text"]
        txt = txt.replace(item_id, "[REDACTED_ID]")
        for a in appnos:
            txt = txt.replace(a, "[REDACTED_APPNO]")
        # Scrub ALL application-number shapes anywhere (including other cited ECtHR cases)
        txt = re.sub(r"\b[Aa]pplication\s+nos?\.\s*\d+/\d+(?:\s*(?:and|,)\s*\d+/\d+)*", "Application [REDACTED_APPNO]", txt)
        txt = re.sub(r"\b\d{3,6}/\d{2,4}\b", "[REDACTED_APPNO]", txt)
        if party_re is not None:
            txt = party_re.sub("[APPLICANT]", txt)
        txt = STATE_REGEX.sub("[STATE]", txt)
        cleaned.append({"num": p["num"], "text": txt})
    return cleaned


def audit_zero_leakage(
    paras: list[dict[str, Any]],
    party_tokens: list[str],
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
        issues.append(f"itemid_leak:{item_id}")
    for a in appnos:
        if a in joined:
            issues.append(f"appno_leak:{a}")
    if STATE_REGEX.search(joined):
        issues.append("state_name_leak")
    for tok in party_tokens:
        if re.search(r"\b" + re.escape(tok) + r"\b", joined, re.I):
            issues.append(f"party_token_leak:{tok}")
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
    if not os.path.exists(docs_path) or not os.path.exists(passages_path):
        print(f"ERROR: Missing parquet files in {args.corpus_dir}", file=sys.stderr)
        return 1

    con = duckdb.connect()
    docs = con.execute(
        f"SELECT doc_id, title, date FROM '{docs_path}' WHERE kind = 'aihm_judgment'"
    ).fetchall()

    buckets: dict[str, list[dict[str, Any]]] = {
        "Art10_V": [],
        "Art10_NV": [],
        "Art53Remand_V": [],
        "Art53Remand_NV": [],
    }
    for doc_id, title, _dt in docs:
        item_id = doc_id.split(":", 1)[1]
        if item_id in seed_ids:
            continue
        rec = cat_by_id.get(item_id)
        if not rec or rec.get("l") != "ENG" or rec.get("k") != "J":
            continue
        if rec.get("f") not in ("GC", "CH"):
            continue
        dec_date = rec.get("d") or ""
        if not ("2000-01-01" <= dec_date <= "2021-12-31"):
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
            "appno": rec.get("a") or "",
            "appnos": sorted(appnos),
            "decisionDate": dec_date,
            "formation": rec["f"],
            "respondent": rec.get("r") or "UNK",
        }
        if a10_v and not a10_nv:
            buckets["Art10_V"].append({**info, "article": "Art.10", "groundTruth": "violation"})
        elif a10_nv and not a10_v:
            buckets["Art10_NV"].append({**info, "article": "Art.10", "groundTruth": "no_violation"})
        if a53_v and not a53_nv:
            buckets["Art53Remand_V"].append({**info, "article": "Art.5§3-remand", "groundTruth": "violation"})
        elif a53_nv and not a53_v:
            buckets["Art53Remand_NV"].append({**info, "article": "Art.5§3-remand", "groundTruth": "no_violation"})

    rng = random.Random(args.seed)
    per_bucket = args.size // 4
    quotas = {
        "Art10_V": per_bucket,
        "Art10_NV": per_bucket,
        "Art53Remand_V": per_bucket,
        "Art53Remand_NV": per_bucket,
    }
    selected: list[dict[str, Any]] = []
    used_ids: set[str] = set(seed_ids)
    used_appnos: set[str] = set(seed_appnos)
    state_counts: Counter[str] = Counter()
    rejected: Counter[str] = Counter()

    for bname, quota in quotas.items():
        pool = sorted(buckets[bname], key=lambda x: x["itemId"])
        rng.shuffle(pool)
        picked = 0
        for cand in pool:
            if picked >= quota:
                break
            c_apps = set(cand["appnos"])
            if cand["itemId"] in used_ids or (c_apps & used_appnos):
                rejected["duplicate_family_or_id"] += 1
                continue
            if state_counts[cand["respondent"]] >= args.max_per_state:
                continue
            rows = con.execute(
                f"SELECT text FROM '{passages_path}' WHERE doc_id = ? "
                "ORDER BY CAST(split_part(pid, '#', 2) AS INTEGER)",
                [cand["doc_id"]],
            ).fetchall()
            full_text = "\n".join(r[0] for r in rows)
            # Guard against abridged / partial translations ("extracts")
            if "THE FACTS" not in full_text or "THE LAW" not in full_text:
                rejected["missing_sections"] += 1
                continue
            extracted = extract_circumstances_only(full_text)
            if extracted is None:
                rejected["no_clean_circumstances_or_length"] += 1
                continue
            raw_circ, paras = extracted
            # For Art. 5 § 3 Limb-2 remand bucket, require explicit continued-remand cues in facts
            if cand["article"] == "Art.5§3-remand" and not REMAND_CUE_RE.search(raw_circ):
                rejected["not_limb2_remand_facts"] += 1
                continue
            party_tokens = extract_title_party_tokens(cand["title"])
            scrubbed = anonymize_paragraphs(paras, party_tokens, c_apps, cand["itemId"])
            leaks = audit_zero_leakage(scrubbed, party_tokens, c_apps, cand["itemId"])
            if leaks:
                rejected["leakage:" + leaks[0].split(":")[0]] += 1
                continue

            selected.append({**cand, "paragraphs": scrubbed, "scrubbedPartyTokensCount": len(party_tokens)})
            used_ids.add(cand["itemId"])
            used_appnos |= c_apps
            state_counts[cand["respondent"]] += 1
            picked += 1

        if picked < quota:
            print(f"ERROR: Only found {picked}/{quota} clean cases for {bname} (rejected={dict(rejected)})", file=sys.stderr)
            return 1

    rng.shuffle(selected)
    blind_records = []
    prereg_cases = []
    for idx, item in enumerate(selected, 1):
        blind_id = f"BLIND2-{idx:03d}"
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
        "schemaVersion": "0.4.1-track1b-v2-prereg",
        "seed": args.seed,
        "cohortSize": len(prereg_cases),
        "excludedSeedPrecedentCount": len(seed_ids),
        "excludedSeedAppnoCount": len(seed_appnos),
        "familyOverlapWithSeedAppnos": 0,
        "internalFamilyOverlapCount": 0,
        "frozenRuntime": {
            "model": args.model,
            "reasoningEffort": args.reasoning_effort,
            "stream": True,
            "maxCostUsd": 0.0,
            "cutoffUtc": args.cutoff_utc,
            "maxAttemptsPerCall": 4,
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
            "domesticLawStripped": True,
            "partyNamesScrubbed": True,
            "stateNamesScrubbed": True,
            "appnosScrubbed": True,
            "rejectedCandidatesSummary": dict(rejected),
        },
        "preRegisteredMetrics": [
            "zero_leakage_audit_rate (outcome, domestic law, party names, respondent state names, appnos = 0/N)",
            "strict_verbatim_span_rate (15..220 chars exact substring in cited § for Pass 1 & Pass 2)",
            "dual_pass_exact_agreement_rate (reversed dimension order)",
            "mode_a_seed_base_coverage_and_precision_with_wilson_95_ci (22-case Lean 4 seed base, strict < t)",
            "mode_b_chronological_lfo_coverage_and_precision_with_wilson_95_ci (Lean 4 extraCases, strict < t)",
            "single_unknown_sensitivity_count (cases flipping if 1 unknown dim were imputed)",
        ],
        "cases": prereg_cases,
    }
    os.makedirs(os.path.dirname(os.path.abspath(args.prereg_out)), exist_ok=True)
    with open(args.prereg_out, "w", encoding="utf-8") as pf:
        json.dump(prereg, pf, indent=2, ensure_ascii=False)
        pf.write("\n")

    print(
        f"OK: Prepared {len(prereg_cases)}/{args.size} anonymized zero-leakage blind packets across "
        f"{prereg['stratification']['uniqueRespondentStates']} CoE States "
        f"(GC={prereg['stratification']['grandChamberCount']}, CH={prereg['stratification']['chamberCount']}, "
        f"dates={prereg['stratification']['dateRange'][0]}..{prereg['stratification']['dateRange'][1]})."
    )
    return 0


def verify_extraction_spans(
    article: str,
    extracted_dims: dict[str, Any],
    paragraphs: list[dict[str, Any]],
) -> tuple[dict[str, Any], dict[str, int]]:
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
        reject_reason = "unverified_paragraph_span"
        if isinstance(pnum, int) and pnum in para_map and isinstance(quote, str):
            norm_para = re.sub(r"\s+", " ", para_map[pnum])
            norm_quote = re.sub(r"\s+", " ", quote.strip())
            if not (SPAN_MIN_CHARS <= len(norm_quote) <= SPAN_MAX_CHARS):
                reject_reason = f"quote_length_out_of_bounds:{len(norm_quote)}"
            elif norm_quote in norm_para:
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
    model = (args.model or fr["model"]).strip()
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
                time.sleep(min(20, 2 ** attempt))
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

        p1_ver, p1_stats = verify_extraction_spans(article, p1_raw.get("dimensions", {}), rec["paragraphs"])
        p2_ver, p2_stats = verify_extraction_spans(article, p2_raw.get("dimensions", {}), rec["paragraphs"])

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
            "model": model,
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
    with open(args.out, "a", encoding="utf-8") as out_f:
        with ThreadPoolExecutor(max_workers=max(1, args.concurrency)) as pool:
            futs = {pool.submit(process_one, r): r["blindId"] for r in todo}
            for fut in as_completed(futs):
                res = fut.result()
                out_f.write(json.dumps(res, ensure_ascii=False) + "\n")
                out_f.flush()
                done_count += 1
                p1s, p2s = res["pass1Stats"], res["pass2Stats"]
                print(
                    f"[{done_count:03d}/{total_count}] {res['blindId']} ({res['article']}): "
                    f"agree={res['agreementCount']}/{res['totalDimensions']}, "
                    f"p1={p1s['verified_spans']}/{p1s['known']} (att={res['pass1Attempts']}), "
                    f"p2={p2s['verified_spans']}/{p2s['known']} (att={res['pass2Attempts']})",
                    flush=True,
                )
    return 0


def build_extra_case_from_consensus(c: dict[str, Any], ext: dict[str, Any]) -> dict[str, Any] | None:
    """Convert an earlier blind-extracted case into a strict Horty `PrecedentCase` for Mode B
    chronological `< t` evaluation inside compiled Lean 4:
      - Dimensions pointing toward the case's ground-truth holding become `ratioFactors`,
      - Dimensions pointing against the holding become `counterFactors`.
    Requires ALL dimensions of that article to be known (zero imputation of unknowns!)."""
    art = c["article"]
    specs = DIM_SPECS[art]
    cons = ext["consensusDimensions"]
    holding = "applicant" if c["groundTruth"] == "violation" else "state"
    ratio: dict[str, Any] = {}
    counter: dict[str, Any] = {}
    for dim_id, sp in specs.items():
        val = cons.get(dim_id, "unknown")
        if not isinstance(val, int):
            return None  # Strict: only completely extracted cases enter chronological LFO base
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


def run_lean_batch(claims: list[dict[str, Any]]) -> dict[str, dict[str, Any]]:
    proc = subprocess.run(
        [str(LEAN_BIN), "verify", "--stdin"],
        input=json.dumps({"claims": claims}),
        capture_output=True,
        text=True,
    )
    if proc.returncode not in (0, 2):
        raise RuntimeError(f"Lean verifier exited {proc.returncode}: {proc.stderr[:500]}")
    out = json.loads(proc.stdout)
    return {r["claimId"]: r for r in out["results"]}


def summarize_mode(rows: list[dict[str, Any]], key_status: str, key_aligned: str) -> dict[str, Any]:
    def agg(sub: list[dict[str, Any]]) -> dict[str, Any]:
        counts = Counter(r[key_status] for r in sub)
        c_tot = sum(1 for r in sub if r[key_aligned] is not None)
        c_ok = sum(1 for r in sub if r[key_aligned] is True)
        return {
            "n": len(sub),
            "statusCounts": dict(counts),
            "coverage": round(c_tot / len(sub), 4) if sub else 0.0,
            "constrainedTotal": c_tot,
            "constrainedCorrect": c_ok,
            "precision": round(c_ok / c_tot, 4) if c_tot else None,
            "precisionWilson95CI": wilson_ci(c_ok, c_tot),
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

    # Mode A: Seed base only (22 landmark HUDOC precedents, strict < t)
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
    lean_a = run_lean_batch(claims_a)

    # Mode B: Chronological < t leave-future-out via compiled Lean 4 extraCases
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
            # Pass ALL other complete extracted cases; Lean 4 Theorem 1 enforces strict `< decisionDate`!
            "extraCases": [ec for ec in all_extra_pool if ec["caseId"] != c["blindId"] and ec["article"] == c["article"]],
        }
        for c, ext in ordered
    ]
    lean_b = run_lean_batch(claims_b)

    # Single-unknown sensitivity check on Mode A (how many unconstrained cases flip if 1 unknown dim is filled)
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
    lean_sens = run_lean_batch(sens_claims) if sens_claims else {}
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
            "singleUnknownSensitivity": fragile_cases.get(bid, []),
        })

    summary = {
        "schemaVersion": "0.4.1-track1b-v2-eval",
        "evaluatedCases": len(ordered),
        "frozenRuntime": prereg["frozenRuntime"],
        "leakageAudit": prereg["leakageAudit"],
        "groundingMetrics": {
            "pass1StrictSpanVerified": p1_v,
            "pass1KnownTotal": p1_k,
            "pass1StrictSpanRate": round(p1_v / p1_k, 4) if p1_k else None,
            "pass2StrictSpanVerified": p2_v,
            "pass2KnownTotal": p2_k,
            "pass2StrictSpanRate": round(p2_v / p2_k, 4) if p2_k else None,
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
                art: sum(1 for r in case_reports if r["article"] == art and r["singleUnknownSensitivity"])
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
    p_prep.add_argument("--size", type=int, default=100)
    p_prep.add_argument("--max-per-state", type=int, default=6)
    p_prep.add_argument("--seed", type=int, default=202612132)
    p_prep.add_argument("--model", default="external-llm-extractor")
    p_prep.add_argument("--reasoning-effort", default="high")
    p_prep.add_argument("--cutoff-utc", default="2026-12-15T23:00:00+00:00")

    p_ext = sub.add_parser("extract")
    p_ext.add_argument("--prereg", required=True)
    p_ext.add_argument("--blind-in", required=True)
    p_ext.add_argument("--out", required=True)
    p_ext.add_argument("--api-key-file", required=True)
    p_ext.add_argument("--base-url", required=True)
    p_ext.add_argument("--model", required=True)
    p_ext.add_argument("--concurrency", type=int, default=8)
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

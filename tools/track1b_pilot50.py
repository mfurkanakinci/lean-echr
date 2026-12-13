#!/usr/bin/env python3
"""Track 1B: Pre-registered 50-case zero-leakage full-text HUDOC extraction pilot.

Subcommands:
  prepare   --corpus-dir <dir> --blind-out <jsonl> --prereg-out <json>
            Deterministically selects a stratified 50-case pan-European cohort
            (25 Art. 10 + 25 Art. 5 § 3; balanced violation / non-violation;
            excluding all 15 cases in Echr.Core.Precedent), physically strips
            everything outside THE FACTS (header, procedure, THE LAW, holding,
            operative part, separate opinions), scrubs case/application IDs,
            runs an automated zero-leakage audit (must be 0/50), and writes the
            frozen pre-registration manifest BEFORE any LLM API call.

  extract   --blind-in <jsonl> --out <jsonl> --api-key-file <f> --base-url <url> --model <m>
            Runs dual-pass OpenAI-compatible structured extraction strictly on
            blind THE FACTS packets, verifying every cited § paragraph and quote
            verbatim against the source blind packet.

  evaluate  --prereg <json> --extractions <jsonl> --out <json>
            Feeds verified blind extractions into compiled `lake exe echr verify`
            at each case's authentic decisionDate (strict `< t` temporal cutoff)
            and computes all pre-registered metrics against HUDOC ground truth.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
import random
import re
import subprocess
import sys
import time
import urllib.error
import urllib.request
from collections import Counter
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
HUDOC_CATALOG = ROOT / "data" / "hudoc_complete_catalog.json.gz"
LEAN_BIN = ROOT / "lean" / ".lake" / "build" / "bin" / "echr"

EXISTING_PRECEDENT_IDS = {
    "001-57499", "001-57584", "001-58369", "001-58279",
    "001-61127", "001-67816", "001-122787", "001-154265",
    "001-155105", "001-158235", "001-161898",
    "001-57450", "001-57595", "001-77177", "001-164928",
}

DIM_SPECS: dict[str, dict[str, Any]] = {
    "Art.10": {
        "art10_speech_public_interest": {
            "max": 3,
            "scale": "0=commercial advertisement; 1=artistic or purely private speech; 2=matter of public debate; 3=political debate or press watchdog reporting on public officials/matters of intense public interest",
        },
        "art10_sanction_severity": {
            "max": 4,
            "scale": "0=nominal/symbolic sanction; 1=modest civil damages/warning; 2=heavy civil damages or disciplinary sanction; 3=criminal fine or suspended sentence; 4=imprisonment, detention, or prior restraint/ban",
        },
        "art10_factual_basis_good_faith": {
            "max": 3,
            "scale": "0=malicious fabrication; 1=unverified factual allegation without basis; 2=value judgment with factual basis; 3=diligent responsible journalism with verified sources",
        },
        "art10_hate_violence_incitement": {
            "max": 3,
            "scale": "0=none; 1=harsh polemic or offensive criticism without incitement; 2=ambiguous provocation; 3=manifest hate speech or direct incitement to violence",
        },
        "art10_domestic_balancing_quality": {
            "max": 3,
            "scale": "0=no domestic balancing reasoning described; 1=formalistic or one-sided domestic reasoning; 2=partial engagement with freedom of expression arguments; 3=thorough domestic balancing applying relevant proportionality criteria",
        },
    },
    "Art.5§3": {
        "art5_3_custody_duration_band": {
            "max": 3,
            "scale": "0=24 hours or less before judge; 1=25 to 48 hours; 2=49 to 96 hours or initial pre-trial remand order; 3=over 96 hours without judicial review OR prolonged pre-trial detention (months/years)",
        },
        "art5_3_individualised_reasons": {
            "max": 3,
            "scale": "0=stereotyped/abstract formulaic detention reasons; 1=generic reliance on gravity of offence only; 2=concrete initial grounds for detention; 3=continuously updated concrete individualised grounds across extensions",
        },
        "art5_3_alternatives_considered": {
            "max": 2,
            "scale": "0=alternative measures (bail/supervision/house arrest) never considered; 1=pro forma rejection of alternatives; 2=concrete assessment of bail or alternative preventive measures",
        },
        "art5_3_special_diligence": {
            "max": 2,
            "scale": "0=unexplained prolonged periods of inactivity by authorities; 1=mixed conduct with some delays; 2=continuous active investigation and trial diligence",
        },
    },
}

PROMPT_TEMPLATE = """You are a strictly factual legal information extractor.
You are given ONLY the anonymized "THE FACTS" section of a court judgment (numbered paragraphs).
You MUST NOT guess the court's final outcome or invent any facts not explicitly stated in the provided paragraphs.
If a dimension cannot be determined strictly from the provided text, you MUST output "unknown".

Target provision: {article}
Allowed dimensions and integer scales:
{dim_instructions}

Return ONLY a valid JSON object matching this exact schema:
{{
  "dimensions": {{
    "<dimension_id>": {{
      "value": <integer in allowed range OR "not_applicable" OR "unknown">,
      "paragraph": <integer paragraph number from text OR null if unknown>,
      "quote": "<exact verbatim substring copied from that paragraph, 15-220 chars, OR empty string if unknown>"
    }}
  }}
}}

Rules:
1. Include EVERY allowed dimension key for {article}.
2. Every non-"unknown" value MUST cite a valid paragraph number present in the input AND a verbatim quote substring that appears word-for-word inside that exact paragraph.
3. Never cite facts outside the provided paragraphs. When in doubt, use "unknown".

ANONYMIZED FACTS TEXT:
{facts_text}
"""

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
    re.compile(r"\bApplication\s+nos?\.\s*\d+/\d+\b", re.I),
    re.compile(r"\bDone\s+in\s+English\b", re.I),
]


def has_art(lst: list[str] | None, code: str) -> bool:
    return any(x == code or x.startswith(code + "-") for x in (lst or []))


def extract_facts_only(full_text: str) -> tuple[str, list[dict[str, Any]]] | None:
    """Physically isolate ONLY the body THE FACTS section (strictly before THE LAW).

    Handles Grand Chamber judgments with a Table of Contents by finding the last
    standalone `THE FACTS` heading that precedes a standalone `THE LAW` heading
    and verifying real numbered paragraphs inside the slice.
    """
    facts_matches = list(re.finditer(r"(?m)^\s*THE\s+FACTS\s*$", full_text))
    law_matches = list(re.finditer(r"(?m)^\s*THE\s+LAW\s*$", full_text))
    if not facts_matches or not law_matches:
        return None

    best_slice = None
    for fm in facts_matches:
        # First THE LAW strictly after this THE FACTS heading
        later_laws = [lm for lm in law_matches if lm.start() > fm.end()]
        if not later_laws:
            continue
        lm = later_laws[0]
        candidate = full_text[fm.end():lm.start()].strip()
        # Reject Table of Contents slices (too short or lacking numbered body paragraphs)
        if len(candidate) < 800:
            continue
        # Count numbered paragraphs like "\n12. " or "^12. "
        paras = parse_numbered_paragraphs(candidate)
        if len(paras) < 4:
            continue
        # Prefer the longest valid body slice (skips TOC)
        if best_slice is None or len(candidate) > len(best_slice[0]):
            best_slice = (candidate, paras)

    if best_slice is None:
        return None

    # Truncate at "II. RELEVANT DOMESTIC LAW" only if total > 24000 chars, keeping circumstances intact
    raw_slice, paras = best_slice
    if len(raw_slice) > 24000:
        dom_match = re.search(r"(?m)^\s*(?:II\.|B\.)\s*RELEVANT\s+(?:DOMESTIC|INTERNATIONAL)", raw_slice)
        if dom_match and dom_match.start() >= 1500:
            trimmed = raw_slice[:dom_match.start()].strip()
            t_paras = parse_numbered_paragraphs(trimmed)
            if len(t_paras) >= 4:
                raw_slice, paras = trimmed, t_paras

    if len(raw_slice) > 28000 or len(raw_slice) < 800:
        return None

    return raw_slice, paras


def parse_numbered_paragraphs(text: str) -> list[dict[str, Any]]:
    """Parse ECtHR numbered paragraphs (`12. ...`) preserving exact paragraph numbers."""
    matches = list(re.finditer(r"(?m)^(\d{1,3})\.\s+", text))
    if not matches:
        return []
    paras: list[dict[str, Any]] = []
    seen_nums: set[int] = set()
    for idx, m in enumerate(matches):
        num = int(m.group(1))
        # Guard against embedded sub-lists resetting to 1 after paragraph 15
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


def scrub_identifiers(
    paras: list[dict[str, Any]],
    title: str,
    appno_raw: str,
    item_id: str,
) -> list[dict[str, Any]]:
    """Scrub case-identifying application numbers and item IDs from paragraphs."""
    appnos = [a.strip() for a in re.split(r"[;,\s]+", appno_raw or "") if "/" in a]
    cleaned = []
    for p in paras:
        txt = p["text"]
        txt = txt.replace(item_id, "[REDACTED_ID]")
        for a in appnos:
            txt = txt.replace(a, "[REDACTED_APPNO]")
        # Scrub explicit "Application no(s). 12345/09" patterns
        txt = re.sub(r"\b[Aa]pplication\s+nos?\.\s*\d+/\d+(?:\s*(?:and|,)\s*\d+/\d+)*", "Application [REDACTED_APPNO]", txt)
        cleaned.append({"num": p["num"], "text": txt})
    return cleaned


def audit_zero_leakage(paras: list[dict[str, Any]], appno_raw: str, item_id: str) -> list[str]:
    """Return list of leakage violations (must be empty for inclusion)."""
    joined = "\n".join(f"{p['num']}. {p['text']}" for p in paras)
    issues: list[str] = []
    for pat in LEAK_PATTERNS:
        m = pat.search(joined)
        if m:
            issues.append(f"pattern:{pat.pattern}@{m.group(0)[:40]}")
    if item_id in joined:
        issues.append(f"itemid_leak:{item_id}")
    for a in re.split(r"[;,\s]+", appno_raw or ""):
        a = a.strip()
        if "/" in a and a in joined:
            issues.append(f"appno_leak:{a}")
    return issues


def cmd_prepare(args: argparse.Namespace) -> int:
    import duckdb

    with gzip.open(HUDOC_CATALOG, "rt", encoding="utf-8") as f:
        cat = json.load(f)
    cat_by_id = {r["id"]: r for r in cat}

    docs_path = os.path.join(args.corpus_dir, "docs.parquet")
    passages_path = os.path.join(args.corpus_dir, "passages.parquet")
    if not os.path.exists(docs_path) or not os.path.exists(passages_path):
        print(f"ERROR: Missing docs.parquet or passages.parquet in {args.corpus_dir}", file=sys.stderr)
        return 1

    con = duckdb.connect()
    docs = con.execute(
        f"SELECT doc_id, title, date FROM '{docs_path}' WHERE kind = 'aihm_judgment'"
    ).fetchall()

    # Build stratified candidate pools (2000-01-01 .. 2021-12-31, ENG, GC/CH, clean single-direction v/nv)
    buckets: dict[str, list[dict[str, Any]]] = {
        "Art10_V": [],
        "Art10_NV": [],
        "Art53_V": [],
        "Art53_NV": [],
    }
    for doc_id, title, dt in docs:
        item_id = doc_id.split(":", 1)[1]
        if item_id in EXISTING_PRECEDENT_IDS:
            continue
        rec = cat_by_id.get(item_id)
        if not rec or rec.get("l") != "ENG" or rec.get("k") != "J":
            continue
        if rec.get("f") not in ("GC", "CH"):
            continue
        dec_date = rec.get("d") or ""
        if not ("2000-01-01" <= dec_date <= "2021-12-31"):
            continue
        v, nv = rec.get("v") or [], rec.get("nv") or []
        a10_v, a10_nv = has_art(v, "10"), has_art(nv, "10")
        a53_v, a53_nv = has_art(v, "5-3"), has_art(nv, "5-3")
        info = {
            "doc_id": doc_id,
            "itemId": item_id,
            "title": rec.get("t") or title or "",
            "appno": rec.get("a") or "",
            "decisionDate": dec_date,
            "formation": rec["f"],
            "respondent": rec.get("r") or "UNK",
        }
        if a10_v and not a10_nv:
            buckets["Art10_V"].append({**info, "article": "Art.10", "groundTruth": "violation"})
        elif a10_nv and not a10_v:
            buckets["Art10_NV"].append({**info, "article": "Art.10", "groundTruth": "no_violation"})
        if a53_v and not a53_nv:
            buckets["Art53_V"].append({**info, "article": "Art.5§3", "groundTruth": "violation"})
        elif a53_nv and not a53_v:
            buckets["Art53_NV"].append({**info, "article": "Art.5§3", "groundTruth": "no_violation"})

    rng = random.Random(args.seed)
    quotas = {"Art10_V": 13, "Art10_NV": 12, "Art53_V": 13, "Art53_NV": 12}
    selected: list[dict[str, Any]] = []
    used_ids: set[str] = set()
    state_counts: Counter[str] = Counter()
    rejected_reasons: Counter[str] = Counter()

    for bname, quota in quotas.items():
        pool = sorted(buckets[bname], key=lambda x: x["itemId"])
        rng.shuffle(pool)
        # Prioritize a small mix of GC + CH, keeping pan-European state diversity (cap 3 per state)
        picked = 0
        for cand in pool:
            if picked >= quota:
                break
            if cand["itemId"] in used_ids:
                continue
            if state_counts[cand["respondent"]] >= 3:
                continue
            rows = con.execute(
                f"SELECT text FROM '{passages_path}' WHERE doc_id = ? "
                "ORDER BY CAST(split_part(pid, '#', 2) AS INTEGER)",
                [cand["doc_id"]],
            ).fetchall()
            full_text = "\n".join(r[0] for r in rows)
            extracted = extract_facts_only(full_text)
            if extracted is None:
                rejected_reasons["no_clean_facts_section_or_length"] += 1
                continue
            _, paras = extracted
            scrubbed = scrub_identifiers(paras, cand["title"], cand["appno"], cand["itemId"])
            leaks = audit_zero_leakage(scrubbed, cand["appno"], cand["itemId"])
            if leaks:
                rejected_reasons["leakage_guard:" + leaks[0].split(":")[0]] += 1
                continue

            selected.append({**cand, "paragraphs": scrubbed})
            used_ids.add(cand["itemId"])
            state_counts[cand["respondent"]] += 1
            picked += 1

        if picked < quota:
            print(f"ERROR: Only found {picked}/{quota} clean zero-leakage cases for {bname}", file=sys.stderr)
            return 1

    # Assign randomized opaque blind IDs so ordering leaks neither article nor outcome
    rng.shuffle(selected)
    blind_records = []
    prereg_cases = []
    for idx, item in enumerate(selected, 1):
        blind_id = f"BLIND-{idx:02d}"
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

    # Write local blind JSONL (never committed to git)
    os.makedirs(os.path.dirname(os.path.abspath(args.blind_out)), exist_ok=True)
    with open(args.blind_out, "w", encoding="utf-8") as bf:
        for rec in blind_records:
            bf.write(json.dumps(rec, ensure_ascii=False) + "\n")

    # Write public pre-registration manifest (zero copyrighted full text)
    prereg = {
        "schemaVersion": "0.4.0-track1b-prereg",
        "seed": args.seed,
        "cohortSize": len(prereg_cases),
        "excludedExistingPrecedentIds": sorted(EXISTING_PRECEDENT_IDS),
        "stratification": {
            "Art.10_violation": sum(1 for c in prereg_cases if c["article"] == "Art.10" and c["groundTruth"] == "violation"),
            "Art.10_no_violation": sum(1 for c in prereg_cases if c["article"] == "Art.10" and c["groundTruth"] == "no_violation"),
            "Art.5§3_violation": sum(1 for c in prereg_cases if c["article"] == "Art.5§3" and c["groundTruth"] == "violation"),
            "Art.5§3_no_violation": sum(1 for c in prereg_cases if c["article"] == "Art.5§3" and c["groundTruth"] == "no_violation"),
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
            "rejectedCandidatesSummary": dict(rejected_reasons),
        },
        "promptTemplateSha256": hashlib.sha256(PROMPT_TEMPLATE.encode("utf-8")).hexdigest(),
        "preRegisteredMetrics": [
            "zero_leakage_audit_rate (target: 100%, 0/50 leaks)",
            "exact_paragraph_span_verification_rate (% of non-unknown dimension values whose quote appears verbatim in cited §)",
            "dual_pass_inter_pass_agreement_rate (exact dimension agreement between Pass 1 and Pass 2)",
            "lean4_precedent_coverage_vs_abstention (constrained_applicant, constrained_state, chapman_tension, unconstrained)",
            "directional_precision_on_constrained_cases (against HUDOC v/nv at authentic decisionDate strict < t cutoff)",
        ],
        "expectedHypotheses": [
            "H1: Strict < t temporal evaluation over the 15-case seed precedent base yields substantial unconstrained/chapman_tension abstention on out-of-sample cases (confirming non-circularity rather than artificial 100% accuracy).",
            "H2: Cases constrained unambiguously by Echr.Core.Precedent (constrained_applicant / constrained_state) align strongly with HUDOC ground-truth direction, while discrepancies diagnose missing legal dimensions or uncodified departures.",
            "H3: Enforcing verbatim § quote verification eliminates unsupported factual extrapolations.",
        ],
        "cases": prereg_cases,
    }
    os.makedirs(os.path.dirname(os.path.abspath(args.prereg_out)), exist_ok=True)
    with open(args.prereg_out, "w", encoding="utf-8") as pf:
        json.dump(prereg, pf, indent=2, ensure_ascii=False)
        pf.write("\n")

    print(
        f"OK: Prepared {len(prereg_cases)}/50 zero-leakage blind HUDOC packets across "
        f"{prereg['stratification']['uniqueRespondentStates']} CoE States "
        f"(GC={prereg['stratification']['grandChamberCount']}, CH={prereg['stratification']['chamberCount']}, "
        f"dates={prereg['stratification']['dateRange'][0]}..{prereg['stratification']['dateRange'][1]})."
    )
    print(f"  Pre-registration manifest -> {args.prereg_out}")
    print(f"  Local blind packets       -> {args.blind_out}")
    return 0


def verify_extraction_spans(
    article: str,
    extracted_dims: dict[str, Any],
    paragraphs: list[dict[str, Any]],
) -> tuple[dict[str, Any], dict[str, int]]:
    """Strictly verify every extracted dimension against schema bounds and verbatim § spans."""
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
        # Exact § paragraph + normalized whitespace verbatim substring match
        span_ok = False
        if isinstance(pnum, int) and pnum in para_map and isinstance(quote, str) and len(quote.strip()) >= 10:
            norm_para = re.sub(r"\s+", " ", para_map[pnum])
            norm_quote = re.sub(r"\s+", " ", quote.strip())
            if norm_quote in norm_para:
                span_ok = True
        if span_ok:
            stats["verified_spans"] += 1
            verified[dim_id] = {"value": val, "paragraph": pnum, "quote": quote.strip(), "spanVerified": True}
        else:
            stats["failed_spans"] += 1
            # Fail-closed: downgrade unverified span to unknown!
            verified[dim_id] = {
                "value": "unknown",
                "rawUnverifiedValue": val,
                "paragraph": pnum,
                "quote": quote[:120],
                "spanVerified": False,
                "rejectedReason": "unverified_paragraph_span",
            }
    return verified, stats


def call_openai_compatible(
    base_url: str,
    api_key: str,
    model: str,
    prompt: str,
    temperature: float = 0.0,
    reasoning_effort: str | None = None,
    use_stream: bool = True,
    max_cost: float | None = 0.0,
) -> tuple[dict[str, Any], dict[str, Any]]:
    url = base_url.rstrip("/")
    if not url.endswith("/chat/completions"):
        url = url + "/chat/completions"
    body: dict[str, Any] = {
        "model": model,
        "messages": [
            {"role": "system", "content": "You output only strict JSON with verbatim paragraph citations."},
            {"role": "user", "content": prompt},
        ],
    }
    if reasoning_effort:
        body["reasoning_effort"] = reasoning_effort
    else:
        body["temperature"] = temperature
    if use_stream:
        body["stream"] = True
        body["stream_options"] = {"include_usage": True}

    req = urllib.request.Request(
        url,
        data=json.dumps(body).encode("utf-8"),
        headers={
            "Authorization": f"Bearer {api_key}",
            "Content-Type": "application/json",
            "User-Agent": "lean-echr/0.4.0",
        },
        method="POST",
    )
    usage: dict[str, Any] = {}
    if use_stream:
        chunks: list[str] = []
        deadline = time.time() + 240
        with urllib.request.urlopen(req, timeout=180) as resp:
            for raw_line in resp:
                if time.time() > deadline:
                    raise TimeoutError("SSE total stream deadline exceeded")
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
                    delta = choices[0].get("delta") or {}
                    piece = delta.get("content")
                    if piece:
                        chunks.append(piece)
        content = "".join(chunks)
    else:
        with urllib.request.urlopen(req, timeout=180) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        usage = data.get("usage") or {}
        content = data["choices"][0]["message"]["content"]

    if max_cost is not None:
        cost = float(usage.get("cost") or 0.0)
        if cost > max_cost:
            raise RuntimeError(f"Fail-closed cost guard triggered: cost={cost} > max_cost={max_cost}")

    content = re.sub(r"^```(?:json)?\s*|\s*```$", "", (content or "").strip(), flags=re.S)
    try:
        parsed = json.loads(content)
    except json.JSONDecodeError:
        s = content.find("{")
        e = content.rfind("}")
        if s >= 0 and e > s:
            parsed = json.loads(content[s : e + 1])
        else:
            raise
    return parsed, usage


def cmd_extract(args: argparse.Namespace) -> int:
    from concurrent.futures import ThreadPoolExecutor, as_completed
    from datetime import datetime

    if args.cutoff_utc:
        cutoff_ts = datetime.fromisoformat(args.cutoff_utc).timestamp()
        if time.time() >= cutoff_ts:
            print(f"ERROR: Free-window cutoff elapsed ({args.cutoff_utc})", file=sys.stderr)
            return 1
    else:
        cutoff_ts = None

    api_key = Path(args.api_key_file).read_text(encoding="utf-8").strip()
    base_url = args.base_url.strip()
    model = args.model.strip()

    blind_rows = [json.loads(line) for line in Path(args.blind_in).read_text(encoding="utf-8").splitlines() if line.strip()]
    if args.limit and args.limit > 0:
        blind_rows = blind_rows[: args.limit]

    done_ids: set[str] = set()
    if os.path.exists(args.out):
        for line in Path(args.out).read_text(encoding="utf-8").splitlines():
            if line.strip():
                done_ids.add(json.loads(line)["blindId"])

    todo = [r for r in blind_rows if r["blindId"] not in done_ids]
    if not todo:
        print(f"OK: All {len(blind_rows)} blind packets already extracted in {args.out}")
        return 0

    def run_with_retry(prompt: str) -> tuple[dict[str, Any], dict[str, Any]]:
        last_err: Exception | None = None
        for attempt in range(1, 5):
            if cutoff_ts is not None and time.time() >= cutoff_ts:
                raise RuntimeError("Free-window cutoff elapsed mid-run")
            try:
                return call_openai_compatible(
                    base_url,
                    api_key,
                    model,
                    prompt,
                    temperature=0.0,
                    reasoning_effort=args.reasoning_effort,
                    use_stream=not args.no_stream,
                    max_cost=args.max_cost,
                )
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

        p1_prompt = PROMPT_TEMPLATE.format(
            article=article,
            dim_instructions="\n".join(dim_lines),
            facts_text=facts_rendered,
        )
        p2_prompt = PROMPT_TEMPLATE.format(
            article=article,
            dim_instructions="\n".join(reversed(dim_lines)),
            facts_text=facts_rendered,
        )

        pass1_raw, u1 = run_with_retry(p1_prompt)
        pass2_raw, u2 = run_with_retry(p2_prompt)

        p1_ver, p1_stats = verify_extraction_spans(article, pass1_raw.get("dimensions", {}), rec["paragraphs"])
        p2_ver, p2_stats = verify_extraction_spans(article, pass2_raw.get("dimensions", {}), rec["paragraphs"])

        consensus: dict[str, Any] = {}
        agree_count = 0
        for dim_id in specs:
            v1 = p1_ver[dim_id]["value"]
            v2 = p2_ver[dim_id]["value"]
            if v1 == v2:
                agree_count += 1
                consensus[dim_id] = v1
            else:
                consensus[dim_id] = "unknown"

        return {
            "blindId": bid,
            "article": article,
            "model": model,
            "reasoningEffort": args.reasoning_effort,
            "pass1": p1_ver,
            "pass2": p2_ver,
            "pass1Stats": p1_stats,
            "pass2Stats": p2_stats,
            "usage": {"pass1": u1, "pass2": u2},
            "agreementCount": agree_count,
            "totalDimensions": len(specs),
            "consensusDimensions": consensus,
        }

    done_count = len(done_ids)
    total_count = len(blind_rows)
    with open(args.out, "a", encoding="utf-8") as out_f:
        with ThreadPoolExecutor(max_workers=max(1, args.concurrency)) as pool:
            futs = {pool.submit(process_one, rec): rec["blindId"] for rec in todo}
            for fut in as_completed(futs):
                out_rec = fut.result()
                out_f.write(json.dumps(out_rec, ensure_ascii=False) + "\n")
                out_f.flush()
                done_count += 1
                p1s = out_rec["pass1Stats"]
                p2s = out_rec["pass2Stats"]
                print(
                    f"[{done_count:02d}/{total_count}] {out_rec['blindId']} ({out_rec['article']}): "
                    f"agree={out_rec['agreementCount']}/{out_rec['totalDimensions']}, "
                    f"p1_spans={p1s['verified_spans']}/{p1s['known']}, p2_spans={p2s['verified_spans']}/{p2s['known']}",
                    flush=True,
                )
    return 0


def cmd_evaluate(args: argparse.Namespace) -> int:
    prereg = json.loads(Path(args.prereg).read_text(encoding="utf-8"))
    prereg_by_blind = {c["blindId"]: c for c in prereg["cases"]}
    ext_rows = [json.loads(line) for line in Path(args.extractions).read_text(encoding="utf-8").splitlines() if line.strip()]
    ext_by_blind = {r["blindId"]: r for r in ext_rows}

    claims = []
    ordered_cases = []
    for c in prereg["cases"]:
        bid = c["blindId"]
        if bid not in ext_by_blind:
            continue
        ext = ext_by_blind[bid]
        claims.append({
            "claimId": bid,
            "kind": "precedent_constraint",
            "assertedConclusion": "none",
            "article": c["article"],
            "queryDate": c["decisionDate"],
            "dimensions": ext["consensusDimensions"],
        })
        ordered_cases.append((c, ext))

    proc = subprocess.run(
        [str(LEAN_BIN), "verify", "--stdin"],
        input=json.dumps({"claims": claims}),
        capture_output=True,
        text=True,
    )
    if proc.returncode not in (0, 2):
        print(f"ERROR: Lean verifier exited {proc.returncode}: {proc.stderr}", file=sys.stderr)
        return 1
    lean_out = json.loads(proc.stdout)
    lean_by_id = {r["claimId"]: r for r in lean_out["results"]}

    status_counts: Counter[str] = Counter()
    constrained_correct = 0
    constrained_total = 0
    total_dims = 0
    total_agree = 0
    total_known_p1 = 0
    total_verified_p1 = 0
    case_reports = []

    for c, ext in ordered_cases:
        bid = c["blindId"]
        lr = lean_by_id[bid]
        pstat = lr["precedentStatus"]
        status_counts[pstat] += 1
        total_dims += ext["totalDimensions"]
        total_agree += ext["agreementCount"]
        total_known_p1 += ext["pass1Stats"]["known"]
        total_verified_p1 += ext["pass1Stats"]["verified_spans"]

        aligned = None
        if pstat == "constrained_applicant":
            constrained_total += 1
            aligned = c["groundTruth"] == "violation"
            if aligned:
                constrained_correct += 1
        elif pstat == "constrained_state":
            constrained_total += 1
            aligned = c["groundTruth"] == "no_violation"
            if aligned:
                constrained_correct += 1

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
            "precedentStatus": pstat,
            "supportingApplicant": lr["supportingApplicant"],
            "supportingState": lr["supportingState"],
            "effectiveScrutiny": lr["effectiveScrutiny"],
            "alignedWhenConstrained": aligned,
        })

    summary = {
        "schemaVersion": "0.4.0-track1b-eval",
        "evaluatedCases": len(ordered_cases),
        "leakageAudit": prereg["leakageAudit"],
        "spanVerificationRatePass1": round(total_verified_p1 / total_known_p1, 4) if total_known_p1 else None,
        "dualPassExactAgreementRate": round(total_agree / total_dims, 4) if total_dims else None,
        "precedentStatusCounts": dict(status_counts),
        "constrainedTotal": constrained_total,
        "constrainedCorrect": constrained_correct,
        "constrainedPrecision": round(constrained_correct / constrained_total, 4) if constrained_total else None,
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
    p_prep.add_argument("--seed", type=int, default=20261213)

    p_ext = sub.add_parser("extract")
    p_ext.add_argument("--blind-in", required=True)
    p_ext.add_argument("--out", required=True)
    p_ext.add_argument("--api-key-file", required=True)
    p_ext.add_argument("--base-url", required=True)
    p_ext.add_argument("--model", required=True)
    p_ext.add_argument("--reasoning-effort", default=None)
    p_ext.add_argument("--no-stream", action="store_true")
    p_ext.add_argument("--max-cost", type=float, default=0.0)
    p_ext.add_argument("--cutoff-utc", default=None)
    p_ext.add_argument("--concurrency", type=int, default=6)
    p_ext.add_argument("--limit", type=int, default=0)
    p_ext.add_argument("--sleep", type=float, default=0.2)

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

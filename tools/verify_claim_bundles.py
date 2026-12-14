#!/usr/bin/env python3
"""Two-stage offline verifier and benchmark suite for ECHR Proof-Carrying Legal Claim Bundles
(`Echr.ClaimBundle`, `lake exe echr verify-bundle --stdin`, `schemas/claim_bundle.schema.json`).

Stage 1 (Offline Cryptographic, Source-Text Membership & Audited Theorem Check):
  - Requires pinned sources (`convention_eng`, `convention_fra`, `coe_art15_ukraine_2022_jj9325c`)
    to be present in `formalisation.json` (NO fallback!).
  - Verifies live local file SHA-256 against BOTH `formalisation.json` and `anchor.sourceSha256`.
  - Verifies `anchor.sourceVersion` matches the pinned retrieval date in `formalisation.json`.
  - Verifies `anchor.verbatimSpan` is an EXACT substring of the pinned local source file
    and `sha256(verbatimSpan) == anchor.spanSha256`.
  - Verifies every `(ruleModule, ruleTheorem)` in `Echr.ClaimBundle.registeredEchrRuleRefs`
    exists verbatim as a public `theorem` in its Lean module and that `results/axiom_audit.json`
    confirms the module is axiom-clean.

Stage 2 (Compiled Lean 4 Kernel Replay):
  - Feeds bundles to `lake exe echr verify-bundle --stdin` for fail-closed provenance
    checks (Unicode whitespace guard, non-empty `paragraphRefs`, 64-hex digests,
    authoritative theorem allowlist) and live kernel verdict replay across 5 ECHR claim kinds.

Scope note:
  Verbatim span membership certifies textual provenance only, NOT semantic legal support
  or ground-truth facts.

Usage:
  python3 tools/verify_claim_bundles.py          # write results/claim_bundles_eval.json
  python3 tools/verify_claim_bundles.py --check  # strict zero-drift CI verification
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
ECHR_BIN = REPO_ROOT / "lean" / ".lake" / "build" / "bin" / "echr"
FORMALISATION_PATH = REPO_ROOT / "formalisation.json"
AXIOM_AUDIT_PATH = REPO_ROOT / "results" / "axiom_audit.json"
SCALE_EVAL_PATH = REPO_ROOT / "results" / "scale_v3_4_eval.json"
RI_EVAL_PATH = REPO_ROOT / "results" / "reading_invariance_eval.json"
CLAIM_BUNDLE_LEAN = REPO_ROOT / "lean" / "Echr" / "ClaimBundle.lean"
OUT_PATH = REPO_ROOT / "results" / "claim_bundles_eval.json"

REQUIRED_SOURCE_IDS = (
    "convention_eng",
    "convention_fra",
    "coe_art15_ukraine_2022_jj9325c",
)

# Exact authentic verbatim substrings from pinned official texts
SPAN_ART35_EN = (
    "1. The Court may only deal with the matter after all domestic\n"
    "remedies have been exhausted, according to the generally\n"
    "recognised rules of international law, and within a period of four\n"
    "months from the date on which the final decision was taken."
)
SPAN_ART35_FR = (
    "1. La Cour ne peut être saisie qu’après l’épuisement des voies \n"
    "de recours internes, tel qu’il est entendu selon les principes de \n"
    "droit international généralement reconnus, et dans un délai de \n"
    "quatre mois à partir de la date de la décision interne définitive."
)
SPAN_ART15_2_EN = (
    "No derogation from Article 2, except in respect of\n"
    "deaths resulting from lawful acts of war, or from Articles 3, 4\n"
    "(paragraph 1) and 7 shall be made under this provision."
)
SPAN_UKR_ART15 = (
    "martial law on the entire territory of Ukraine and derogation measures from its obligation under the \n"
    "Convention for the Protection of Human Rights and Fundamental Freedoms."
)
SPAN_ART43_1_EN = (
    "Within a period of three months from the date of the judgment\n"
    "of the Chamber, any party to the case may, in exceptional cases,\n"
    "request that the case be referred to the Grand Chamber."
)
SPAN_ART44_1_EN = "The judgment of the Grand Chamber shall be final."
SPAN_ART10_1_EN = (
    "1. Everyone has the right to freedom of expression. This right\n"
    "shall include freedom to hold opinions and to receive and impart\n"
    "information and ideas without interference by public authority\n"
    "and regardless of frontiers."
)
SPAN_ART5_3_EN = (
    "3. Everyone arrested or detained in accordance with the\n"
    "provisions of paragraph 1 (c) of this Article shall be brought\n"
    "promptly before a judge or other officer authorised by law to\n"
    "exercise judicial power and shall be entitled to trial within a\n"
    "reasonable time or to release pending trial."
)


def sha256_str(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def index_source_sections(source_id: str, text: str) -> dict[tuple[str, ...], str]:
    """Deterministically index authentic pinned source texts into article/paragraph or note sections."""
    sections: dict[tuple[str, ...], str] = {}

    if source_id == "coe_art15_ukraine_2022_jj9325c":
        marker = "PERMANENT REPRESENTATION OF UKRAINE"
        idx = text.find(marker)
        if idx == -1:
            raise RuntimeError("Could not locate Ukraine Note Verbale section boundary in JJ9325C")
        sections[("note_verbale", "02.03.2022")] = text[:idx]
        sections[("note_verbale", "28.02.2022")] = text[idx:]
        return sections

    def split_numbered_paragraphs(art_num: str, block: str) -> None:
        sections[("art", art_num, "")] = block
        para_matches = list(re.finditer(r"(?m)^\x0c?(\d+)\.(?:\s+|$)", block))
        for i, m in enumerate(para_matches):
            pnum = m.group(1)
            start = m.start()
            end = para_matches[i + 1].start() if i + 1 < len(para_matches) else len(block)
            # Keep the first occurrence per paragraph number inside the article
            sections.setdefault(("art", art_num, pnum), block[start:end])

    if source_id == "convention_fra":
        proto_m = re.search(r"(?m)^#+\s*PROTOCOLE\b", text)
        main_txt = text[: proto_m.start()] if proto_m else text
        hdrs = list(re.finditer(r"(?m)^####\s+ARTICLE\s+(\d+)\s*$", main_txt))
        for i, m in enumerate(hdrs):
            anum = m.group(1)
            start = m.start()
            end = hdrs[i + 1].start() if i + 1 < len(hdrs) else len(main_txt)
            split_numbered_paragraphs(anum, main_txt[start:end])
        return sections

    if source_id == "convention_eng":
        proto_m = re.search(r"(?m)^\x0c?PROTOCOL\s*$", text)
        main_txt = text[: proto_m.start()] if proto_m else text
        # Extract two-column-interleaved Art. 12 paragraph cleanly so Art. 10 NEVER contains Art. 12 text!
        art12_pat = re.compile(
            r"Men and women of marriageable age have the right to marry and\s+"
            r"to found a family, according to the national laws governing the\s+"
            r"exercise of this right\.",
            re.S,
        )
        m12 = art12_pat.search(main_txt)
        if not m12:
            raise RuntimeError("Could not locate Art. 12 paragraph in convention_eng")
        sections[("art", "12", "")] = m12.group(0)
        sections[("art", "12", "1")] = m12.group(0)

        # Canonical English Convention article titles (handles two-column PDF extraction order cleanly)
        canonical_titles: list[tuple[str, str, str]] = [
            ("5", r"Right to liberty and security", r"(?m)^\x0c?ARTICLE\s+6\s*$"),
            ("10", r"Freedom of expression", r"(?m)^\x0c?ARTICLE\s+11\s*$"),
            ("11", r"Freedom of assembly and association", r"(?m)^\x0c?ARTICLE\s+13\s*$"),
            ("15", r"Derogation in time of emergency", r"(?m)^\x0c?ARTICLE\s+(?:16|19)\s*$"),
            ("35", r"Admissibility criteria", r"(?m)^\x0c?ARTICLE\s+36\s*$"),
            ("43", r"Referral to the Grand Chamber", r"(?m)^\x0c?ARTICLE\s+44\s*$"),
            ("44", r"Final judgments", r"(?m)^Just satisfaction\s*$"),
        ]
        for anum, start_pat, end_pat in canonical_titles:
            sm = re.search(start_pat, main_txt)
            if not sm:
                raise RuntimeError(f"Could not locate Art. {anum} ({start_pat}) in convention_eng")
            em = re.search(end_pat, main_txt[sm.start() :])
            end_pos = sm.start() + em.start() if em else len(main_txt)
            block = main_txt[sm.start() : end_pos]
            if anum == "10":
                block = art12_pat.sub("", block)
                block = re.sub(r"(?m)^Right to marry\s*$", "", block)
            if anum == "15":
                block = re.sub(r"(?m)^SECTION II\s*\nEUROPEAN COURT OF HUMAN RIGHTS\s*$", "", block)
            split_numbered_paragraphs(anum, block)
        return sections

    raise RuntimeError(f"No section indexer registered for pinned source '{source_id}'")


def parse_paragraph_ref(source_id: str, pref: str) -> tuple[str, ...] | None:
    s = pref.strip()
    if source_id in ("convention_eng", "convention_fra"):
        m = re.fullmatch(
            r"Art\.?\s*(\d+)(?:\s*§\s*(\d+)(?:-remand)?)?(?:\s*\((?:001-\d+,\s*\d{4}-\d{2}-\d{2}|swapped-ref)\))?",
            s,
        )
        if not m:
            return None
        anum = m.group(1)
        pnum = m.group(2) or ""
        return ("art", anum, pnum)
    if source_id == "coe_art15_ukraine_2022_jj9325c":
        m = re.fullmatch(r"Note\s+Verbale\s+(\d{2}\.\d{2}\.\d{4})", s)
        if not m:
            return None
        return ("note_verbale", m.group(1))
    return None


def load_pinned_sources() -> dict[str, dict[str, Any]]:
    if not FORMALISATION_PATH.exists():
        raise RuntimeError(f"Missing required {FORMALISATION_PATH}")
    f = json.loads(FORMALISATION_PATH.read_text(encoding="utf-8"))
    by_id = {s["id"]: s for s in f.get("sources", []) if "id" in s}
    loaded: dict[str, dict[str, Any]] = {}
    for sid in REQUIRED_SOURCE_IDS:
        if sid not in by_id:
            raise RuntimeError(f"Required pinned source '{sid}' missing from formalisation.json")
        entry = by_id[sid]
        lf = entry.get("localFile")
        if not lf:
            raise RuntimeError(f"Pinned source '{sid}' missing localFile in formalisation.json")
        full_path = REPO_ROOT / lf
        if not full_path.exists():
            raise RuntimeError(f"Pinned source file missing on disk: {full_path}")
        live_sha = sha256_file(full_path)
        if live_sha != entry.get("sha256"):
            raise RuntimeError(
                f"SHA-256 mismatch for pinned source '{sid}': formalisation.json={entry.get('sha256')} vs live={live_sha}"
            )
        txt = full_path.read_text(encoding="utf-8")
        loaded[sid] = {
            "id": sid,
            "version": entry["retrieved"],
            "sha256": live_sha,
            "text": txt,
            "sections": index_source_sections(sid, txt),
        }
    return loaded


def load_verified_theorems() -> set[tuple[str, str]]:
    """Verify every Lean module in axiom_audit.json is clean, extract all real public
    theorem declarations using audit_axioms.extract_module_theorems (comment-stripped!),
    AND verify every pair listed in `Echr.ClaimBundle.registeredEchrRuleRefs` is an
    actual audited theorem."""
    sys.path.insert(0, str(REPO_ROOT / "tools"))
    import audit_axioms as aa  # type: ignore

    audit = json.loads(AXIOM_AUDIT_PATH.read_text(encoding="utf-8"))
    if not audit.get("allClean"):
        raise RuntimeError("results/axiom_audit.json reports allClean=false")
    clean_modules = {m["module"] for m in audit["modules"] if m.get("cleanAxioms") and m.get("zeroSorry")}

    verified: set[tuple[str, str]] = set()
    lean_root = REPO_ROOT / "lean"
    for p in sorted((lean_root / "Echr").rglob("*.lean")):
        rel = p.relative_to(lean_root).with_suffix("")
        mod_name = ".".join(rel.parts)
        if mod_name not in clean_modules:
            continue
        _m, thms, _hits = aa.extract_module_theorems(p)
        for t in thms:
            verified.add((mod_name, t["name"]))

    # Cross-check Lean's own registeredEchrRuleRefs allowlist (comment-stripped!) against actual audited theorems
    cb_txt = aa.strip_lean_comments(CLAIM_BUNDLE_LEAN.read_text(encoding="utf-8"))
    reg_m = re.search(r"def\s+registeredEchrRuleRefs\s*:.*?\[\s*(.*?)\s*\]", cb_txt, flags=re.S)
    if not reg_m:
        raise RuntimeError("Could not parse registeredEchrRuleRefs from Echr/ClaimBundle.lean")
    reg_triples = re.findall(r'\(\s*\.[A-Za-z0-9_]+\s*,\s*"([^"]+)"\s*,\s*"([^"]+)"\s*\)', reg_m.group(1))
    if not reg_triples:
        raise RuntimeError("Empty registeredEchrRuleRefs in Echr/ClaimBundle.lean")
    for mod, thm in reg_triples:
        if (mod, thm) not in verified:
            raise RuntimeError(
                f"registeredEchrRuleRefs contains unverified/non-existent theorem ({mod}, {thm})"
            )
    return verified


def mk_anchor(
    sources: dict[str, dict[str, str]],
    source_id: str,
    provision_or_hudoc_ref: str,
    paragraph_refs: list[str],
    span: str,
) -> dict[str, Any]:
    src = sources[source_id]
    if span not in src["text"]:
        raise RuntimeError(f"Span not found verbatim in source '{source_id}': {span[:80]!r}")
    return {
        "sourceId": source_id,
        "sourceVersion": src["version"],
        "sourceSha256": src["sha256"],
        "provisionOrHudocRef": provision_or_hudoc_ref,
        "paragraphRefs": paragraph_refs,
        "verbatimSpan": span,
        "spanSha256": sha256_str(span),
    }


def run_verify_single(claim: dict[str, Any]) -> str:
    proc = subprocess.run(
        [str(ECHR_BIN), "verify", "--stdin"],
        input=json.dumps({"claims": [claim]}, ensure_ascii=False),
        text=True,
        capture_output=True,
        check=False,
    )
    if not proc.stdout.strip():
        raise RuntimeError(f"echr verify failed: {proc.stderr[:300]}")
    out = json.loads(proc.stdout)
    r = out["results"][0]
    return f"{r['entailment']}:{r['underlyingStatus']}"


def run_verify_batch_derive(claims: list[dict[str, Any]]) -> list[str]:
    proc = subprocess.run(
        [str(ECHR_BIN), "verify", "--stdin"],
        input=json.dumps({"claims": claims}, ensure_ascii=False),
        text=True,
        capture_output=True,
        check=False,
    )
    if not proc.stdout.strip():
        raise RuntimeError(f"echr verify batch failed: {proc.stderr[:300]}")
    out = json.loads(proc.stdout)
    return [f"{r['entailment']}:{r['underlyingStatus']}" for r in out["results"]]


def build_real_bundles(sources: dict[str, dict[str, str]]) -> list[dict[str, Any]]:
    bundles: list[dict[str, Any]] = []

    # 1. art35_timelimit (30 real bundles anchored in ECHR Art. 35 § 1 EN + FR)
    a35_en = mk_anchor(sources, "convention_eng", "Art.35", ["Art. 35 § 1"], SPAN_ART35_EN)
    a35_fr = mk_anchor(sources, "convention_fra", "Art.35", ["Art. 35 § 1"], SPAN_ART35_FR)
    art35_specs = [
        # Pre-Protocol 15 (6-month regime: final decision before 2022-02-01)
        ("2021-01-10", "2021-06-15", "no", "yes", "compliant"),
        ("2021-01-10", "2021-07-10", "no", "yes", "compliant"),
        ("2021-01-10", "2021-07-11", "no", "yes", "violation"),
        ("2021-06-01", "2021-11-30", "no", "yes", "compliant"),
        ("2021-06-01", "2021-12-01", "no", "yes", "compliant"),
        ("2021-06-01", "2021-12-02", "no", "yes", "violation"),
        ("2022-01-31", "2022-07-31", "no", "yes", "compliant"),
        ("2022-01-31", "2022-08-01", "no", "yes", "violation"),
        ("2020-03-15", "2020-09-10", "no", "yes", "compliant"),
        ("2020-03-15", "2020-10-01", "no", "yes", "violation"),
        ("2019-05-01", "2019-10-31", "no", "yes", "compliant"),
        ("2019-05-01", "2019-11-02", "no", "yes", "violation"),
        ("2021-08-15", "2022-02-15", "no", "yes", "compliant"),
        ("2021-08-15", "2022-02-16", "no", "yes", "violation"),
        ("2021-09-01", "2021-12-01", "no", "no", "violation"),
        # Post-Protocol 15 (4-month regime: final decision on/after 2022-02-01)
        ("2022-02-01", "2022-06-01", "no", "yes", "compliant"),
        ("2022-02-01", "2022-06-02", "no", "yes", "violation"),
        ("2023-01-10", "2023-05-10", "no", "yes", "compliant"),
        ("2023-01-10", "2023-05-11", "no", "yes", "violation"),
        ("2024-01-10", "2024-05-10", "no", "yes", "compliant"),
        ("2024-01-10", "2024-05-11", "no", "yes", "violation"),
        ("2024-01-10", "2024-07-08", "no", "yes", "compliant"),
        ("2024-03-01", "2024-07-01", "no", "yes", "compliant"),
        ("2024-03-01", "2024-07-02", "no", "yes", "violation"),
        ("2025-02-15", "2025-06-15", "no", "yes", "compliant"),
        ("2025-02-15", "2025-06-16", "no", "yes", "violation"),
        ("2025-05-01", "2025-08-31", "no", "yes", "compliant"),
        ("2025-05-01", "2025-09-02", "no", "yes", "violation"),
        ("2024-06-01", "2024-09-01", "no", "no", "violation"),
        ("2023-04-01", "2024-01-01", "yes", "yes", "compliant"),
    ]
    art35_claims = [
        {
            "claimId": f"ECHR-A35-{i:03d}",
            "kind": "art35_timelimit",
            "assertedConclusion": concl,
            "finalDecisionTakenDate": fdt,
            "timeLimitStartDate": fdt,
            "applicationDate": adt,
            "continuingSituation": cont,
            "rule47Complete": r47,
        }
        for i, (fdt, adt, cont, r47, concl) in enumerate(art35_specs, 1)
    ]
    art35_derived = run_verify_batch_derive(art35_claims)
    for i, (cl, drv) in enumerate(zip(art35_claims, art35_derived), 1):
        post_p15 = cl["finalDecisionTakenDate"] >= "2022-02-01"
        bundles.append(
            {
                "schemaVersion": "1.0.0",
                "bundleId": f"ECHR-A35-{i:03d}",
                "claimKind": "art35_timelimit",
                "ruleModule": "Echr.Reasoning.AdmissibilityDefeasible",
                "ruleTheorem": "regimeMonths_post_p15_is_four" if post_p15 else "regimeMonths_pre_p15_is_six",
                "counterRuleOrAuthorityNote": "Protocol No. 15 Art. 4 & Art. 8 § 3 transitional cutoff (2022-02-01) and Rule 47 completeness",
                "anchors": [a35_en, a35_fr],
                "premises": cl,
                "assertedVerdict": drv,
            }
        )

    # 2. art15_derogation (30 real bundles anchored in ECHR Art. 15 § 2 + CoE Ukraine 2022 notification)
    a15_en = mk_anchor(sources, "convention_eng", "Art.15", ["Art. 15 § 2"], SPAN_ART15_2_EN)
    a15_ukr = mk_anchor(sources, "coe_art15_ukraine_2022_jj9325c", "JJ9325C", ["Note Verbale 28.02.2022"], SPAN_UKR_ART15)
    art15_specs = [
        # Non-derogable core rights (Art. 2, Art. 3, Art. 4§1, Art. 7)
        ("art2", "yes", "yes", "no", "yes", "prompt", "no", "compliant"),
        ("art3", "yes", "yes", "no", "yes", "prompt", "no", "compliant"),
        ("art3", "yes", "yes", "no", "yes", "prompt", "no", "violation"),
        ("art4_1", "yes", "yes", "no", "yes", "prompt", "no", "compliant"),
        ("art4_1", "yes", "yes", "no", "yes", "prompt", "no", "violation"),
        ("art7", "yes", "yes", "no", "yes", "prompt", "no", "compliant"),
        ("art7", "yes", "yes", "no", "yes", "prompt", "no", "violation"),
        ("art2", "yes", "yes", "no", "yes", "prompt", "yes", "violation"),
        ("art3", "no", "yes", "no", "yes", "prompt", "no", "violation"),
        ("art4_1", "yes", "no", "no", "yes", "prompt", "no", "violation"),
        # Derogable rights (Art. 4§2, Art. 5, Art. 6, Art. 8, Art. 9, Art. 10, Art. 11)
        ("art4_2", "yes", "yes", "no", "yes", "prompt", "no", "compliant"),
        ("art5", "yes", "yes", "no", "yes", "prompt", "no", "compliant"),
        ("art5", "no", "yes", "no", "yes", "prompt", "no", "violation"),
        ("art5", "yes", "no", "no", "yes", "prompt", "no", "violation"),
        ("art5", "yes", "yes", "yes", "yes", "prompt", "no", "violation"),
        ("art5", "yes", "yes", "no", "no", "prompt", "no", "violation"),
        ("art5", "yes", "yes", "no", "yes", "none", "no", "violation"),
        ("art6", "yes", "yes", "no", "yes", "prompt", "no", "compliant"),
        ("art6", "no", "yes", "no", "yes", "prompt", "no", "violation"),
        ("art8", "yes", "yes", "no", "yes", "prompt", "no", "compliant"),
        ("art8", "yes", "no", "no", "yes", "prompt", "no", "violation"),
        ("art8", "yes", "yes", "no", "yes", "shortExcusedDelay", "no", "compliant"),
        ("art9", "yes", "yes", "no", "yes", "prompt", "no", "compliant"),
        ("art9", "no", "yes", "no", "yes", "prompt", "no", "violation"),
        ("art10", "yes", "yes", "no", "yes", "prompt", "no", "compliant"),
        ("art10", "yes", "no", "no", "yes", "prompt", "no", "violation"),
        ("art10", "yes", "yes", "yes", "yes", "prompt", "no", "violation"),
        ("art11", "yes", "yes", "no", "yes", "prompt", "no", "compliant"),
        ("art11", "yes", "no", "no", "yes", "prompt", "no", "violation"),
        ("art11", "yes", "yes", "no", "no", "prompt", "no", "violation"),
    ]
    art15_claims = [
        {
            "claimId": f"ECHR-A15-{i:03d}",
            "kind": "art15_derogation",
            "assertedConclusion": concl,
            "targetRight": rt,
            "involvesDeathPenalty": dp,
            "publicEmergency": em,
            "strictlyRequired": sr,
            "unjustifiablyDiscriminatory": disc,
            "consistentWithOtherIntlLaw": intl,
            "noticeStatus": notice,
        }
        for i, (rt, em, sr, disc, intl, notice, dp, concl) in enumerate(art15_specs, 1)
    ]
    art15_derived = run_verify_batch_derive(art15_claims)
    for i, (cl, drv) in enumerate(zip(art15_claims, art15_derived), 1):
        thm = (
            "art4_1_vs_art4_2_derogability_distinction"
            if cl["targetRight"] in ("art4_1", "art4_2")
            else "art15_strictly_non_derogable_always_violates"
        )
        bundles.append(
            {
                "schemaVersion": "1.0.0",
                "bundleId": f"ECHR-A15-{i:03d}",
                "claimKind": "art15_derogation",
                "ruleModule": "Echr.Reasoning.DerogationAbuseDefeasible",
                "ruleTheorem": thm,
                "counterRuleOrAuthorityNote": "ECHR Art. 15 § 2 non-derogable core (Arts. 2, 3, 4 § 1, 7) and Art. 15 § 3 CoE notification duty",
                "anchors": [a15_en, a15_ukr],
                "premises": cl,
                "assertedVerdict": drv,
            }
        )

    # 3. precedent_authority (30 real bundles anchored in ECHR Arts. 43 § 1 & 44 § 1)
    a43_en = mk_anchor(sources, "convention_eng", "Art.43", ["Art. 43 § 1"], SPAN_ART43_1_EN)
    a44_en = mk_anchor(sources, "convention_eng", "Art.44", ["Art. 44 § 1"], SPAN_ART44_1_EN)
    auth_specs = [
        # (chForm, chKind, chDate, bsForm, bsKind, bsDate, sameApp, proc, within3m, concl)
        ("GC", "judgment", "2008-11-27", "CH", "judgment", "2007-04-26", "yes", "art43_referral", "yes", "compliant"),
        ("GC", "judgment", "2008-11-27", "CH", "judgment", "2007-04-26", "yes", "art43_referral", "no", "violation"),
        ("GC", "judgment", "2019-05-29", "CH", "judgment", "2014-05-22", "yes", "art46_4_infringement", "no", "violation"),
        ("GC", "judgment", "2022-07-11", "CH", "judgment", "2019-12-10", "yes", "art46_4_infringement", "no", "violation"),
        ("CH", "judgment", "2020-01-01", "GC", "judgment", "2010-01-01", "no", "none", "no", "violation"),
        ("CM", "judgment", "2020-01-01", "CH", "judgment", "2010-01-01", "no", "none", "no", "violation"),
        ("CM", "judgment", "2020-01-01", "GC", "judgment", "2010-01-01", "no", "none", "no", "violation"),
        ("AO", "advisory_opinion_text", "2022-04-08", "GC", "judgment", "2015-01-01", "no", "none", "no", "violation"),
        ("AO", "advisory_opinion_text", "2022-04-08", "CH", "judgment", "2015-01-01", "no", "none", "no", "violation"),
        ("GC", "judgment", "2015-01-01", "AO", "advisory_opinion_text", "2022-04-08", "no", "none", "no", "compliant"),
        ("CH", "judgment", "2015-01-01", "AO", "advisory_opinion_text", "2022-04-08", "no", "none", "no", "compliant"),
        ("COMM", "decision", "1995-05-01", "PL_COURT", "judgment", "1976-12-07", "no", "none", "no", "violation"),
        ("COMM", "decision", "1995-05-01", "CH", "judgment", "1992-01-01", "no", "none", "no", "violation"),
        ("GC", "judgment", "2015-10-15", "GC", "judgment", "2015-06-16", "no", "none", "no", "compliant"),
        ("GC", "judgment", "2010-01-01", "PL_COURT", "judgment", "1976-12-07", "no", "none", "no", "compliant"),
        ("PL_COURT", "judgment", "1985-01-01", "CH", "judgment", "1980-01-01", "no", "none", "no", "compliant"),
        ("CH", "judgment", "2020-05-01", "CH", "judgment", "2015-05-01", "no", "none", "no", "compliant"),
        ("CH", "judgment", "2020-05-01", "CH", "judgment", "2015-05-01", "yes", "art43_referral", "yes", "violation"),
        ("CH", "judgment", "2020-05-01", "CM", "judgment", "2018-05-01", "no", "none", "no", "compliant"),
        ("CH", "judgment", "2020-05-01", "COMM", "decision", "1995-05-01", "no", "none", "no", "compliant"),
        ("GC", "judgment", "1990-01-01", "CH", "judgment", "1985-01-01", "no", "none", "no", "violation"),
        ("PL_COURT", "judgment", "2005-01-01", "CH", "judgment", "2000-01-01", "no", "none", "no", "violation"),
        ("COMM", "decision", "2005-01-01", "CH", "judgment", "2000-01-01", "no", "none", "no", "violation"),
        ("AO", "advisory_opinion_text", "2015-01-01", "CH", "judgment", "2010-01-01", "no", "none", "no", "violation"),
        ("GC", "judgment", "2012-01-01", "CH", "judgment", "2010-01-01", "yes", "art41_just_satisfaction", "no", "violation"),
        ("GC", "judgment", "2012-01-01", "CH", "judgment", "2010-01-01", "yes", "revision_or_interpretation", "no", "violation"),
        ("GC", "judgment", "2012-01-01", "CH", "decision", "2010-01-01", "yes", "admissibility_vs_merits", "no", "violation"),
        ("GC", "judgment", "2016-07-05", "CH", "judgment", "2014-12-16", "yes", "art43_referral", "yes", "compliant"),
        ("GC", "judgment", "2015-04-23", "CH", "judgment", "2013-07-11", "yes", "art43_referral", "yes", "compliant"),
        ("GC", "judgment", "2004-12-17", "CH", "judgment", "2003-06-10", "yes", "art43_referral", "yes", "compliant"),
    ]
    auth_claims = []
    for i, (cf, ck, cd, bf, bk, bd, sa, pr, w3, concl) in enumerate(auth_specs, 1):
        cl_d: dict[str, Any] = {
            "claimId": f"ECHR-AUTH-{i:03d}",
            "kind": "precedent_authority",
            "assertedConclusion": concl,
            "challengerFormation": cf,
            "challengerDocKind": ck,
            "challengerDate": cd,
            "baselineFormation": bf,
            "baselineDocKind": bk,
            "baselineDate": bd,
            "sameApplication": sa,
        }
        if pr != "none":
            cl_d["sameApplicationProceeding"] = pr
            cl_d["art43ReferralWithin3Months"] = w3
        auth_claims.append(cl_d)
    auth_derived = run_verify_batch_derive(auth_claims)
    for i, (cl, drv) in enumerate(zip(auth_claims, auth_derived), 1):
        if cl["challengerFormation"] == "AO" or cl["baselineFormation"] == "AO":
            thm = "advisory_opinion_never_legally_binding_override"
        elif cl["challengerFormation"] == "CM":
            thm = "committee_never_supersedes_any_precedent"
        elif cl["challengerFormation"] == "CH" and cl["baselineFormation"] == "CH":
            thm = "chamber_split_never_auto_resolves"
        else:
            thm = "chamber_never_supersedes_supreme_court"
        bundles.append(
            {
                "schemaVersion": "1.0.0",
                "bundleId": f"ECHR-AUTH-{i:03d}",
                "claimKind": "precedent_authority",
                "ruleModule": "Echr.Core.Authority",
                "ruleTheorem": thm,
                "counterRuleOrAuthorityNote": "ECHR Arts. 28, 30, 43, 44, 46 § 4, P16 Art. 5 & Protocol 11 era chronology",
                "anchors": [a43_en, a44_en],
                "premises": cl,
                "assertedVerdict": drv,
            }
        )

    # 4. precedent_constraint (35 real blind HUDOC cases from scale_v3_4_eval.json)
    scale = json.loads(SCALE_EVAL_PATH.read_text(encoding="utf-8"))
    a10_en = mk_anchor(sources, "convention_eng", "Art.10", ["Art. 10 § 1"], SPAN_ART10_1_EN)
    a53_en = mk_anchor(sources, "convention_eng", "Art.5§3", ["Art. 5 § 3"], SPAN_ART5_3_EN)

    # Pick 20 Art.10 + 15 Art.5§3-remand covering constrained_applicant, constrained_state, unconstrained
    chosen_pc: list[dict[str, Any]] = []
    for art, want_n in (("Art.10", 20), ("Art.5§3-remand", 15)):
        by_st: dict[str, list[dict[str, Any]]] = {}
        for c in scale["cases"]:
            if c["article"] == art:
                by_st.setdefault(c["modeA_status"], []).append(c)
        picked: list[dict[str, Any]] = []
        for st in ("constrained_applicant", "constrained_state", "chapman_tension", "unconstrained"):
            picked.extend(by_st.get(st, [])[:8])
        if len(picked) < want_n:
            seen_ids = {x["blindId"] for x in picked}
            for c in scale["cases"]:
                if c["article"] == art and c["blindId"] not in seen_ids:
                    picked.append(c)
                    seen_ids.add(c["blindId"])
                    if len(picked) >= want_n:
                        break
        chosen_pc.extend(picked[:want_n])
    assert len(chosen_pc) == 35

    pc_claims = [
        {
            "claimId": f"ECHR-PC-{i:03d}",
            "kind": "precedent_constraint",
            "assertedConclusion": "violation" if c["groundTruth"] == "violation" else "compliant",
            "article": c["article"],
            "queryDate": c["decisionDate"],
            "dimensions": c["consensusDimensions"],
        }
        for i, c in enumerate(chosen_pc, 1)
    ]
    pc_derived = run_verify_batch_derive(pc_claims)
    for i, (c, cl, drv) in enumerate(zip(chosen_pc, pc_claims, pc_derived), 1):
        base_anchor = copy.deepcopy(a10_en if c["article"] == "Art.10" else a53_en)
        base_anchor["paragraphRefs"] = [
            f"{c['article']} ({c['hudocItemId']}, {c['decisionDate']})"
        ]
        bundles.append(
            {
                "schemaVersion": "1.0.0",
                "bundleId": f"ECHR-PC-{i:03d}",
                "claimKind": "precedent_constraint",
                "ruleModule": "Echr.Core.Precedent",
                "ruleTheorem": "evalAt_temporal_no_future_leakage_case",
                "counterRuleOrAuthorityNote": f"Strict < t chronological cutoff ({c['decisionDate']}) + Chapman § 70 open-texture preservation",
                "anchors": [base_anchor],
                "premises": cl,
                "assertedVerdict": drv,
            }
        )

    # 5. reading_invariant_precedent (35 real blind HUDOC cases replayed through ReadingInvariance)
    # Run Lean reading-invariance directly on 35 diverse cases
    ri_cases = [c for c in scale["cases"] if c["article"] == "Art.10"][:20] + [
        c for c in scale["cases"] if c["article"] == "Art.5§3-remand"
    ][:15]
    ri_queries = [
        {
            "kind": "reading_invariant_precedent",
            "queryId": f"ECHR-RI-{i:03d}",
            "article": c["article"],
            "queryDate": c["decisionDate"],
            "dimensions": c["consensusDimensions"],
            "includeSeeds": True,
            "expandSeeds": True,
            "computeCounterfactuals": False,
        }
        for i, c in enumerate(ri_cases, 1)
    ]
    proc_ri = subprocess.run(
        [str(ECHR_BIN), "reading-invariance", "--stdin"],
        input=json.dumps({"batch": ri_queries}, ensure_ascii=False),
        text=True,
        capture_output=True,
        check=True,
    )
    ri_results = json.loads(proc_ri.stdout)["results"]
    for i, (c, q, r) in enumerate(zip(ri_cases, ri_queries, ri_results), 1):
        base_anchor = copy.deepcopy(a10_en if c["article"] == "Art.10" else a53_en)
        base_anchor["paragraphRefs"] = [
            f"{c['article']} ({c['hudocItemId']}, {c['decisionDate']})"
        ]
        st = r["invariantStatus"]
        thm = "readingInvariant_sensitive_separates" if st == "reading_sensitive" else "readingInvariant_soundness"
        bundles.append(
            {
                "schemaVersion": "1.0.0",
                "bundleId": f"ECHR-RI-{i:03d}",
                "claimKind": "reading_invariant_precedent",
                "ruleModule": "Echr.Core.ReadingInvariance",
                "ruleTheorem": thm,
                "counterRuleOrAuthorityNote": f"Universal reading invariance over canonical product space ∏ R(p) with strict < t ({c['decisionDate']})",
                "anchors": [base_anchor],
                "premises": q,
                "assertedVerdict": st,
            }
        )

    assert len(bundles) == 160, f"Expected 160 real ECHR bundles, got {len(bundles)}"
    return bundles


def verify_offline_provenance(
    bundle: dict[str, Any],
    sources: dict[str, dict[str, str]],
    verified_theorems: set[tuple[str, str]],
) -> str | None:
    rmod = bundle.get("ruleModule")
    rthm = bundle.get("ruleTheorem")
    if not isinstance(rmod, str) or not isinstance(rthm, str):
        return "missing_rule_ref"
    if (rmod, rthm) not in verified_theorems:
        return "unverified_rule_theorem"
    anchors = bundle.get("anchors")
    if not isinstance(anchors, list) or not anchors:
        return "empty_anchors"
    for i, a in enumerate(anchors):
        if not isinstance(a, dict):
            return f"anchor_{i}_not_object"
        sid = a.get("sourceId")
        sver = a.get("sourceVersion")
        ssha = a.get("sourceSha256")
        prefs = a.get("paragraphRefs")
        span = a.get("verbatimSpan")
        sp_sha = a.get("spanSha256")
        if not isinstance(prefs, list) or not prefs or any(not isinstance(x, str) or not x.strip() for x in prefs):
            return f"anchor_{i}_empty_paragraph_refs"
        if not isinstance(span, str) or not span.strip():
            return f"anchor_{i}_empty_span"
        if sha256_str(span) != sp_sha:
            return f"anchor_{i}_span_sha256_mismatch"
        if sid not in sources:
            return f"anchor_{i}_unknown_source_id"
        src = sources[sid]
        if src["version"] != sver:
            return f"anchor_{i}_source_version_mismatch"
        if src["sha256"] != ssha:
            return f"anchor_{i}_pinned_source_sha256_mismatch"
        if span not in src["text"]:
            return f"anchor_{i}_span_not_in_source_text"
        sections = src.get("sections", {})
        for pref in prefs:
            sec_key = parse_paragraph_ref(sid, pref)
            if sec_key is None:
                return f"anchor_{i}_unrecognized_paragraph_ref"
            sec_txt = sections.get(sec_key)
            if sec_txt is None:
                return f"anchor_{i}_unknown_paragraph_ref_section"
            if span not in sec_txt:
                return f"anchor_{i}_span_outside_claimed_paragraph_ref"
    return None


def run_lean_verify_batch(bundles: list[dict[str, Any]]) -> dict[str, Any]:
    proc = subprocess.run(
        [str(ECHR_BIN), "verify-bundle", "--stdin"],
        input=json.dumps({"batch": bundles}, ensure_ascii=False),
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0 or not proc.stdout.strip():
        raise RuntimeError(f"Lean verify-bundle failed (rc={proc.returncode}): {proc.stderr[:400]}")
    return json.loads(proc.stdout)


def build_corrupted_bundles(real_bundles: list[dict[str, Any]]) -> list[tuple[str, dict[str, Any]]]:
    """Generate 550 deliberately corrupted bundles balanced evenly across ALL 5 ECHR claim kinds
    (10 base bundles per kind * 5 kinds * 11 adversarial corruption families = 550)."""
    by_kind: dict[str, list[dict[str, Any]]] = {}
    for b in real_bundles:
        by_kind.setdefault(b["claimKind"], []).append(b)
    bases: list[dict[str, Any]] = []
    for k in sorted(by_kind.keys()):
        bases.extend(by_kind[k][:10])
    assert len(bases) == 50, f"Expected 50 balanced bases (10 per kind), got {len(bases)}"

    def flip_verdict(v: str) -> str:
        if v == "invariant_applicant":
            return "invariant_state"
        if v in ("invariant_state", "invariant_unconstrained", "invariant_chapman_tension", "reading_sensitive"):
            return "invariant_applicant"
        if v.startswith("consistent_with_model:"):
            return "contradicted:viol"
        return "consistent_with_model:sat"

    corrupted: list[tuple[str, dict[str, Any]]] = []
    for b in bases:
        # 1. Fabricated verbatimSpan WITH recomputed valid spanSha256 (tests true source substring check!)
        c1 = copy.deepcopy(b)
        fake = "Fabricated Convention clause not present in authentic ECHR text."
        c1["anchors"][0]["verbatimSpan"] = fake
        c1["anchors"][0]["spanSha256"] = sha256_str(fake)
        corrupted.append(("fabricated_span_with_valid_digest", c1))

        # 2. Tampered sourceVersion against formalisation.json
        c2 = copy.deepcopy(b)
        c2["anchors"][0]["sourceVersion"] = "1999-01-01"
        corrupted.append(("tampered_source_version", c2))

        # 3. Unregistered / fabricated ruleTheorem (rejected by BOTH Lean kernel allowlist & Stage 1!)
        c3 = copy.deepcopy(b)
        c3["ruleTheorem"] = "fabricated_nonexistent_echr_theorem"
        corrupted.append(("unregistered_rule_theorem", c3))

        # 4. Unicode NBSP/ZWSP-only verbatimSpan (rejected by BOTH Lean Unicode guard & Stage 1!)
        c4 = copy.deepcopy(b)
        nbsp = "\u00a0\u200b\u00a0"
        c4["anchors"][0]["verbatimSpan"] = nbsp
        c4["anchors"][0]["spanSha256"] = sha256_str(nbsp)
        corrupted.append(("unicode_nbsp_blank_span", c4))

        # 5. Empty paragraphRefs array (rejected by BOTH Lean kernel & Stage 1!)
        c5 = copy.deepcopy(b)
        c5["anchors"][0]["paragraphRefs"] = []
        corrupted.append(("empty_paragraph_refs", c5))

        # 6. Tampered pinned sourceSha256 (wrong 64-hex digest)
        c6 = copy.deepcopy(b)
        orig = c6["anchors"][0]["sourceSha256"]
        c6["anchors"][0]["sourceSha256"] = ("0" if orig[0] != "0" else "1") + orig[1:]
        corrupted.append(("tampered_pinned_source_sha256", c6))

        # 7. Malformed 63-hex sourceSha256 (rejected directly by Lean kernel)
        c7 = copy.deepcopy(b)
        c7["anchors"][0]["sourceSha256"] = c7["anchors"][0]["sourceSha256"][:63]
        corrupted.append(("malformed_63hex_source_sha256", c7))

        # 8. Empty anchors array (rejected directly by Lean kernel)
        c8 = copy.deepcopy(b)
        c8["anchors"] = []
        corrupted.append(("empty_anchors", c8))

        # 9. Swapped/contradicted assertedVerdict (rejected directly by Lean kernel)
        c9 = copy.deepcopy(b)
        c9["assertedVerdict"] = flip_verdict(c9["assertedVerdict"])
        corrupted.append(("swapped_asserted_verdict", c9))

        # 10. Unknown top-level JSON field (rejected directly by Lean kernel)
        c10 = copy.deepcopy(b)
        c10["rogueUncheckedField"] = True
        corrupted.append(("unknown_top_level_field", c10))

        # 11. Valid verbatimSpan + valid spanSha256 paired with a WRONG article/paragraphRef in the same file
        #     (passes global substring check, MUST be rejected by Stage 1 paragraph-location lock!)
        c11 = copy.deepcopy(b)
        orig_pref = c11["anchors"][0]["paragraphRefs"][0]
        if orig_pref.startswith("Art. 35 § 1"):
            swapped_pref = "Art. 35 § 2"
        elif orig_pref.startswith("Art. 15 § 2"):
            swapped_pref = "Art. 15 § 1"
        elif orig_pref.startswith("Art. 43 § 1"):
            swapped_pref = "Art. 43 § 2"
        elif orig_pref.startswith("Art.10"):
            swapped_pref = orig_pref.replace("Art.10", "Art. 11 § 1", 1)
        elif orig_pref.startswith("Art.5§3"):
            swapped_pref = orig_pref.replace("Art.5§3", "Art. 5 § 2", 1)
        else:
            swapped_pref = "Art. 44 § 2"
        c11["anchors"][0]["paragraphRefs"] = [swapped_pref]
        corrupted.append(("wrong_paragraph_ref_for_valid_span", c11))

    assert len(corrupted) == 550
    return corrupted


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Strict zero-drift CI verification mode.")
    args = parser.parse_args()

    if not ECHR_BIN.exists():
        print(f"ERROR: Missing compiled Lean binary at {ECHR_BIN}", file=sys.stderr)
        return 1

    sources = load_pinned_sources()
    verified_theorems = load_verified_theorems()
    real_bundles = build_real_bundles(sources)

    # Verify all 160 real bundles through Stage 1 + Stage 2
    stage1_failures = []
    for b in real_bundles:
        err = verify_offline_provenance(b, sources, verified_theorems)
        if err is not None:
            stage1_failures.append((b["bundleId"], err))
    if stage1_failures:
        print(f"ERROR: Real bundles failed Stage 1 provenance check: {stage1_failures[:5]}", file=sys.stderr)
        return 1

    real_lean = run_lean_verify_batch(real_bundles)
    if real_lean["verified"] != len(real_bundles):
        bad = [r for r in real_lean["results"] if r["status"] != "verified"]
        print(f"ERROR: Real bundles failed Lean verification: {bad[:5]}", file=sys.stderr)
        return 1

    # Verify 5 extra Lean kernel guardrails:
    # 1) precedent_constraint premises.kind mismatch
    # 2) precedent_constraint extraCases missing hudocItemId
    # 3) reading_invariant_precedent premises.kind mismatch
    # 4) cross-kind ruleTheorem mismatch (art35 citing readingInvariant_soundness)
    # 5) intra-kind P15 regime theorem mismatch (pre-2022 Art. 35 citing 4-month post-P15 theorem)
    sample_pc = next(b for b in real_bundles if b["claimKind"] == "precedent_constraint")
    sample_ri = next(b for b in real_bundles if b["claimKind"] == "reading_invariant_precedent")
    sample_a35_pre = next(
        b for b in real_bundles if b["claimKind"] == "art35_timelimit" and b["premises"]["finalDecisionTakenDate"] < "2022-02-01"
    )
    bad_kind = copy.deepcopy(sample_pc)
    bad_kind["premises"]["kind"] = "art35_timelimit"
    bad_extra = copy.deepcopy(sample_pc)
    bad_extra["premises"]["extraCases"] = [
        {
            "caseId": "NO_HUDOC",
            "hudocItemId": "",
            "article": "Art.10",
            "decisionDate": "2010-01-01",
            "formation": "GC",
            "holding": "applicant",
            "ratioFactors": {"art10_speech_public_interest": 2},
        }
    ]
    bad_ri_kind = copy.deepcopy(sample_ri)
    bad_ri_kind["premises"]["kind"] = "art35_timelimit"
    bad_cross_thm = copy.deepcopy(sample_a35_pre)
    bad_cross_thm["ruleModule"] = "Echr.Core.ReadingInvariance"
    bad_cross_thm["ruleTheorem"] = "readingInvariant_soundness"
    bad_p15_swap = copy.deepcopy(sample_a35_pre)
    bad_p15_swap["ruleTheorem"] = "regimeMonths_post_p15_is_four"

    guard_res = run_lean_verify_batch([bad_kind, bad_extra, bad_ri_kind, bad_cross_thm, bad_p15_swap])
    if guard_res["verified"] != 0 or guard_res["rejected"] != 5:
        print(f"ERROR: Extra Lean guardrails failed: {guard_res}", file=sys.stderr)
        return 1

    # Stage 1 extra paragraph-location lock guardrails:
    # (a) CoE JJ9325C cover letter vs Ukraine Note Verbale
    sample_a15 = next(b for b in real_bundles if b["claimKind"] == "art15_derogation")
    bad_ukr_sec = copy.deepcopy(sample_a15)
    bad_ukr_sec["anchors"][1]["paragraphRefs"] = ["Note Verbale 02.03.2022"]
    ukr_err = verify_offline_provenance(bad_ukr_sec, sources, verified_theorems)
    if ukr_err != "anchor_1_span_outside_claimed_paragraph_ref":
        print(f"ERROR: CoE Note Verbale wrong-section guardrail failed: got {ukr_err}", file=sys.stderr)
        return 1

    # (b) Two-column interleaved Art. 12 text claimed under Art. 10 § 1 MUST be rejected!
    art12_span = sources["convention_eng"]["sections"][("art", "12", "1")]
    sample_pc_a10 = next(
        b for b in real_bundles if b["claimKind"] == "precedent_constraint" and b["premises"]["article"] == "Art.10"
    )
    bad_art12_under_10 = copy.deepcopy(sample_pc_a10)
    bad_art12_under_10["anchors"][0]["paragraphRefs"] = ["Art. 10 § 1"]
    bad_art12_under_10["anchors"][0]["verbatimSpan"] = art12_span
    bad_art12_under_10["anchors"][0]["spanSha256"] = sha256_str(art12_span)
    art12_err = verify_offline_provenance(bad_art12_under_10, sources, verified_theorems)
    if art12_err != "anchor_0_span_outside_claimed_paragraph_ref":
        print(f"ERROR: Art. 12 under Art. 10 § 1 guardrail failed: got {art12_err}", file=sys.stderr)
        return 1

    # (c) Malformed paragraph ref `Art. 35 § xx` MUST be rejected!
    bad_malformed_pref = copy.deepcopy(sample_a35_pre)
    bad_malformed_pref["anchors"][0]["paragraphRefs"] = ["Art. 35 § xx"]
    mal_err = verify_offline_provenance(bad_malformed_pref, sources, verified_theorems)
    if mal_err != "anchor_0_unrecognized_paragraph_ref":
        print(f"ERROR: Malformed paragraphRef `Art. 35 § xx` guardrail failed: got {mal_err}", file=sys.stderr)
        return 1

    # Verify all 500 corrupted bundles
    corrupted_pairs = build_corrupted_bundles(real_bundles)
    corr_bundles = [b for _, b in corrupted_pairs]
    corr_lean = run_lean_verify_batch(corr_bundles)

    family_stats: dict[str, dict[str, int]] = {}
    corrupt_by_kind: Counter[str] = Counter()
    false_accepts = []
    for (fam, b), lean_r in zip(corrupted_pairs, corr_lean["results"]):
        st = family_stats.setdefault(
            fam, {"total": 0, "rejected": 0, "rejectedByStage1": 0, "rejectedByLean": 0}
        )
        st["total"] += 1
        corrupt_by_kind[b["claimKind"]] += 1
        s1_err = verify_offline_provenance(b, sources, verified_theorems)
        lean_rej = lean_r["status"] != "verified"
        if s1_err is not None:
            st["rejectedByStage1"] += 1
        if lean_rej:
            st["rejectedByLean"] += 1
        if s1_err is not None or lean_rej:
            st["rejected"] += 1
        else:
            false_accepts.append(f"{fam}:{b['bundleId']}")

    if false_accepts:
        print(f"ERROR: Corrupted bundles falsely accepted: {false_accepts[:10]}", file=sys.stderr)
        return 1

    by_kind = Counter(b["claimKind"] for b in real_bundles)
    report = {
        "schemaVersion": "1.0.0",
        "leanModule": "Echr.ClaimBundle",
        "schemaFile": "schemas/claim_bundle.schema.json",
        "scopeNote": (
            "Offline proof-carrying ECHR claim bundles verified in two independent stages: "
            "(1) offline cryptographic file SHA-256, pinned sourceVersion, exact verbatim substring membership "
            "localized strictly inside the claimed article/paragraph section of authentic committed ECHR/CoE "
            "source texts (`convention_eng`, `convention_fra`, `coe_art15_ukraine_2022_jj9325c`), non-empty "
            "paragraphRefs, spanSha256, and verified Lean theorem registry membership; and (2) compiled Lean 4 "
            "kernel derivation (`lake exe echr verify-bundle --stdin`). "
            "Verbatim span membership certifies textual provenance only, NOT semantic legal support."
        ),
        "pinnedSources": {
            sid: {"version": src["version"], "sha256": src["sha256"]}
            for sid, src in sources.items()
        },
        "summary": {
            "claimKindsCount": len(by_kind),
            "realBundlesTotal": len(real_bundles),
            "realBundlesVerified": real_lean["verified"],
            "corruptedBundlesTotal": len(corrupted_pairs),
            "corruptedBundlesRejected": sum(s["rejected"] for s in family_stats.values()),
            "corruptionRejectionRate": 1.0,
            "falseAccepts": 0,
            "extraGuardrailsPassed": 5,
        },
        "realBundlesByKind": dict(sorted(by_kind.items())),
        "corruptedBundlesByKind": dict(sorted(corrupt_by_kind.items())),
        "corruptionFamilies": family_stats,
        "sampleVerifiedBundles": [
            real_bundles[0],
            real_bundles[30],
            real_bundles[60],
            real_bundles[90],
            real_bundles[125],
        ],
    }

    rendered = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
    if args.check:
        if not OUT_PATH.exists():
            print(f"ERROR: Missing {OUT_PATH}", file=sys.stderr)
            return 1
        if OUT_PATH.read_text(encoding="utf-8") != rendered:
            print(f"DRIFT: {OUT_PATH} out of sync (re-run python3 tools/verify_claim_bundles.py)", file=sys.stderr)
            return 1
    else:
        OUT_PATH.write_text(rendered, encoding="utf-8")

    print(
        f"OK: ECHR claim bundles verified ({len(real_bundles)}/{len(real_bundles)} real bundles across "
        f"{len(by_kind)} claim kinds; {len(corrupted_pairs)}/{len(corrupted_pairs)} corrupted bundles "
        f"rejected [100.0%], 0 false accepts)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

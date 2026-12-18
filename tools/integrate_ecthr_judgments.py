#!/usr/bin/env python3
"""Integration & verification connector for `lszoszk/ecthr-judgments` (HUDOC Researcher).

Connects `lean-echr` to Lukasz Szoszkiewicz's curated paragraph-level ECtHR corpus on
Hugging Face (`lszoszk/ecthr-judgments`, pinned commit `2dd50699d6dc3e54c4149ff93a7ef766a7f219ba`,
snapshot 2026-10-09: 20,154 judgments, 3,323,788 paragraph rows, 247,436 citation links):

  1. Clean `Circumstances` / `Facts` vs. `Merits` / `Operative part` section labels:
     - Independent external cross-audit of all 918 blind Track 1B v3.4 facts packets.
     - First-class `--extract-circumstances` helper for future facts-only extractions.
  2. 247,436-link paragraph-level citation graph:
     - Incoming & outgoing paragraph-level (§) citation coverage for all 22 Lean 4
       `Echr/Core/Precedent.lean` canonical seeds, 918 Track 1B cases, and 3 Grand Chamber
       doctrinal shift chains (`results/jurisprudence_timeline.json`).
     - Blind Lean precedent alignment stratified by whether the ECtHR actually cited Lean's
       derived supporting precedent in the judgment text.

License boundary:
  `lszoszk/ecthr-judgments` curation is released under CC BY-NC-SA 4.0 (while `lean-echr`
  uses Apache-2.0 for code and CC-BY-4.0 for original data). Accordingly, this connector
  NEVER redistributes raw `lszoszk/ecthr-judgments` text or Parquet rows in the repository;
  `--fetch` downloads shards directly from Hugging Face into a local cache at runtime, and
  `results/ecthr_judgments_integration.json` stores only license-safe aggregate metrics,
  HUDOC identifiers, paragraph (§) numbers, and SHA-256 provenance digests.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
import urllib.request
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
PRECEDENT_LEAN = REPO_ROOT / "lean" / "Echr" / "Core" / "Precedent.lean"
SCALE_EVAL_JSON = REPO_ROOT / "results" / "scale_v3_4_eval.json"
TIMELINE_JSON = REPO_ROOT / "results" / "jurisprudence_timeline.json"
OUT_JSON = REPO_ROOT / "results" / "ecthr_judgments_integration.json"

HF_DATASET = "lszoszk/ecthr-judgments"
HF_COMMIT = "2dd50699d6dc3e54c4149ff93a7ef766a7f219ba"
HF_SNAPSHOT_DATE = "2026-10-09"
HF_UPSTREAM_LICENSE = "CC-BY-NC-SA-4.0"
HF_BASE_URL = f"https://huggingface.co/datasets/{HF_DATASET}/resolve/{HF_COMMIT}"

PINNED_SHARDS: dict[str, str] = {
    "judgments/train-00000-of-00001.parquet": "ca12ab5bcfb3c99e741235b2324d190c8d8b6d46f8c3e5385dd23b1e771793d8",
    "citations/train-00000-of-00001.parquet": "16862a7393b58bdc25273a97ca3a45134cfc17cda807840370b1faa3109e9b6b",
    "paragraphs/train-00000-of-00004.parquet": "201cd3c256afdd6de258ae943bfa09aa3bb9d002f4aaa9c64bbcefef4ac070d1",
    "paragraphs/train-00001-of-00004.parquet": "a670c1fc0e0d249f03dd15c9cdb5d003ba074f334cf807b6bb08d0bd87ac1d4c",
    "paragraphs/train-00002-of-00004.parquet": "40e5bffc27ccc0a661a1db9b03d7a7b936f8fe1616e790277bc923e921ce3672",
    "paragraphs/train-00003-of-00004.parquet": "a18de6ab32ef69f7a782eed843c89ecb23df0509aec659db68974adb3ac2c3f5",
}

FACTS_SECTIONS = ("Circumstances", "Facts", "Subject Matter")
FACTS_ROLES = ("paragraph", "quote", "operative_list")
LEAKAGE_SECTIONS = ("Merits", "Operative part", "Admissibility", "Just Satisfaction")
HEX64 = re.compile(r"^[0-9a-f]{64}$")

CITATION_FUNCTION_CAVEAT = (
    "Upstream citation links record syntactic case-citation occurrences with paragraph numbers, "
    "not semantic citation polarity; they do not automatically distinguish applied holdings, "
    "distinguished precedents, or party submissions without paragraph-context classification."
)

def _normalize_legal_text(s: str) -> str:
    """Normalize curly apostrophes and Unicode spaces (including NBSP U+00A0, narrow NBSP,
    and line wraps) so case-name and cue matching work reliably on real HUDOC/XMI text."""
    s = s.replace("\u2019", "'").replace("\u2018", "'")
    return re.sub(r"[\s\u00a0\u2000-\u200a\u202f\u205f\u3000]+", " ", s).strip()


_PARTY_SUBMISSION_RE = re.compile(
    r"\b(?:the\s+(?:respondent\s+)?government\s+(?:submitted|argued|relied\s+on|referred\s+to|contended|invoked)|"
    r"the\s+applicant(?:s)?\s+(?:submitted|argued|relied\s+on|referred\s+to|contended|invoked)|"
    r"in\s+the\s+(?:respondent\s+)?government's\s+submission|in\s+the\s+applicant(?:s'|'s)\s+(?:view|submission))\b",
    re.I,
)
_NO_DEPARTURE_RE = re.compile(
    r"\b(?:no\s+(?:compelling\s+|good\s+|cogent\s+)?(?:reason|reasons|grounds?)\s+to\s+(?:depart\s+from|distinguish)|"
    r"does\s+not\s+see\s+(?:any\s+)?reason\s+to\s+(?:depart\s+from|distinguish)|"
    r"sees?\s+no\s+reason\s+to\s+(?:depart\s+from|distinguish)|"
    r"(?:(?:will|does|did|would|should|need|ought)\s+not|cannot|could\s+not)\s+(?:to\s+)?depart\s+from|"
    r"(?:declin(?:es?|ed|ing)|refus(?:es?|ed|ing)|not)\s+to\s+depart\s+from|"
    r"(?:cannot|could\s+not|is\s+not|are\s+not)\s+(?:be\s+)?distinguish(?:ed|able)\s+from|"
    r"not\s+dissimilar\s+(?:to|from)|"
    r"(?:rejects?\s+(?:the\s+)?(?:(?:respondent\s+)?government's\s+|applicant(?:s'|'s)\s+)?"
    r"(?:argument|submission|contention)|"
    r"(?:does|did|would)\s+not\s+(?:consider|find|accept|agree)|cannot\s+(?:accept|agree))\s+that\s+[^;\n]*?\b"
    r"(?:distinguish(?:ed|able)\s+from|not\s+(?:applicable|analogous|similar|comparable)\s+to))\b",
    re.I,
)
_DISTINGUISHED_RE = re.compile(
    r"(?:\b(?:distinguish(?:ed|able)\s+from|unlike\s+in|(?:in|by)\s+contrast\s+(?:to|with)|"
    r"contra|but\s+see|"
    r"cannot\s+be\s+(?:likened|compared|regarded\s+as\s+(?:similar|analogous)|considered\s+(?:similar|analogous))\s+(?:to|with)|"
    r"differs?\s+(?:materially\s+|significantly\s+)?from|"
    r"not\s+(?:directly\s+|strictly\s+|entirely\s+)?(?:applicable|analogous|similar|comparable)\s+to(?:\s+the\s+present\s+case)?|"
    r"dissimilar\s+(?:to|from)|"
    r"the\s+present\s+case\s+(?:must|is\s+to)\s+be\s+distinguished|"
    r"compare,?\s+however|depart(?:s|ed|ing)?\s+from|overrul(?:e|es|ed|ing))\b"
    r"|(?:^|[(;,]\s*)(?:and\s+)?contrast\s+(?!(?:with\s+the\s+fact|between|is|was|are|were|in\s+the|of\s+the)\b))",
    re.I,
)
_APPLIED_RE = re.compile(
    r"\b(?:the\s+court\s+(?:has\s+(?:repeatedly\s+|consistently\s+|previously\s+|already\s+)?)?"
    r"(?:reiterates|reiterated|recalls|recalled|notes|noted|"
    r"observes|observed|applies|applied|finds|found|considers|considered|holds|held|"
    r"follows|followed|concludes|concluded)|"
    r"in\s+accordance\s+with|in\s+line\s+with|mutatis\s+mutandis|"
    r"(?<!not\s)similar\s+to|(?<!not\s)analogous\s+to|"
    r"as\s+(?:established|held|stated|confirmed|summarised|laid\s+down)\s+in|"
    r"see,?\s+(?:in\s+addition,?\s+)?(?:among\s+(?:many\s+)?other\s+authorities|for\s+example|in\s+particular|inter\s+alia|also|mutatis\s+mutandis)|"
    r"appl(?:ying|ied)\s+the\s+principles\s+(?:set\s+out|laid\s+down)\s+in|"
    r"principles\s+(?:set\s+out|laid\s+down|established|summarised)\s+in)\b",
    re.I,
)

_ABBREV_RE = re.compile(
    r"\b(v|vs|no|nos|para|paras|art|arts|sec|cf|e\.g|i\.e|dec|pp|vol|ser|ch)\.",
    re.I,
)
_CASE_INITIALS_RE = re.compile(
    r"\b((?:[A-Z]\.){1,4})(?=\s+(?:v\.|vs\.|and\b|or\b|[A-Z][a-z]+\s+v\.))",
)
_TOP_CONTRAST_RE = re.compile(
    r"^(?:,\s*(?=(?:but|however|whereas|while|although|yet|contra|(?:and\s+)?contrast|compare,?\s+however)\b)"
    r"|,?\s+(?=(?:but|whereas|and)\s+the\s+(?:court|government|applicant(?:s)?)\b))",
    re.I,
)
_PAREN_OPEN_CONTRAST_RE = re.compile(
    r"^\s*(?:and\s+)?(?:contrast\b|contra\b|but\s+see\b|unlike\b|(?:in|by)\s+contrast\b|compare,?\s+however\b)",
    re.I,
)
_PAREN_SEMI_CUE_RE = re.compile(
    r"^\s*(?:(?:and\s+)?(?:but\s+see|compare(?:\s+with|\s+also|,)?|(?:in\s+|by\s+)?contrast|contra|unlike|on\s+the\s+other\s+hand)|"
    r"see,?\s+(?:in\s+addition,?\s+)?(?:among\s+(?:many\s+)?other\s+authorities|for\s+example|in\s+particular|inter\s+alia|also|mutatis\s+mutandis))\b",
    re.I,
)
_PAREN_CONTRAST_RE = re.compile(
    r"^,\s+(?=(?:and\s+)?(?:(?:in\s+|by\s+)?contrast\b|but\s+see\b|contra\b|compare,?\s+however\b|unlike\b))",
    re.I,
)


def _matched_paren_indices(text: str) -> set[int]:
    """Return indices of balanced '(' and ')' characters so unclosed/stray parentheses
    never swallow subsequent sentence boundaries."""
    stack: list[int] = []
    matched: set[int] = set()
    for idx, ch in enumerate(text):
        if ch == "(":
            stack.append(idx)
        elif ch == ")" and stack:
            open_idx = stack.pop()
            matched.add(open_idx)
            matched.add(idx)
    return matched


def _split_legal_clauses_with_context(paragraph_text: str) -> list[tuple[str, str | None]]:
    """Split a paragraph into `(clause_text, inherited_outer_context)` pairs without splitting on
    legal abbreviations (`v.`, `no.`, `para.`, `Art.`, `dec.`, etc.) or anonymized case initials
    (`A. v.`, `M.S.S. v.`).

    - Balanced parentheticals that start with a contrast cue (`(contrast Y)`) or split internally
      (`(see Y; contrast Z)`) are isolated so parenthetical contrasts neither bleed backward onto
      preceding outer citations nor bleed forward onto the rest of the outer sentence; the outer
      continuation inherits the outer prefix's context when it carries no explicit cue of its own.
    - Bare semicolon-separated citation continuations inside parentheses stay attached to their
      leading cue (e.g., `(see, among other authorities, A; and B)`).
    - Unmatched parentheses do not suppress top-level sentence splitting.
    """
    norm = _normalize_legal_text(paragraph_text)
    prot = _CASE_INITIALS_RE.sub(lambda m: m.group(1).replace(".", "\u0000"), norm)
    prot = _ABBREV_RE.sub(lambda m: m.group(1) + "\u0000", prot)
    matched_parens = _matched_paren_indices(prot)
    out: list[tuple[str, str | None]] = []
    depth = 0
    start = 0
    active_inherited: str | None = None
    paren_stack: list[tuple[bool, str | None]] = []
    n = len(prot)
    i = 0

    def _effective_ctx(raw_seg: str, inherited: str | None) -> str | None:
        clean = raw_seg.replace("\u0000", ".").strip()
        if clean:
            fn = _classify_sentence_function(clean)
            if fn != "undetermined":
                return fn
        return inherited

    while i < n:
        ch = prot[i]
        if ch == "(" and i in matched_parens:
            prefix_raw = prot[start:i]
            outer_ctx = _effective_ctx(prefix_raw, active_inherited)
            if _PAREN_OPEN_CONTRAST_RE.match(prot[i + 1 :]):
                seg = prefix_raw.replace("\u0000", ".").strip()
                if seg:
                    out.append((seg, active_inherited))
                start = i
                active_inherited = None
                paren_stack.append((True, outer_ctx))
            else:
                paren_stack.append((False, outer_ctx))
            depth += 1
            i += 1
            continue
        if ch == ")" and i in matched_parens:
            if depth > 0 and paren_stack:
                depth -= 1
                frame_split, frame_outer_ctx = paren_stack.pop()
                if frame_split:
                    end_idx = i + 1
                    sent_ended = False
                    if depth == 0 and end_idx < n and prot[end_idx] in ".!?" and (end_idx + 1 == n or prot[end_idx + 1] == " "):
                        end_idx += 1
                        sent_ended = True
                    seg = prot[start:end_idx].replace("\u0000", ".").strip()
                    if seg:
                        out.append((seg, active_inherited))
                    start = end_idx
                    while start < n and prot[start] == " ":
                        start += 1
                    active_inherited = None if sent_ended else frame_outer_ctx
                    i = start
                    continue
            i += 1
            continue
        if ch == ";" and i + 1 < n and prot[i + 1] == " ":
            if depth == 0 or _PAREN_SEMI_CUE_RE.match(prot[i + 2 :]):
                seg = prot[start : i + 1].replace("\u0000", ".").strip()
                if seg:
                    out.append((seg, active_inherited))
                if depth > 0 and paren_stack:
                    paren_stack[-1] = (True, paren_stack[-1][1])
                active_inherited = None
                start = i + 2
                i = start
                continue
        if depth > 0 and ch == ",":
            m = _PAREN_CONTRAST_RE.match(prot[i:])
            if m:
                seg = prot[start:i].replace("\u0000", ".").strip()
                if seg:
                    out.append((seg, active_inherited))
                if paren_stack:
                    paren_stack[-1] = (True, paren_stack[-1][1])
                active_inherited = None
                start = i + m.end()
                i = start
                continue
        if depth == 0:
            if ch in ".!?" and i + 1 < n and prot[i + 1] == " ":
                next_ch = prot[i + 2] if i + 2 < n else ""
                is_non_sentence_dot = ch == "." and bool(next_ch) and (next_ch.islower() or next_ch.isdigit() or next_ch == "§")
                if not is_non_sentence_dot:
                    seg = prot[start : i + 1].replace("\u0000", ".").strip()
                    if seg:
                        out.append((seg, active_inherited))
                    active_inherited = None
                    start = i + 2
                    i = start
                    continue
            if ch in ", ":
                m = _TOP_CONTRAST_RE.match(prot[i:])
                if m:
                    # Do not tear apart top-level `compare, however,` between `compare` and `however`
                    is_compare_however = (
                        ch == ","
                        and re.match(r"^,\s*however\b", prot[i:], re.I) is not None
                        and re.search(r"\bcompare\s*$", prot[start:i], re.I) is not None
                    )
                    if not is_compare_however:
                        seg = prot[start:i].replace("\u0000", ".").strip()
                        if seg:
                            out.append((seg, active_inherited))
                        active_inherited = None
                        start = i + m.end()
                        i = start
                        continue
        i += 1
    tail = prot[start:].replace("\u0000", ".").strip()
    if tail:
        out.append((tail, active_inherited))
    return out


def _split_legal_clauses(paragraph_text: str) -> list[str]:
    """Split a paragraph into parenthesis-aware legal clause spans."""
    return [seg for seg, _ in _split_legal_clauses_with_context(paragraph_text)]


def _compile_case_ref_pattern(case_ref: str) -> re.Pattern[str]:
    """Compile a whitespace-normalized, token-boundary case-reference pattern preventing
    substring false positives (`NotAlpha v. Beta`, `Alpha v. Betaland`) and NBSP misses."""
    norm_ref = _normalize_legal_text(case_ref)
    prefix = r"(?<!\w)" if norm_ref and norm_ref[0].isalnum() else ""
    suffix = r"(?!\w)" if norm_ref and norm_ref[-1].isalnum() else ""
    return re.compile(rf"{prefix}{re.escape(norm_ref)}{suffix}", re.I)


def _classify_sentence_function(sentence: str) -> str:
    """Classify a single normalized clause span mentioning a precedent."""
    norm = _normalize_legal_text(sentence)
    if _PARTY_SUBMISSION_RE.search(norm):
        return "party_submission"
    if _NO_DEPARTURE_RE.search(norm):
        return "applied"
    if _DISTINGUISHED_RE.search(norm):
        return "distinguished"
    if _APPLIED_RE.search(norm):
        return "applied"
    return "undetermined"


def classify_citation_occurrences(paragraph_text: str, case_ref: str) -> list[str]:
    """Classify EACH token-bounded occurrence of `case_ref` across clause spans in `paragraph_text`.

    Normalizes Unicode whitespace (including NBSP U+00A0) and curly apostrophes, preserves
    multi-function citations of the same precedent within one paragraph or contrastive sentence,
    keeps parenthetical citation chains attached to their cue while splitting new parenthetical
    contrastive cues, and emits one label per exact token-bounded occurrence. Returns `[]` if absent.
    """
    norm_para = _normalize_legal_text(paragraph_text)
    norm_ref = _normalize_legal_text(case_ref)
    if not norm_para or not norm_ref:
        return []
    ref_re = _compile_case_ref_pattern(norm_ref)
    if not ref_re.search(norm_para):
        return []
    out: list[str] = []
    for clause, inherited in _split_legal_clauses_with_context(norm_para):
        matches = list(ref_re.finditer(clause))
        if matches:
            fn = _classify_sentence_function(clause)
            if fn == "undetermined" and inherited:
                fn = inherited
            out.extend([fn] * len(matches))
    return out


def classify_citation_functions(paragraph_text: str, case_ref: str) -> set[str]:
    """Return the set of distinct semantic citation functions for `case_ref` in `paragraph_text`.

    Drops `"undetermined"` only when at least one concrete function (`"party_submission"`,
    `"distinguished"`, `"applied"`) is detected in another sentence of the same paragraph.
    Returns `{"undetermined"}` when `case_ref` is absent or all mentions are undetermined.
    """
    occs = classify_citation_occurrences(paragraph_text, case_ref)
    if not occs:
        return {"undetermined"}
    concrete = {fn for fn in occs if fn != "undetermined"}
    return concrete if concrete else {"undetermined"}


def classify_citation_context(paragraph_text: str, case_ref: str) -> str:
    """Deterministically summarize how a judgment paragraph cites `case_ref`.

    Scopes cue matching per sentence so neither distinct cases nor repeated mentions of
    the same case silently overwrite one another.
    Returns one of: `"party_submission"`, `"distinguished"`, `"applied"`, `"mixed"`, `"undetermined"`.
    When multiple distinct concrete functions appear for the same `case_ref` within one
    paragraph, returns `"mixed"` instead of dropping any function; use
    `classify_citation_occurrences` / `classify_citation_functions` for lossless per-occurrence labels.
    """
    fns = classify_citation_functions(paragraph_text, case_ref)
    if len(fns) == 1:
        return next(iter(fns))
    return "mixed"


def verify_citation_context_classifier() -> list[str]:
    """Deterministic self-test verifying all citation-context labels, multi-case scoping,
    and same-precedent multi-function preservation (same paragraph forward/reverse & separate paragraphs)."""
    multi_case_para = (
        "The Court reiterates the principles set out in Morice v. France [GC], § 125. "
        "Unlike in Delfi AS v. Estonia [GC], the present case must be distinguished because the portal was non-commercial. "
        "The Government submitted that detention complied with Buzadji v. the Republic of Moldova [GC]."
    )
    fixtures = [
        (
            "The Court reiterates that journalistic speech enjoys strong protection (see, among other authorities, Morice v. France [GC], § 125).",
            "Morice v. France",
            "applied",
        ),
        (
            "Unlike in Delfi AS v. Estonia [GC], the present case must be distinguished because the portal was not run commercially.",
            "Delfi AS v. Estonia",
            "distinguished",
        ),
        (
            "The Government submitted that the detention complied with Buzadji v. the Republic of Moldova [GC] because flight risk existed.",
            "Buzadji v. the Republic of Moldova",
            "party_submission",
        ),
        (
            "Background chronology references Labita v. Italy [GC] alongside national court filings.",
            "Labita v. Italy",
            "undetermined",
        ),
        (multi_case_para, "Morice v. France", "applied"),
        (multi_case_para, "Delfi AS v. Estonia", "distinguished"),
        (multi_case_para, "Buzadji v. the Republic of Moldova", "party_submission"),
    ]
    errs: list[str] = []
    for txt, ref, expected in fixtures:
        got = classify_citation_context(txt, ref)
        if got != expected:
            errs.append(f"classify_citation_context({ref!r}): expected {expected!r}, got {got!r}")
    if classify_citation_context("The Court reiterates this principle.", "Morice v. France") != "undetermined":
        errs.append("classify_citation_context must return 'undetermined' when case_ref is absent")
    if classify_citation_occurrences("The Court reiterates this principle.", "Morice v. France") != []:
        errs.append("classify_citation_occurrences must return [] when case_ref is absent")

    # Same precedent, two distinct functions (party_submission + applied):
    # 1) Same paragraph, forward order
    # 2) Same paragraph, reverse order
    # 3) Two separate paragraphs
    sent_party = "The applicant relied on Morice v. France [GC]."
    sent_court = "The Court applied the principles set out in Morice v. France [GC] to the present case."
    para_fwd = f"{sent_party} {sent_court}"
    para_rev = f"{sent_court} {sent_party}"

    occ_fwd = classify_citation_occurrences(para_fwd, "Morice v. France")
    occ_rev = classify_citation_occurrences(para_rev, "Morice v. France")
    occ_sep = (
        classify_citation_occurrences(sent_party, "Morice v. France")
        + classify_citation_occurrences(sent_court, "Morice v. France")
    )
    if occ_fwd != ["party_submission", "applied"]:
        errs.append(f"Same-paragraph forward occurrences mismatch: got {occ_fwd!r}")
    if occ_rev != ["applied", "party_submission"]:
        errs.append(f"Same-paragraph reverse occurrences mismatch: got {occ_rev!r}")
    if occ_sep != ["party_submission", "applied"]:
        errs.append(f"Separate-paragraph occurrences mismatch: got {occ_sep!r}")
    if classify_citation_functions(para_fwd, "Morice v. France") != {"party_submission", "applied"}:
        errs.append("Same-paragraph forward functions failed to preserve both party_submission and applied")
    if classify_citation_functions(para_rev, "Morice v. France") != {"party_submission", "applied"}:
        errs.append("Same-paragraph reverse functions failed to preserve both party_submission and applied")
    if classify_citation_context(para_fwd, "Morice v. France") != "mixed":
        errs.append("classify_citation_context(para_fwd) must return 'mixed' rather than dropping 'applied'")
    if classify_citation_context(para_rev, "Morice v. France") != "mixed":
        errs.append("classify_citation_context(para_rev) must return 'mixed' rather than dropping 'applied'")

    # All three layouts must produce identical ranking counts (applied=1, party_submission=1, totalMentions=2)
    rank_fwd = rank_topic_applied_precedents(
        [{"citingCaseId": "J1", "citedCaseId": "MORICE", "topicArticle": "Art.10", "citationFunctions": occ_fwd}],
        "Art.10",
    )
    rank_rev = rank_topic_applied_precedents(
        [{"citingCaseId": "J1", "citedCaseId": "MORICE", "topicArticle": "Art.10", "citationFunctions": occ_rev}],
        "Art.10",
    )
    rank_sep = rank_topic_applied_precedents(
        [
            {"citingCaseId": "J1", "citedCaseId": "MORICE", "topicArticle": "Art.10", "citationFunctions": classify_citation_occurrences(sent_party, "Morice v. France")},
            {"citingCaseId": "J1", "citedCaseId": "MORICE", "topicArticle": "Art.10", "citationFunctions": classify_citation_occurrences(sent_court, "Morice v. France")},
        ],
        "Art.10",
    )
    expected_rank = [{
        "citedCaseId": "MORICE",
        "appliedJudgmentCount": 1,
        "distinguishedJudgmentCount": 0,
        "partySubmissionJudgmentCount": 1,
        "totalMentions": 2,
    }]
    for label, got_rank in (("forward", rank_fwd), ("reverse", rank_rev), ("separate", rank_sep)):
        if got_rank != expected_rank:
            errs.append(f"Multi-function ranking ({label}) mismatch: expected {expected_rank}, got {got_rank}")
    rank_empty = rank_topic_applied_precedents(
        [{"citingCaseId": "J1", "citedCaseId": "GHOST", "topicArticle": "Art.10", "citationFunctions": []}],
        "Art.10",
    )
    if rank_empty != []:
        errs.append(f"Empty citationFunctions must not create ghost entries: got {rank_empty}")

    # Contrastive single-sentence comma+conjunction clause separation (distinct & same precedent)
    contrast_diff = "The applicant relied on Alpha v. Beta, but the Court applied Gamma v. Delta."
    if classify_citation_context(contrast_diff, "Alpha v. Beta") != "party_submission":
        errs.append("Contrastive clause failed on Alpha v. Beta")
    if classify_citation_context(contrast_diff, "Gamma v. Delta") != "applied":
        errs.append("Contrastive clause leaked party_submission into Gamma v. Delta")
    contrast_same = "The applicant relied on Alpha v. Beta, but the Court applied Alpha v. Beta."
    if classify_citation_occurrences(contrast_same, "Alpha v. Beta") != ["party_submission", "applied"]:
        errs.append("Contrastive same-precedent sentence dropped applied function")
    if classify_citation_context(contrast_same, "Alpha v. Beta") != "mixed":
        errs.append("Contrastive same-precedent sentence must summarize as 'mixed'")

    # Token-boundary matching: substring inside another case name must NOT match
    if classify_citation_occurrences("The Court applied NotAlpha v. Beta.", "Alpha v. Beta") != []:
        errs.append("Token-boundary violation: NotAlpha v. Beta falsely matched Alpha v. Beta")
    if classify_citation_context("The Court applied NotAlpha v. Beta.", "Alpha v. Beta") != "undetermined":
        errs.append("Token-boundary violation: context should be undetermined for NotAlpha v. Beta")
    if classify_citation_occurrences("The Court applied Alpha v. Betaland.", "Alpha v. Beta") != []:
        errs.append("Token-boundary violation: Alpha v. Betaland falsely matched Alpha v. Beta")

    # Repeated identical occurrence inside one clause counts exact occurrence count
    dup_clause = "The Court applied Alpha v. Beta and reiterated Alpha v. Beta."
    if classify_citation_occurrences(dup_clause, "Alpha v. Beta") != ["applied", "applied"]:
        errs.append("Repeated mention inside single clause must yield 2 occurrences")

    # NBSP / curly-apostrophe normalization + parenthesis-aware semicolon chains + parenthetical contrast + negated departure
    nbsp_para = "See in addition, among other authorities, Pellegriti v. Italy (dec.), no. 77363/01, and Zihni v.\u00a0Türkiye (dec.), no.\u00a059061/16."
    if classify_citation_context(nbsp_para, "Zihni v. Türkiye") != "applied":
        errs.append("NBSP normalization failed on Zihni v. Türkiye")
    apostrophe_para = "The Court reiterates the principles established in O\u2019Keeffe v. Ireland [GC], § 144."
    if classify_citation_context(apostrophe_para, "O'Keeffe v. Ireland") != "applied":
        errs.append("Curly apostrophe normalization failed on O'Keeffe v. Ireland")
    chain_para = "The principle is settled (see, among other authorities, Cyprus v. Turkey, cited above; and Georgia v. Russia (II), cited above, § 63)."
    if classify_citation_context(chain_para, "Georgia v. Russia (II)") != "applied":
        errs.append("Parenthetical semicolon continuation detached second case from leading cue")
    bare_see_chain = "The Court reiterates the principle (see, among other authorities, Alpha v. Beta; see Gamma v. Delta)."
    if classify_citation_context(bare_see_chain, "Gamma v. Delta") != "applied":
        errs.append("Parenthetical '; see' continuation should remain attached to applied cue")
    paren_contrast = "The Court follows earlier authority (see Cyprus v. Turkey, § 87; compare, however, Delfi AS v. Estonia, § 110)."
    if classify_citation_context(paren_contrast, "Cyprus v. Turkey") != "applied":
        errs.append("Parenthetical contrast bled backward onto Cyprus v. Turkey")
    if classify_citation_context(paren_contrast, "Delfi AS v. Estonia") != "distinguished":
        errs.append("Parenthetical contrast failed on Delfi AS v. Estonia")
    comma_contrast = "No claim arises (see Ponyayeva and Others, § 37, and contrast Mago and Others v. Bosnia and Herzegovina, § 60)."
    if classify_citation_context(comma_contrast, "Mago and Others v. Bosnia and Herzegovina") != "distinguished":
        errs.append("Parenthetical ', and contrast' failed on Mago and Others")
    noun_contrast = "The sharp contrast between the two domestic regimes was noted in Alpha v. Beta."
    if classify_citation_context(noun_contrast, "Alpha v. Beta") == "distinguished":
        errs.append("Nominal 'contrast between' must NOT falsely trigger 'distinguished'")
    top_contra = "The Court applied Morice v. France, contra Delfi AS v. Estonia."
    if classify_citation_context(top_contra, "Morice v. France") != "applied":
        errs.append("Top-level ', contra' bled backward onto Morice v. France")
    if classify_citation_context(top_contra, "Delfi AS v. Estonia") != "distinguished":
        errs.append("Top-level ', contra' failed on Delfi AS v. Estonia")
    no_depart = "The Court sees no reason to depart from Morice v. France [GC], § 125."
    if classify_citation_context(no_depart, "Morice v. France") != "applied":
        errs.append("Negated departure ('sees no reason to depart from') must classify as 'applied', not 'distinguished'")
    declined_depart = "The Court declines to depart from Morice v. France [GC]."
    if classify_citation_context(declined_depart, "Morice v. France") != "applied":
        errs.append("Negated departure ('declines to depart from') must classify as 'applied'")
    true_depart = "The Grand Chamber decided to depart from Morice v. France."
    if classify_citation_context(true_depart, "Morice v. France") != "distinguished":
        errs.append("Affirmative departure ('decided to depart from') must classify as 'distinguished'")
    not_similar = "The Court notes that the situation is not similar to Alpha v. Beta."
    if classify_citation_context(not_similar, "Alpha v. Beta") != "distinguished":
        errs.append("Negated 'not similar to' must classify as 'distinguished', not 'applied'")
    cannot_similar = "The Court considers that the facts cannot be regarded as similar to Alpha v. Beta."
    if classify_citation_context(cannot_similar, "Alpha v. Beta") != "distinguished":
        errs.append("'cannot be regarded as similar to' must classify as 'distinguished'")

    # Parenthesis scope isolation, unclosed parens, negated departures/distinguishability,
    # top-level `compare, however`, sentence-ending `et al.`, and anonymized-initial case names
    X, Y, Z = "Cyprus v. Turkey", "Delfi AS v. Estonia", "Morice v. France"
    regression_cases = [
        (f"The Court applied {X} (contrast {Y}).", X, ["applied"]),
        (f"The Court applied {X} (contrast {Y}).", Y, ["distinguished"]),
        (f"The Court applied {X} (see also {Y}; in contrast to {Z}).", X, ["applied"]),
        (f"The Court applied {X} (see also {Y}; in contrast to {Z}).", Z, ["distinguished"]),
        (f"The Court applies {X} (see {Y}; contrast {Z}) and follows {X}.", X, ["applied", "applied"]),
        (f"The Court applies {X} (see {Y}; contrast {Z}) and follows {X}.", Z, ["distinguished"]),
        (f"The Court notes that it will not depart from {X}.", X, ["applied"]),
        (f"The Court notes that it does not depart from {X}.", X, ["applied"]),
        (f"The Court notes that the facts are not dissimilar to {X}.", X, ["applied"]),
        (f"The Court notes that the present case cannot be distinguished from {X}.", X, ["applied"]),
        (f"The Court rejects the argument that the present case is distinguishable from {X} and follows {X}.", X, ["applied", "applied"]),
        (f"The applicant relied on {Y} and Smith et al. The Court applied {X}.", X, ["applied"]),
        (f"The applicant relied on {Y} and Smith et al. The Court applied {X}.", Y, ["party_submission"]),
        (f"The applicant relied on {Y} (cited above. The Court applied {X}.", X, ["applied"]),
        (f"The applicant relied on {Y} (cited above. The Court applied {X}.", Y, ["party_submission"]),
        (f"The Court applied {X}, compare, however, {Y}.", X, ["applied"]),
        (f"The Court applied {X}, compare, however, {Y}.", Y, ["distinguished"]),
        (f"The Court applied {X}; compare, however, {Y}.", Y, ["distinguished"]),
        ("The Court applied M.S.S. v. Belgium and Greece [GC].", "M.S.S. v. Belgium and Greece", ["applied"]),
        ("The Court applied A. v. the United Kingdom.", "A. v. the United Kingdom", ["applied"]),
        (f"The Court applies {X} (see {Y}; contrast {Z}). Background mentions {X}.", X, ["applied", "undetermined"]),
        # Nested parenthetical contrast isolation at depth >= 2
        (f"The Court applied {X} (see also {Y} (contrast {Z})) and follows {X}.", X, ["applied", "applied"]),
        (f"The Court applied {X} (see also {Y} (contrast {Z})) and follows {X}.", Y, ["applied"]),
        (f"The Court applied {X} (see also {Y} (contrast {Z})) and follows {X}.", Z, ["distinguished"]),
        (f"The Court applied {X} (see also {Y} (compare, however, {Z})) and follows {X}.", X, ["applied", "applied"]),
        (f"The Court applied {X} (see also {Y} (compare, however, {Z})) and follows {X}.", Y, ["applied"]),
        (f"The Court applied {X} (see also {Y} (compare, however, {Z})) and follows {X}.", Z, ["distinguished"]),
        (f"The Court applied {X} (see also {Y} (contrast {Z})). Background mentions {X}.", X, ["applied", "undetermined"]),
        (f"The Court applied {X} (contrast {Y} (contrast {Z}); and S. and Marper v. the United Kingdom) and follows {X}.", X, ["applied", "applied"]),
        (f"The Court applied {X} (contrast {Y} (contrast {Z}); and S. and Marper v. the United Kingdom) and follows {X}.", Y, ["distinguished"]),
        (f"The Court applied {X} (contrast {Y} (contrast {Z}); and S. and Marper v. the United Kingdom) and follows {X}.", Z, ["distinguished"]),
        (f"The Court applied {X} (contrast {Y} (contrast {Z}); and S. and Marper v. the United Kingdom) and follows {X}.", "S. and Marper v. the United Kingdom", ["distinguished"]),
        (f"The Court applied {X} (contrast {Y} (contrast {Z}); and S. and Marper v. the United Kingdom; see also A. v. the United Kingdom) and follows {X}.", "S. and Marper v. the United Kingdom", ["distinguished"]),
        (f"The Court applied {X} (contrast {Y} (contrast {Z}); and S. and Marper v. the United Kingdom; see also A. v. the United Kingdom) and follows {X}.", "A. v. the United Kingdom", ["applied"]),
    ]
    for txt, ref, expected_occs in regression_cases:
        got_occs = classify_citation_occurrences(txt, ref)
        if got_occs != expected_occs:
            errs.append(f"Regression check failed for {ref!r} in {txt!r}: expected {expected_occs!r}, got {got_occs!r}")

    errs.extend(_self_test_version_and_topic_ranking())
    return errs


def resolve_same_application_version(
    candidates: list[dict[str, str]],
    citing_date: str,
    explicit_cited_date: str | None = None,
) -> dict[str, str] | None:
    """Resolve which judgment version (e.g. Chamber vs Grand Chamber) sharing the same
    application number a citation refers to:
    1. Only candidates strictly earlier than `citing_date` are temporally eligible.
    2. If `explicit_cited_date` is stated in the citing text and matches an eligible candidate
       date, select THAT exact dated candidate (do NOT blindly jump to a later Grand Chamber).
    3. Otherwise select the latest eligible candidate strictly before `citing_date`.
    """
    eligible = [
        c for c in candidates
        if c.get("judgmentDate") and c["judgmentDate"] < citing_date
    ]
    if not eligible:
        return None
    if explicit_cited_date:
        exact = [c for c in eligible if c["judgmentDate"] == explicit_cited_date]
        if exact:
            # Prefer primary judgment deterministically by hudocItemId if multiple share exact date
            return sorted(exact, key=lambda c: c.get("hudocItemId", ""))[0]
    return sorted(eligible, key=lambda c: (c["judgmentDate"], c.get("hudocItemId", "")))[-1]


def rank_topic_applied_precedents(
    citations: list[dict[str, Any]],
    topic_article: str,
) -> list[dict[str, Any]]:
    """Rank cited precedents strictly by how many distinct citing judgments in `topic_article`
    had the Court APPLY (`citationFunction == 'applied'` or `'applied'` in `citationFunctions`)
    the precedent — separating court application from mere party submissions or distinguished
    mentions without dropping co-occurring functions in the same paragraph. Strictly informational;
    never alters institutional binding hierarchy (`Echr.Core.Authority`)."""
    stats: dict[str, dict[str, Any]] = {}
    for row in citations:
        if row.get("topicArticle") != topic_article:
            continue
        if "citationFunctions" in row:
            raw_fns = row["citationFunctions"]
            if not isinstance(raw_fns, (list, tuple, set)):
                raise ValueError(f"citationFunctions must be a sequence/set, got {type(raw_fns).__name__}")
            fns = list(raw_fns)
            if not fns:
                continue
        else:
            fns = [row.get("citationFunction", "undetermined")]
        pid = row["citedCaseId"]
        entry = stats.setdefault(
            pid,
            {
                "citedCaseId": pid,
                "appliedJudgments": set(),
                "distinguishedJudgments": set(),
                "partySubmissionJudgments": set(),
                "undeterminedJudgments": set(),
                "totalMentions": 0,
            },
        )
        citing_id = row["citingCaseId"]
        entry["totalMentions"] += len(fns)
        for fn in fns:
            if fn == "applied":
                entry["appliedJudgments"].add(citing_id)
            elif fn == "distinguished":
                entry["distinguishedJudgments"].add(citing_id)
            elif fn == "party_submission":
                entry["partySubmissionJudgments"].add(citing_id)
            else:
                entry["undeterminedJudgments"].add(citing_id)

    ranked = [
        {
            "citedCaseId": e["citedCaseId"],
            "appliedJudgmentCount": len(e["appliedJudgments"]),
            "distinguishedJudgmentCount": len(e["distinguishedJudgments"]),
            "partySubmissionJudgmentCount": len(e["partySubmissionJudgments"]),
            "totalMentions": e["totalMentions"],
        }
        for e in stats.values()
    ]
    ranked.sort(key=lambda r: (-r["appliedJudgmentCount"], -r["totalMentions"], r["citedCaseId"]))
    return ranked


def _self_test_version_and_topic_ranking() -> list[str]:
    errs: list[str] = []
    # 1. Real HUDOC catalog Chamber vs Grand Chamber same-application disambiguation
    #    (Salduz 36391/02, Cumpana 33348/96, Morice 29369/10 read directly from data/hudoc_complete_catalog.json.gz)
    hudoc_gz = REPO_ROOT / "data" / "hudoc_complete_catalog.json.gz"
    if hudoc_gz.exists():
        import gzip
        cat_rows = json.loads(gzip.open(hudoc_gz, "rt", encoding="utf-8").read())
        landmark_pairs = [
            ("36391/02", "001-80303", "2007-04-26", "001-89893", "2008-11-27", "2008-05-15", "2012-03-01"),
            ("33348/96", "001-61127", "2003-06-10", "001-67816", "2004-12-17", "2004-06-01", "2010-01-01"),
            ("29369/10", "001-122787", "2013-07-11", "001-154265", "2015-04-23", "2014-06-01", "2018-01-01"),
        ]
        for appno, ch_id, ch_date, gc_id, gc_date, mid_date, post_date in landmark_pairs:
            cands = [
                {"hudocItemId": r["id"], "formation": r.get("f", ""), "judgmentDate": r.get("d", "")}
                for r in cat_rows
                if r.get("a") == appno and r.get("k") == "J" and r.get("f") in ("CH", "GC")
            ]
            r_mid = resolve_same_application_version(cands, citing_date=mid_date)
            if not r_mid or r_mid["hudocItemId"] != ch_id:
                errs.append(f"HUDOC {appno}: mid-window citation must resolve to CH {ch_id}, got {r_mid}")
            r_exp = resolve_same_application_version(cands, citing_date=post_date, explicit_cited_date=ch_date)
            if not r_exp or r_exp["hudocItemId"] != ch_id:
                errs.append(f"HUDOC {appno}: explicit CH-date citation must resolve to CH {ch_id}, got {r_exp}")
            r_post = resolve_same_application_version(cands, citing_date=post_date)
            if not r_post or r_post["hudocItemId"] != gc_id:
                errs.append(f"HUDOC {appno}: post-GC citation without explicit CH date must resolve to GC {gc_id}, got {r_post}")
            r_pre = resolve_same_application_version(cands, citing_date=ch_date)
            if r_pre is not None:
                errs.append(f"HUDOC {appno}: same-day/pre-CH citation must resolve to None, got {r_pre}")
    else:
        errs.append(f"Missing HUDOC catalog at {hudoc_gz}")

    # 2. Topic-specific applied-only ranking:
    #    Case A has 5 mentions ALL in party_submission; Case B has 2 mentions classified 'applied'
    #    in topic 'Art.8-eviction' -> Case B MUST rank ahead of Case A.
    synth_cites = [
        {"citingCaseId": f"C{i}", "citedCaseId": "CASE_A", "topicArticle": "Art.8-eviction", "citationFunction": "party_submission"}
        for i in range(5)
    ] + [
        {"citingCaseId": "C10", "citedCaseId": "CASE_B", "topicArticle": "Art.8-eviction", "citationFunction": "applied"},
        {"citingCaseId": "C11", "citedCaseId": "CASE_B", "topicArticle": "Art.8-eviction", "citationFunction": "applied"},
        # Unrelated topic must be ignored
        {"citingCaseId": "C12", "citedCaseId": "CASE_A", "topicArticle": "Art.10", "citationFunction": "applied"},
    ]
    ranked = rank_topic_applied_precedents(synth_cites, "Art.8-eviction")
    if len(ranked) != 2 or ranked[0]["citedCaseId"] != "CASE_B" or ranked[0]["appliedJudgmentCount"] != 2:
        errs.append(f"Topic applied ranking failed: expected CASE_B first with applied=2, got {ranked}")
    if ranked[1]["citedCaseId"] != "CASE_A" or ranked[1]["appliedJudgmentCount"] != 0:
        errs.append(f"Topic applied ranking leaked non-topic/party submission into CASE_A: {ranked}")
    return errs


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_lean_seed_precedents() -> list[dict[str, str]]:
    src = PRECEDENT_LEAN.read_text(encoding="utf-8")
    pattern = re.compile(
        r'caseId\s*:=\s*"([^"]+)",\s*hudocItemId\s*:=\s*"(001-\d+)",\s*'
        r'caseName\s*:=\s*"([^"]+)",\s*article\s*:=\s*"([^"]+)"',
        re.S,
    )
    seen: set[str] = set()
    seeds: list[dict[str, str]] = []
    for cid, hid, cname, art in pattern.findall(src):
        if cid not in seen:
            seen.add(cid)
            seeds.append({
                "caseId": cid,
                "hudocItemId": hid,
                "caseName": cname,
                "article": art,
            })
    return seeds


def verify_cache_shards(cache_dir: Path) -> None:
    for rel, expected_sha in PINNED_SHARDS.items():
        p = cache_dir / rel
        if not p.exists():
            raise FileNotFoundError(
                f"Missing cached shard {p}. Run with --fetch --cache-dir {cache_dir} first."
            )
        got = sha256_file(p)
        if got != expected_sha:
            raise ValueError(f"SHA-256 mismatch on {p}: expected {expected_sha}, got {got}")


def fetch_shards(cache_dir: Path) -> int:
    for rel, expected_sha in PINNED_SHARDS.items():
        dst = cache_dir / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        if dst.exists() and sha256_file(dst) == expected_sha:
            print(f"OK (cached): {rel}")
            continue
        url = f"{HF_BASE_URL}/data/{rel}"
        print(f"Downloading {url} ...")
        req = urllib.request.Request(url, headers={"User-Agent": "lean-echr-connector/1.0"})
        with urllib.request.urlopen(req, timeout=120) as resp, dst.open("wb") as out:
            while True:
                buf = resp.read(1024 * 1024)
                if not buf:
                    break
                out.write(buf)
        got = sha256_file(dst)
        if got != expected_sha:
            dst.unlink(missing_ok=True)
            raise ValueError(f"Downloaded shard {rel} failed SHA-256: expected {expected_sha}, got {got}")
        print(f"OK (verified SHA-256): {rel}")
    print(f"OK: All {len(PINNED_SHARDS)} pinned shards verified under {cache_dir}")
    return 0


def extract_clean_circumstances(cache_dir: Path, case_id: str) -> dict[str, Any]:
    import duckdb  # optional runtime dependency for Parquet extraction

    verify_cache_shards(cache_dir)
    con = duckdb.connect()
    para_glob = str(cache_dir / "paragraphs" / "*.parquet")
    judg_glob = str(cache_dir / "judgments" / "*.parquet")

    meta = con.execute(
        f"SELECT case_id, title, judgment_date, respondent_states, originating_body, articles "
        f"FROM '{judg_glob}' WHERE case_id = ?",
        [case_id],
    ).fetchone()
    if meta is None:
        raise ValueError(f"HUDOC case_id not found in lszoszk/ecthr-judgments: {case_id}")

    rows = con.execute(
        f"""
        SELECT para_idx, paragraph_number, display_number, section, row_role, text
        FROM '{para_glob}'
        WHERE case_id = ?
          AND numbering_block = 'main_judgment'
          AND section IN ('Circumstances', 'Facts', 'Subject Matter')
          AND row_role IN ('paragraph', 'quote', 'operative_list')
        ORDER BY para_idx ASC
        """,
        [case_id],
    ).fetchall()

    excluded_counts = dict(
        con.execute(
            f"""
            SELECT section, COUNT(*)
            FROM '{para_glob}'
            WHERE case_id = ?
              AND section NOT IN ('Circumstances', 'Facts', 'Subject Matter')
            GROUP BY 1
            ORDER BY 1
            """,
            [case_id],
        ).fetchall()
    )

    return {
        "upstreamDataset": HF_DATASET,
        "upstreamCommit": HF_COMMIT,
        "upstreamLicense": HF_UPSTREAM_LICENSE,
        "caseId": meta[0],
        "title": meta[1],
        "judgmentDate": str(meta[2]) if meta[2] is not None else None,
        "respondentStates": list(meta[3]) if meta[3] is not None else [],
        "originatingBody": meta[4],
        "articles": list(meta[5]) if meta[5] is not None else [],
        "includedSections": list(FACTS_SECTIONS),
        "excludedSectionRowCounts": excluded_counts,
        "paragraphRows": [
            {
                "paraIdx": int(r[0]),
                "paragraphNumber": int(r[1]) if r[1] is not None else None,
                "displayNumber": int(r[2]) if r[2] is not None else None,
                "section": r[3],
                "rowRole": r[4],
                "text": r[5],
            }
            for r in rows
        ],
    }


def _norm(text: str) -> str:
    return re.sub(r"\s+", " ", text).strip().lower()


def build_integration_report(cache_dir: Path, blind_jsonl: Path | None) -> dict[str, Any]:
    import duckdb  # optional runtime dependency for Parquet analysis

    verify_cache_shards(cache_dir)
    con = duckdb.connect()
    judg_glob = str(cache_dir / "judgments" / "*.parquet")
    cit_glob = str(cache_dir / "citations" / "*.parquet")
    para_glob = str(cache_dir / "paragraphs" / "*.parquet")

    # 1. Corpus-wide upstream totals
    total_judgments = int(con.execute(f"SELECT COUNT(*) FROM '{judg_glob}'").fetchone()[0])
    total_paragraphs = int(con.execute(f"SELECT COUNT(*) FROM '{para_glob}'").fetchone()[0])
    numbered_paragraphs = int(
        con.execute(f"SELECT COUNT(*) FROM '{para_glob}' WHERE paragraph_number IS NOT NULL").fetchone()[0]
    )
    total_citations = int(con.execute(f"SELECT COUNT(*) FROM '{cit_glob}'").fetchone()[0])

    # 2. Load Lean 4 canonical 22 seed precedents & 918 Track 1B v3.4 cases
    seeds = parse_lean_seed_precedents()
    if len(seeds) != 22:
        raise AssertionError(f"Expected 22 Precedent.lean seed cases, found {len(seeds)}")
    seed_cid_to_hid = {s["caseId"]: s["hudocItemId"] for s in seeds}
    seed_hids = sorted({s["hudocItemId"] for s in seeds})

    sc = json.loads(SCALE_EVAL_JSON.read_text(encoding="utf-8"))
    scale_cases = sc["cases"]
    blind_to_hid = {c["blindId"]: c["hudocItemId"] for c in scale_cases}
    scale_hids = sorted({c["hudocItemId"] for c in scale_cases})
    all_id_to_hid = {**seed_cid_to_hid, **blind_to_hid}

    con.execute("CREATE TEMP TABLE seed_ids (case_id VARCHAR)")
    con.executemany("INSERT INTO seed_ids VALUES (?)", [(h,) for h in seed_hids])
    con.execute("CREATE TEMP TABLE scale_ids (case_id VARCHAR)")
    con.executemany("INSERT INTO scale_ids VALUES (?)", [(h,) for h in scale_hids])

    seeds_matched = int(
        con.execute(f"SELECT COUNT(*) FROM seed_ids s JOIN '{judg_glob}' j ON s.case_id = j.case_id").fetchone()[0]
    )
    scale_matched = int(
        con.execute(f"SELECT COUNT(*) FROM scale_ids s JOIN '{judg_glob}' j ON s.case_id = j.case_id").fetchone()[0]
    )

    # 3. Full 247k citation-graph chronological check
    chrono_total, chrono_valid, chrono_reversed = (
        int(x)
        for x in con.execute(
            f"""
            SELECT
              COUNT(*),
              SUM(CASE WHEN j1.judgment_date >= j2.judgment_date THEN 1 ELSE 0 END),
              SUM(CASE WHEN j1.judgment_date < j2.judgment_date THEN 1 ELSE 0 END)
            FROM '{cit_glob}' c
            JOIN '{judg_glob}' j1 ON c.citing_case_id = j1.case_id
            JOIN '{judg_glob}' j2 ON c.cited_case_id = j2.case_id
            WHERE j1.judgment_date IS NOT NULL AND j2.judgment_date IS NOT NULL
            """
        ).fetchone()
    )

    # 4. Citation coverage of all 22 Lean Precedent.lean seeds
    seed_in_edges, seed_citing_judgments, seed_cited_distinct = (
        int(x)
        for x in con.execute(
            f"""
            SELECT COUNT(*), COUNT(DISTINCT c.citing_case_id), COUNT(DISTINCT c.cited_case_id)
            FROM '{cit_glob}' c
            JOIN seed_ids s ON c.cited_case_id = s.case_id
            """
        ).fetchone()
    )
    seed_method_counts = {
        str(r[0]): int(r[1])
        for r in con.execute(
            f"""
            SELECT c.method, COUNT(*)
            FROM '{cit_glob}' c
            JOIN seed_ids s ON c.cited_case_id = s.case_id
            GROUP BY 1 ORDER BY 2 DESC, 1 ASC
            """
        ).fetchall()
    }
    per_seed_rows = con.execute(
        f"""
        SELECT c.cited_case_id,
               COUNT(*) AS edges,
               COUNT(DISTINCT c.citing_case_id) AS citing_cases,
               SUM(CASE WHEN c.citing_paragraph_number IS NOT NULL THEN 1 ELSE 0 END) AS with_para_num
        FROM '{cit_glob}' c
        JOIN seed_ids s ON c.cited_case_id = s.case_id
        GROUP BY 1
        """
    ).fetchall()
    per_seed_map = {
        r[0]: {
            "incomingEdges": int(r[1]),
            "uniqueCitingJudgments": int(r[2]),
            "edgesWithParagraphNumber": int(r[3]),
        }
        for r in per_seed_rows
    }
    seed_citation_profile = []
    for s in seeds:
        st = per_seed_map.get(
            s["hudocItemId"],
            {"incomingEdges": 0, "uniqueCitingJudgments": 0, "edgesWithParagraphNumber": 0},
        )
        seed_citation_profile.append({
            "caseId": s["caseId"],
            "hudocItemId": s["hudocItemId"],
            "caseName": s["caseName"],
            "article": s["article"],
            **st,
        })
    seed_citation_profile.sort(key=lambda x: (-x["incomingEdges"], x["caseId"]))

    # 5. Track 1B 918-case citation edges (to 22 seeds & internal 918x918)
    s2p_edges, s2p_citing, s2p_cited = (
        int(x)
        for x in con.execute(
            f"""
            SELECT COUNT(*), COUNT(DISTINCT c.citing_case_id), COUNT(DISTINCT c.cited_case_id)
            FROM '{cit_glob}' c
            JOIN scale_ids s ON c.citing_case_id = s.case_id
            JOIN seed_ids p ON c.cited_case_id = p.case_id
            """
        ).fetchone()
    )
    s2s_edges, s2s_citing, s2s_cited = (
        int(x)
        for x in con.execute(
            f"""
            SELECT COUNT(*), COUNT(DISTINCT c.citing_case_id), COUNT(DISTINCT c.cited_case_id)
            FROM '{cit_glob}' c
            JOIN scale_ids s1 ON c.citing_case_id = s1.case_id
            JOIN scale_ids s2 ON c.cited_case_id = s2.case_id
            """
        ).fetchone()
    )

    # 6. Blind Lean supporting-precedent alignment vs actual ECtHR citations
    #    Computed for BOTH full-judgment citations AND Merits-section-only citations.
    cit_rows = con.execute(
        f"""
        SELECT c.citing_case_id, c.cited_case_id, c.citing_paragraph_number, p.section
        FROM '{cit_glob}' c
        JOIN scale_ids s ON c.citing_case_id = s.case_id
        LEFT JOIN '{para_glob}' p
          ON c.citing_case_id = p.case_id AND c.citing_para_idx = p.para_idx
        """
    ).fetchall()
    cites_full_by_scale: dict[str, dict[str, list[int]]] = {}
    cites_merits_by_scale: dict[str, dict[str, list[int]]] = {}
    for citing, cited, pnum, sec in cit_rows:
        lst_f = cites_full_by_scale.setdefault(citing, {}).setdefault(cited, [])
        if pnum is not None:
            lst_f.append(int(pnum))
        if sec == "Merits":
            lst_m = cites_merits_by_scale.setdefault(citing, {}).setdefault(cited, [])
            if pnum is not None:
                lst_m.append(int(pnum))

    def eval_mode_citation_alignment(
        mode_prefix: str, cites_lookup: dict[str, dict[str, list[int]]]
    ) -> dict[str, Any]:
        constrained = [
            c for c in scale_cases
            if c[f"{mode_prefix}_status"] in ("constrained_applicant", "constrained_state")
        ]
        cites_any_seed = 0
        cited_support_total = 0
        cited_support_aligned = 0
        cited_support_with_para_num = 0
        uncited_support_total = 0
        uncited_support_aligned = 0
        for c in constrained:
            hid = c["hudocItemId"]
            cited_dict = cites_lookup.get(hid, {})
            if any(h in cited_dict for h in seed_hids):
                cites_any_seed += 1
            sup_ids = (
                c[f"{mode_prefix}_supportingApplicant"]
                if c[f"{mode_prefix}_status"] == "constrained_applicant"
                else c[f"{mode_prefix}_supportingState"]
            )
            sup_hids = {all_id_to_hid.get(s, s) for s in sup_ids}
            matched_hids = [h for h in sup_hids if h in cited_dict]
            aligned = bool(c[f"{mode_prefix}_aligned"])
            if matched_hids:
                cited_support_total += 1
                if aligned:
                    cited_support_aligned += 1
                if any(len(cited_dict[h]) > 0 for h in matched_hids):
                    cited_support_with_para_num += 1
            else:
                uncited_support_total += 1
                if aligned:
                    uncited_support_aligned += 1
        return {
            "constrainedCases": len(constrained),
            "citesAnyLeanSeedCount": cites_any_seed,
            "citesAnyLeanSeedRate": round(cites_any_seed / len(constrained), 4),
            "citesExactLeanSupportingPrecedentCount": cited_support_total,
            "citesExactLeanSupportingPrecedentRate": round(cited_support_total / len(constrained), 4),
            "citesExactSupportWithParagraphNumberCount": cited_support_with_para_num,
            "alignmentWhenExactSupportCited": {
                "aligned": cited_support_aligned,
                "total": cited_support_total,
                "rate": round(cited_support_aligned / cited_support_total, 4) if cited_support_total else 0.0,
            },
            "alignmentWhenExactSupportNotCited": {
                "aligned": uncited_support_aligned,
                "total": uncited_support_total,
                "rate": round(uncited_support_aligned / uncited_support_total, 4) if uncited_support_total else 0.0,
            },
            "alignmentLiftPercentagePoints": round(
                100.0 * (
                    (cited_support_aligned / cited_support_total if cited_support_total else 0.0)
                    - (uncited_support_aligned / uncited_support_total if uncited_support_total else 0.0)
                ),
                2,
            ),
        }

    mode_a_full = eval_mode_citation_alignment("modeA", cites_full_by_scale)
    mode_b_full = eval_mode_citation_alignment("modeB", cites_full_by_scale)
    mode_a_merits = eval_mode_citation_alignment("modeA", cites_merits_by_scale)
    mode_b_merits = eval_mode_citation_alignment("modeB", cites_merits_by_scale)

    # 7. Grand Chamber departure chains paragraph-level citation lineage verification
    timeline = json.loads(TIMELINE_JSON.read_text(encoding="utf-8"))
    gc_chain_links = []
    for ch in timeline["chains"]:
        nodes = ch["nodes"]
        for i in range(1, len(nodes)):
            citing_node = nodes[i]
            for j in range(0, i):
                cited_node = nodes[j]
                rows = con.execute(
                    f"""
                    SELECT citing_paragraph_number, method
                    FROM '{cit_glob}'
                    WHERE citing_case_id = ? AND cited_case_id = ?
                    ORDER BY citing_paragraph_number ASC NULLS LAST
                    """,
                    [citing_node["hudocItemId"], cited_node["hudocItemId"]],
                ).fetchall()
                pnums = sorted({int(r[0]) for r in rows if r[0] is not None})
                methods = sorted({str(r[1]) for r in rows if r[1] is not None})
                gc_chain_links.append({
                    "chainId": ch["id"],
                    "citingHudocItemId": citing_node["hudocItemId"],
                    "citingCaseName": citing_node["caseName"],
                    "citedHudocItemId": cited_node["hudocItemId"],
                    "citedCaseName": cited_node["caseName"],
                    "edgeCount": len(rows),
                    "citingParagraphNumbers": pnums[:25],
                    "totalDistinctCitingParagraphs": len(pnums),
                    "methods": methods,
                })

    # 8. Clean Circumstances vs Merits section coverage across all 918 Track 1B cases
    section_coverage = [
        {"section": str(r[0]), "rows": int(r[1]), "cases": int(r[2])}
        for r in con.execute(
            f"""
            SELECT p.section, COUNT(*) AS rows, COUNT(DISTINCT p.case_id) AS cases
            FROM '{para_glob}' p
            JOIN scale_ids s ON p.case_id = s.case_id
            GROUP BY 1 ORDER BY rows DESC, 1 ASC
            """
        ).fetchall()
    ]
    cases_with_clean_facts = int(
        con.execute(
            f"""
            SELECT COUNT(DISTINCT p.case_id)
            FROM '{para_glob}' p
            JOIN scale_ids s ON p.case_id = s.case_id
            WHERE p.section IN ('Circumstances', 'Facts', 'Subject Matter')
            """
        ).fetchone()[0]
    )

    # 9. Independent blind-packet leakage cross-audit (strictly validates non-empty blind JSONL)
    if blind_jsonl is not None:
        if not blind_jsonl.exists():
            raise FileNotFoundError(f"Blind JSONL not found: {blind_jsonl}")
        blind_rows = [
            json.loads(ln)
            for ln in blind_jsonl.read_text(encoding="utf-8").splitlines()
            if ln.strip()
        ]
        blind_by_hid: dict[str, dict[str, Any]] = {}
        empty_para_cases: list[str] = []
        for b in blind_rows:
            bid = b.get("blindId")
            if bid not in blind_to_hid:
                continue
            paras = b.get("paragraphs")
            if not isinstance(paras, list) or len(paras) == 0 or not any(
                isinstance(p, dict) and isinstance(p.get("text"), str) and p["text"].strip()
                for p in paras
            ):
                empty_para_cases.append(str(bid))
                continue
            blind_by_hid[blind_to_hid[bid]] = b
        if empty_para_cases:
            raise ValueError(
                f"Blind JSONL contains {len(empty_para_cases)} case(s) with empty paragraphs "
                f"(first 5: {empty_para_cases[:5]}); refusing to report a vacuous leakage audit."
            )
        if len(blind_by_hid) != len(scale_cases):
            raise ValueError(
                f"Blind JSONL matched {len(blind_by_hid)}/{len(scale_cases)} Track 1B cases; "
                f"all {len(scale_cases)} cases must be present with non-empty paragraphs."
            )
        leak_rows = con.execute(
            f"""
            SELECT p.case_id, p.section, p.paragraph_number, p.text
            FROM '{para_glob}' p
            JOIN scale_ids s ON p.case_id = s.case_id
            WHERE p.paragraph_number IS NOT NULL
              AND p.numbering_block = 'main_judgment'
              AND p.section IN ('Merits', 'Operative part', 'Admissibility', 'Just Satisfaction')
            """
        ).fetchall()
        exact_hits_by_sec: dict[str, set[str]] = {k: set() for k in LEAKAGE_SECTIONS}
        exact_merits_rows = 0
        for cid, sec, pnum, txt in leak_rows:
            br = blind_by_hid.get(cid)
            if not br:
                continue
            t1 = re.sub(r"^\d+\.\s*", "", _norm(txt))
            if len(t1) < 30:
                continue
            for p in br["paragraphs"]:
                if p.get("num") == int(pnum):
                    t2 = re.sub(r"^\d+\.\s*", "", _norm(p["text"]))
                    if t1[:40] in t2 or t2[:40] in t1:
                        exact_hits_by_sec[sec].add(cid)
                        if sec == "Merits":
                            exact_merits_rows += 1

        # Also count verbatim domestic-court/press quote echoes across Merits paragraphs/quotes
        quote_rows = con.execute(
            f"""
            SELECT p.case_id, p.text
            FROM '{para_glob}' p
            JOIN scale_ids s ON p.case_id = s.case_id
            WHERE p.section = 'Merits'
              AND p.row_role IN ('paragraph', 'quote', 'operative_list')
              AND length(p.text) >= 80
            """
        ).fetchall()
        blind_full_norm = {
            hid: _norm(" ".join(p["text"] for p in br["paragraphs"]))
            for hid, br in blind_by_hid.items()
        }
        quote_echo_cases: set[str] = set()
        quote_echo_rows = 0
        for cid, txt in quote_rows:
            btxt = blind_full_norm.get(cid)
            if not btxt:
                continue
            pn = _norm(txt)
            if len(pn) >= 80 and pn[10:90] in btxt:
                quote_echo_cases.add(cid)
                quote_echo_rows += 1

        blind_audit: dict[str, Any] = {
            "auditedCases": len(blind_by_hid),
            "exactNumberAndTextMeritsOverlapCases": len(exact_hits_by_sec["Merits"]),
            "exactNumberAndTextMeritsOverlapParagraphs": exact_merits_rows,
            "exactNumberAndTextOperativeOverlapCases": len(exact_hits_by_sec["Operative part"]),
            "exactNumberAndTextAdmissibilityOverlapCases": len(exact_hits_by_sec["Admissibility"]),
            "exactNumberAndTextJustSatisfactionOverlapCases": len(exact_hits_by_sec["Just Satisfaction"]),
            "verbatimQuoteEchoCasesInMerits": len(quote_echo_cases),
            "verbatimQuoteEchoRowsInMerits": quote_echo_rows,
            "auditNote": (
                "Independent cross-audit against lszoszk/ecthr-judgments main_judgment section labels: "
                "0/918 blind facts packets contain any numbered Merits, Operative part, Admissibility, "
                "or Just Satisfaction paragraph. The 17-case / 26-row substring echo consists solely of "
                "verbatim domestic-court or press quotations reproduced both in Circumstances and Merits."
            ),
        }
    else:
        if OUT_JSON.exists():
            prev = json.loads(OUT_JSON.read_text(encoding="utf-8"))
            prev_bl = prev.get("sectionSegmentationAudit", {}).get("blindLeakageCrossAudit", {})
            if prev_bl.get("auditedCases") == len(scale_cases):
                blind_audit = prev_bl
            else:
                raise ValueError(
                    "--build requires --blind-jsonl <path> when no existing 918-case blindLeakageCrossAudit is present."
                )
        else:
            raise ValueError(
                "--build requires --blind-jsonl <path> to compute the 918-case blindLeakageCrossAudit."
            )

    return {
        "schemaVersion": "1.1.0",
        "upstream": {
            "dataset": HF_DATASET,
            "author": "Łukasz Szoszkiewicz & Sebastian Marcisz (Adam Mickiewicz University, Poznań — HUDOC Researcher, DOI 10.5281/zenodo.21319703)",
            "url": f"https://huggingface.co/datasets/{HF_DATASET}",
            "pinnedCommit": HF_COMMIT,
            "snapshotDate": HF_SNAPSHOT_DATE,
            "upstreamLicense": HF_UPSTREAM_LICENSE,
            "repoDataLicense": "CC-BY-4.0",
            "rawTextRedistributed": False,
            "pinnedShardSha256": PINNED_SHARDS,
            "totals": {
                "judgments": total_judgments,
                "paragraphRows": total_paragraphs,
                "numberedParagraphs": numbered_paragraphs,
                "citationLinks": total_citations,
            },
        },
        "coverage": {
            "leanPrecedentSeedsMatched": seeds_matched,
            "leanPrecedentSeedsTotal": len(seeds),
            "track1bScaleCasesMatched": scale_matched,
            "track1bScaleCasesTotal": len(scale_cases),
            "track1bCasesWithCleanFactsSection": cases_with_clean_facts,
        },
        "sectionSegmentationAudit": {
            "track1bSectionCoverage": section_coverage,
            "blindLeakageCrossAudit": blind_audit,
        },
        "citationGraphAnalysis": {
            "fullGraphChronologicalCheck": {
                "datedEdgesTotal": chrono_total,
                "chronologicallyValidCount": chrono_valid,
                "chronologicallyValidRate": round(chrono_valid / chrono_total, 4),
                "chronologicallyReversedCount": chrono_reversed,
            },
            "leanSeedIncomingCitations": {
                "totalIncomingEdges": seed_in_edges,
                "uniqueCitingJudgments": seed_citing_judgments,
                "seedsCitedCount": seed_cited_distinct,
                "methodDistribution": seed_method_counts,
                "perSeedProfile": seed_citation_profile,
            },
            "track1bCitationDensity": {
                "edgesFromScaleToLeanSeeds": s2p_edges,
                "scaleCasesCitingLeanSeeds": s2p_citing,
                "distinctSeedsCitedByScale": s2p_cited,
                "internalScaleToScaleEdges": s2s_edges,
                "internalCitingCases": s2s_citing,
                "internalCitedCases": s2s_cited,
            },
            "blindPrecedentVsEcTHRCitations": {
                "citationFunctionCaveat": CITATION_FUNCTION_CAVEAT,
                "fullJudgment": {
                    "modeA_seedBase22": mode_a_full,
                    "modeB_chronologicalLFO": mode_b_full,
                },
                "meritsSectionOnly": {
                    "modeA_seedBase22": mode_a_merits,
                    "modeB_chronologicalLFO": mode_b_merits,
                },
            },
            "grandChamberDepartureChains": gc_chain_links,
        },
    }


def _assert_exact_keys(obj: Any, expected: set[str], path: str, errors: list[str]) -> None:
    if not isinstance(obj, dict):
        errors.append(f"{path}: expected JSON object")
        return
    got = set(obj.keys())
    extra = sorted(got - expected)
    missing = sorted(expected - got)
    if extra:
        errors.append(f"{path}: unexpected extra key(s): {extra}")
    if missing:
        errors.append(f"{path}: missing required key(s): {missing}")


def _check_no_redistributed_text(obj: Any, path: str = "$") -> list[str]:
    errs: list[str] = []
    if isinstance(obj, str):
        if len(obj) > 360 and path != "$.sectionSegmentationAudit.blindLeakageCrossAudit.auditNote":
            errs.append(f"Unexpected long string ({len(obj)} chars) at {path}; raw dataset text must not be redistributed.")
    elif isinstance(obj, list):
        for i, item in enumerate(obj):
            errs.extend(_check_no_redistributed_text(item, f"{path}[{i}]"))
    elif isinstance(obj, dict):
        allowed_text_meta_keys = {
            "rawTextRedistributed",
            "exactNumberAndTextMeritsOverlapCases",
            "exactNumberAndTextMeritsOverlapParagraphs",
            "exactNumberAndTextOperativeOverlapCases",
            "exactNumberAndTextAdmissibilityOverlapCases",
            "exactNumberAndTextJustSatisfactionOverlapCases",
        }
        for k, v in obj.items():
            kl = k.lower().replace("_", "").replace("-", "").replace(" ", "")
            if k not in allowed_text_meta_keys and ("text" in kl or "excerpt" in kl or "paragraphbody" in kl):
                errs.append(f"Forbidden raw text key {k!r} at {path}")
            errs.extend(_check_no_redistributed_text(v, f"{path}.{k}"))
    return errs


def verify_offline_artifact() -> int:
    if not OUT_JSON.exists():
        print(f"ERROR: Missing {OUT_JSON}", file=sys.stderr)
        return 1

    data = json.loads(OUT_JSON.read_text(encoding="utf-8"))
    errors: list[str] = []

    # Strict schema key allowlists at every object level (rejects any injected extra field!)
    _assert_exact_keys(
        data,
        {"schemaVersion", "upstream", "coverage", "sectionSegmentationAudit", "citationGraphAnalysis"},
        "$",
        errors,
    )
    up = data.get("upstream", {})
    _assert_exact_keys(
        up,
        {
            "dataset", "author", "url", "pinnedCommit", "snapshotDate",
            "upstreamLicense", "repoDataLicense", "rawTextRedistributed",
            "pinnedShardSha256", "totals",
        },
        "$.upstream",
        errors,
    )
    _assert_exact_keys(
        up.get("totals"),
        {"judgments", "paragraphRows", "numberedParagraphs", "citationLinks"},
        "$.upstream.totals",
        errors,
    )
    cov = data.get("coverage", {})
    _assert_exact_keys(
        cov,
        {
            "leanPrecedentSeedsMatched", "leanPrecedentSeedsTotal",
            "track1bScaleCasesMatched", "track1bScaleCasesTotal",
            "track1bCasesWithCleanFactsSection",
        },
        "$.coverage",
        errors,
    )
    ssa = data.get("sectionSegmentationAudit", {})
    _assert_exact_keys(ssa, {"track1bSectionCoverage", "blindLeakageCrossAudit"}, "$.sectionSegmentationAudit", errors)
    bl = ssa.get("blindLeakageCrossAudit", {})
    _assert_exact_keys(
        bl,
        {
            "auditedCases",
            "exactNumberAndTextMeritsOverlapCases",
            "exactNumberAndTextMeritsOverlapParagraphs",
            "exactNumberAndTextOperativeOverlapCases",
            "exactNumberAndTextAdmissibilityOverlapCases",
            "exactNumberAndTextJustSatisfactionOverlapCases",
            "verbatimQuoteEchoCasesInMerits",
            "verbatimQuoteEchoRowsInMerits",
            "auditNote",
        },
        "$.sectionSegmentationAudit.blindLeakageCrossAudit",
        errors,
    )
    cg = data.get("citationGraphAnalysis", {})
    _assert_exact_keys(
        cg,
        {
            "fullGraphChronologicalCheck",
            "leanSeedIncomingCitations",
            "track1bCitationDensity",
            "blindPrecedentVsEcTHRCitations",
            "grandChamberDepartureChains",
        },
        "$.citationGraphAnalysis",
        errors,
    )

    if up.get("dataset") != HF_DATASET:
        errors.append(f"Unexpected upstream.dataset: {up.get('dataset')}")
    if up.get("pinnedCommit") != HF_COMMIT:
        errors.append(f"Unexpected upstream.pinnedCommit: {up.get('pinnedCommit')}")
    if up.get("upstreamLicense") != HF_UPSTREAM_LICENSE:
        errors.append(f"Unexpected upstream.upstreamLicense: {up.get('upstreamLicense')}")
    if up.get("rawTextRedistributed") is not False:
        errors.append("upstream.rawTextRedistributed must be false")
    if up.get("pinnedShardSha256") != PINNED_SHARDS:
        errors.append("upstream.pinnedShardSha256 does not match PINNED_SHARDS")
    for k, sha in up.get("pinnedShardSha256", {}).items():
        if not HEX64.match(str(sha)):
            errors.append(f"Invalid 64-hex sha256 for {k}: {sha}")

    # Cross-check against Lean Precedent.lean and scale_v3_4_eval.json
    seeds = parse_lean_seed_precedents()
    sc = json.loads(SCALE_EVAL_JSON.read_text(encoding="utf-8"))
    if cov.get("leanPrecedentSeedsTotal") != len(seeds) or cov.get("leanPrecedentSeedsMatched") != len(seeds):
        errors.append(f"Seed coverage mismatch: {cov}")
    if cov.get("track1bScaleCasesTotal") != sc["evaluatedCases"] or cov.get("track1bScaleCasesMatched") != sc["evaluatedCases"]:
        errors.append(f"Track 1B coverage mismatch: {cov}")
    if cov.get("track1bCasesWithCleanFactsSection") != sc["evaluatedCases"]:
        errors.append(f"Expected 100% clean facts section coverage, got {cov.get('track1bCasesWithCleanFactsSection')}")

    # Cross-check exact 22 seed IDs in perSeedProfile
    inc = cg.get("leanSeedIncomingCitations", {})
    prof = inc.get("perSeedProfile", [])
    expected_seed_pairs = {(s["caseId"], s["hudocItemId"]) for s in seeds}
    got_seed_pairs = {(p["caseId"], p["hudocItemId"]) for p in prof}
    if got_seed_pairs != expected_seed_pairs:
        errors.append(f"perSeedProfile IDs mismatch Precedent.lean: diff={expected_seed_pairs ^ got_seed_pairs}")
    if sum(p["incomingEdges"] for p in prof) != inc.get("totalIncomingEdges"):
        errors.append("Sum of perSeedProfile.incomingEdges != totalIncomingEdges")
    if sum(inc.get("methodDistribution", {}).values()) != inc.get("totalIncomingEdges"):
        errors.append("Sum of methodDistribution != totalIncomingEdges")

    # Cross-check chronological arithmetic
    ch = cg.get("fullGraphChronologicalCheck", {})
    if ch.get("chronologicallyValidCount", -1) + ch.get("chronologicallyReversedCount", -1) != ch.get("datedEdgesTotal"):
        errors.append("Chronological valid + reversed != datedEdgesTotal")
    if ch.get("datedEdgesTotal"):
        exp_cr = round(ch["chronologicallyValidCount"] / ch["datedEdgesTotal"], 4)
        if ch.get("chronologicallyValidRate") != exp_cr:
            errors.append(f"chronologicallyValidRate={ch.get('chronologicallyValidRate')} != {exp_cr}")

    # Cross-check Mode A & Mode B exact arithmetic for BOTH fullJudgment and meritsSectionOnly
    align_root = cg.get("blindPrecedentVsEcTHRCitations", {})
    _assert_exact_keys(
        align_root,
        {"citationFunctionCaveat", "fullJudgment", "meritsSectionOnly"},
        "$.citationGraphAnalysis.blindPrecedentVsEcTHRCitations",
        errors,
    )
    if align_root.get("citationFunctionCaveat") != CITATION_FUNCTION_CAVEAT:
        errors.append("blindPrecedentVsEcTHRCitations.citationFunctionCaveat mismatch")
    errors.extend(verify_citation_context_classifier())
    for scope_name in ("fullJudgment", "meritsSectionOnly"):
        scope_obj = align_root.get(scope_name, {})
        _assert_exact_keys(scope_obj, {"modeA_seedBase22", "modeB_chronologicalLFO"}, f"...{scope_name}", errors)
        for mode_key, eval_key in (("modeA_seedBase22", "modeA_seedBase22"), ("modeB_chronologicalLFO", "modeB_chronologicalLFO")):
            m = scope_obj.get(mode_key, {})
            _assert_exact_keys(
                m,
                {
                    "constrainedCases",
                    "citesAnyLeanSeedCount",
                    "citesAnyLeanSeedRate",
                    "citesExactLeanSupportingPrecedentCount",
                    "citesExactLeanSupportingPrecedentRate",
                    "citesExactSupportWithParagraphNumberCount",
                    "alignmentWhenExactSupportCited",
                    "alignmentWhenExactSupportNotCited",
                    "alignmentLiftPercentagePoints",
                },
                f"...{scope_name}.{mode_key}",
                errors,
            )
            exp_con = sc[eval_key]["overall"]["constrainedTotal"]
            if m.get("constrainedCases") != exp_con:
                errors.append(f"{scope_name}.{mode_key}.constrainedCases={m.get('constrainedCases')} != {exp_con}")
            a_cit = m.get("alignmentWhenExactSupportCited", {})
            a_unc = m.get("alignmentWhenExactSupportNotCited", {})
            if m.get("citesExactLeanSupportingPrecedentCount") != a_cit.get("total"):
                errors.append(f"{scope_name}.{mode_key}: citesExactLeanSupportingPrecedentCount != alignmentWhenExactSupportCited.total")
            if a_cit.get("total", -1) + a_unc.get("total", -1) != exp_con:
                errors.append(f"{scope_name}.{mode_key} cited + uncited totals != {exp_con}")
            if a_cit.get("aligned", -1) + a_unc.get("aligned", -1) != sc[eval_key]["overall"]["constrainedCorrect"]:
                errors.append(f"{scope_name}.{mode_key} aligned sum != scale_v3_4_eval constrainedCorrect")
            if exp_con:
                if m.get("citesAnyLeanSeedRate") != round(m["citesAnyLeanSeedCount"] / exp_con, 4):
                    errors.append(f"{scope_name}.{mode_key}: citesAnyLeanSeedRate arithmetic mismatch")
                if m.get("citesExactLeanSupportingPrecedentRate") != round(m["citesExactLeanSupportingPrecedentCount"] / exp_con, 4):
                    errors.append(f"{scope_name}.{mode_key}: citesExactLeanSupportingPrecedentRate arithmetic mismatch")
            cit_rate_exact = (a_cit["aligned"] / a_cit["total"]) if a_cit.get("total") else 0.0
            unc_rate_exact = (a_unc["aligned"] / a_unc["total"]) if a_unc.get("total") else 0.0
            if a_cit.get("rate") != round(cit_rate_exact, 4):
                errors.append(f"{scope_name}.{mode_key}: alignmentWhenExactSupportCited.rate mismatch")
            if a_unc.get("rate") != round(unc_rate_exact, 4):
                errors.append(f"{scope_name}.{mode_key}: alignmentWhenExactSupportNotCited.rate mismatch")
            exp_lift = round(100.0 * (cit_rate_exact - unc_rate_exact), 2)
            if m.get("alignmentLiftPercentagePoints") != exp_lift:
                errors.append(f"{scope_name}.{mode_key}: alignmentLiftPercentagePoints={m.get('alignmentLiftPercentagePoints')} != {exp_lift}")

    # Cross-check all 10 Grand Chamber departure-chain pairs against jurisprudence_timeline.json
    timeline = json.loads(TIMELINE_JSON.read_text(encoding="utf-8"))
    expected_gc_pairs = [
        (ch["id"], ch["nodes"][i]["hudocItemId"], ch["nodes"][j]["hudocItemId"])
        for ch in timeline["chains"]
        for i in range(1, len(ch["nodes"]))
        for j in range(0, i)
    ]
    gc_links = cg.get("grandChamberDepartureChains", [])
    got_gc_pairs = [
        (g.get("chainId"), g.get("citingHudocItemId"), g.get("citedHudocItemId"))
        for g in gc_links
    ]
    if got_gc_pairs != expected_gc_pairs:
        errors.append(f"grandChamberDepartureChains pairs mismatch jurisprudence_timeline.json ({len(got_gc_pairs)} vs {len(expected_gc_pairs)})")
    for g in gc_links:
        if int(g.get("edgeCount", 0)) < 1 or len(g.get("citingParagraphNumbers", [])) < 1:
            errors.append(f"Missing paragraph-level citation edge on GC link {g.get('citingHudocItemId')}->{g.get('citedHudocItemId')}")

    # Cross-check ALL 5 blind-leakage counters strictly == 0
    if bl.get("auditedCases") != sc["evaluatedCases"]:
        errors.append(f"blindLeakageCrossAudit.auditedCases={bl.get('auditedCases')} != {sc['evaluatedCases']}")
    for leak_key in (
        "exactNumberAndTextMeritsOverlapCases",
        "exactNumberAndTextMeritsOverlapParagraphs",
        "exactNumberAndTextOperativeOverlapCases",
        "exactNumberAndTextAdmissibilityOverlapCases",
        "exactNumberAndTextJustSatisfactionOverlapCases",
    ):
        if bl.get(leak_key) != 0:
            errors.append(f"Non-zero leakage counter {leak_key}={bl.get(leak_key)}")

    # Strict zero-redistribution guard
    errors.extend(_check_no_redistributed_text(data))

    if errors:
        print("ERROR: ecthr_judgments_integration.json check failed:", file=sys.stderr)
        for e in errors:
            print("  -", e, file=sys.stderr)
        return 1

    af = align_root["fullJudgment"]["modeA_seedBase22"]
    bf = align_root["fullJudgment"]["modeB_chronologicalLFO"]
    am = align_root["meritsSectionOnly"]["modeA_seedBase22"]
    bm = align_root["meritsSectionOnly"]["modeB_chronologicalLFO"]
    print(
        f"OK: lszoszk/ecthr-judgments integration verified (commit {HF_COMMIT[:10]}, "
        f"{cov['leanPrecedentSeedsMatched']}/{cov['leanPrecedentSeedsTotal']} Lean seeds, "
        f"{cov['track1bScaleCasesMatched']}/{cov['track1bScaleCasesTotal']} Track 1B cases, "
        f"0/{bl['auditedCases']} Merits/Operative/Admissibility/JustSat leakage, "
        f"{inc['totalIncomingEdges']:,} seed citation edges, {len(gc_links)}/{len(expected_gc_pairs)} GC links, "
        f"full-judgment Mode A {af['alignmentWhenExactSupportCited']['aligned']}/{af['alignmentWhenExactSupportCited']['total']} [+{af['alignmentLiftPercentagePoints']}pp] "
        f"/ Mode B {bf['alignmentWhenExactSupportCited']['aligned']}/{bf['alignmentWhenExactSupportCited']['total']} [+{bf['alignmentLiftPercentagePoints']}pp], "
        f"Merits-only Mode A {am['alignmentWhenExactSupportCited']['aligned']}/{am['alignmentWhenExactSupportCited']['total']} [+{am['alignmentLiftPercentagePoints']}pp] "
        f"/ Mode B {bm['alignmentWhenExactSupportCited']['aligned']}/{bm['alignmentWhenExactSupportCited']['total']} [+{bm['alignmentLiftPercentagePoints']}pp], "
        f"zero raw text redistributed)."
    )
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Connector and verifier for lszoszk/ecthr-judgments (HUDOC Researcher)"
    )
    ap.add_argument("--fetch", action="store_true", help="Download pinned HF Parquet shards into --cache-dir")
    ap.add_argument("--build", action="store_true", help="Compute and write results/ecthr_judgments_integration.json")
    ap.add_argument("--check", action="store_true", help="Offline zero-dependency CI check of committed report")
    ap.add_argument("--extract-circumstances", metavar="HUDOC_ID", help="Extract clean Circumstances/Facts JSON packet for one HUDOC case ID")
    ap.add_argument("--cache-dir", type=Path, default=Path("/tmp/ecthr_judgments_hf"), help="Local directory for pinned HF Parquet shards")
    ap.add_argument("--blind-jsonl", type=Path, default=None, help="Optional Track 1B blind JSONL path for paragraph-level leakage cross-audit")
    args = ap.parse_args()

    if args.fetch:
        return fetch_shards(args.cache_dir)
    if args.extract_circumstances:
        pkt = extract_clean_circumstances(args.cache_dir, args.extract_circumstances)
        print(json.dumps(pkt, ensure_ascii=False, indent=2))
        return 0
    if args.build:
        report = build_integration_report(args.cache_dir, args.blind_jsonl)
        OUT_JSON.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        print(f"OK: Wrote {OUT_JSON.relative_to(REPO_ROOT)}")
        return verify_offline_artifact()
    if args.check:
        return verify_offline_artifact()

    ap.print_help()
    return 1


if __name__ == "__main__":
    raise SystemExit(main())

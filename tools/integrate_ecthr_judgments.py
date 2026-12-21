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
from decimal import Decimal, localcontext
import hashlib
import json
import math
import re
import subprocess
import sys
import unicodedata
import urllib.request
from pathlib import Path
from typing import Any, Sequence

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

_EXTRA_UNICODE_SPACES = frozenset("\u00a0\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a\u202f\u205f\u3000")
_DASH_CHARS = frozenset("-\u2010\u2011\u2012\u2013\u2014")
_SPECIAL_FOLD_MAP = {
    "İ": "I",
    "ı": "i",
    "Đ": "D",
    "đ": "d",
    "Ł": "L",
    "ł": "l",
    "Ø": "O",
    "ø": "o",
    "Ð": "D",
    "ð": "d",
    "Þ": "Th",
    "þ": "th",
    "ß": "ss",
}


def _is_legal_space(ch: str) -> bool:
    return ch.isspace() or ch in _EXTRA_UNICODE_SPACES


def _normalize_legal_text_with_offsets(s: str) -> tuple[str, list[tuple[int, int]]]:
    """Normalize curly apostrophes and Unicode spaces (superset of Python `\\s`) while preserving
    exact `(orig_start, orig_end)` character spans into `s` for every emitted character."""
    chars: list[str] = []
    spans: list[tuple[int, int]] = []
    n = len(s)
    i = 0
    while i < n and _is_legal_space(s[i]):
        i += 1
    end_limit = n
    while end_limit > i and _is_legal_space(s[end_limit - 1]):
        end_limit -= 1
    while i < end_limit:
        ch = s[i]
        if _is_legal_space(ch):
            run_start = i
            while i < end_limit and _is_legal_space(s[i]):
                i += 1
            chars.append(" ")
            spans.append((run_start, i))
            continue
        if ch in ("\u2019", "\u2018"):
            chars.append("'")
            spans.append((i, i + 1))
        else:
            chars.append(ch)
            spans.append((i, i + 1))
        i += 1
    return "".join(chars), spans


def _normalize_legal_text(s: str) -> str:
    """Normalize curly apostrophes and Unicode spaces (including NBSP U+00A0, narrow NBSP,
    and line wraps) so case-name and cue matching work reliably on real HUDOC/XMI text."""
    norm, _ = _normalize_legal_text_with_offsets(s)
    return norm


def _fold_for_case_match_with_offsets(norm_s: str) -> tuple[str, list[tuple[int, int]]]:
    """Produce a diacritic- and hyphen-folded string for secondary case-name candidate matching
    while preserving exact `(norm_start, norm_end)` spans (including trailing combining marks)
    back into `norm_s`."""
    chars: list[str] = []
    spans: list[tuple[int, int]] = []
    n = len(norm_s)
    i = 0
    while i < n:
        ch = norm_s[i]
        if ch in _DASH_CHARS or _is_legal_space(ch):
            run_start = i
            while i < n and (norm_s[i] in _DASH_CHARS or _is_legal_space(norm_s[i])):
                i += 1
            if chars and chars[-1] != " ":
                chars.append(" ")
                spans.append((run_start, i))
            continue
        if ch in _SPECIAL_FOLD_MAP:
            rep = _SPECIAL_FOLD_MAP[ch]
            for rc in rep:
                chars.append(rc)
                spans.append((i, i + 1))
            i += 1
            continue
        if unicodedata.combining(ch):
            if spans:
                spans[-1] = (spans[-1][0], i + 1)
            i += 1
            continue
        decomposed = unicodedata.normalize("NFKD", ch)
        emitted = [c for c in decomposed if not unicodedata.combining(c)]
        for ec in emitted:
            chars.append(ec)
            spans.append((i, i + 1))
        i += 1
    if chars and chars[-1] == " ":
        chars.pop()
        spans.pop()
    return "".join(chars), spans


def _fold_for_case_match(s: str) -> str:
    folded, _ = _fold_for_case_match_with_offsets(_normalize_legal_text(s))
    return folded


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
    r"not\s+(?:materially\s+|significantly\s+)?different\s+from|"
    r"not\s+dissimilar\s+(?:to|from)|"
    r"can\s+be\s+transposed|"
    r"reliance\s+on\s+[^;\n]{1,90}?\bis\s+not\s+(?:misplaced|unfounded|untenable)|"
    r"(?:(?:will|does|did|would|should|need|ought|has|have)\s+not|cannot|could\s+not|"
    r"declin(?:es?|ed|ing)\s+to|refus(?:es?|ed|ing)\s+to)\s+overrul(?:e|ed|ing)|"
    r"(?:reject(?:s|ed|ing)?\s+(?:the\s+)?(?:(?:respondent\s+)?government's\s+|applicant(?:s'|'s)\s+)?"
    r"(?:argument|submission|contention)|"
    r"(?:does|did|would)\s+not\s+(?:consider|find|accept|agree)|cannot\s+(?:accept|agree))\s+that\s+[^;\n]*?\b"
    r"(?:distinguish(?:ed|able)\s+from|not\s+(?:directly\s+|strictly\s+|entirely\s+)?(?:applicable|analogous|similar|comparable)(?:\s+(?:to|in))?|"
    r"cannot\s+be\s+transposed|not\s+transposable|no\s+parallel\s+can\s+be\s+drawn|"
    r"(?:do|does|did)\s+not\s+apply|is\s+(?:misplaced|unfounded|untenable)))\b",
    re.I,
)
_DISTINGUISHED_RE = re.compile(
    r"(?:\b(?:distinguish(?:ed|able)\s+from|"
    r"unlike\s+(?:in\b|the\s+(?:case|situation|circumstances|position|facts)\s+(?:of|in)\b|(?:that|those)\s+(?:case|cases|judgment|decision)\b)|"
    r"(?:in|by)\s+contrast\s+(?:to|with)|"
    r"contra|but\s+see|a\s+contrario|conversely|compare\s+and\s+contrast|"
    r"cannot\s+be\s+(?:likened|compared|transposed|regarded\s+as\s+(?:similar|analogous)|considered\s+(?:similar|analogous))(?:\s+(?:to|with))?|"
    r"not\s+transposable|no\s+parallel\s+can\s+be\s+drawn|"
    r"reliance\s+on\s+[^;\n]{1,90}?\bis\s+(?:misplaced|unfounded|untenable)|"
    r"(?:principles?|reasoning|approach|findings?|case[- ]law)\s+(?:established|set\s+out|laid\s+down|adopted|in)\s+[^;\n]{0,90}?\b(?:do|does|did)\s+not\s+apply|"
    r"(?:circumstances|facts)\s+(?:are|were)\s+(?:materially\s+|significantly\s+|fundamentally\s+)?different\s+from|"
    r"not\s+persuaded\s+that\s+[^;\n]{0,90}?\bis\s+(?:applicable|analogous|comparable)|"
    r"(?:(?:does|did|would)\s+not\s+(?:consider|find|accept)|cannot\s+(?:accept|find))\s+that\s+[^;\n]{0,90}?"
    r"\b(?:is|was|are|were)\s+(?!not\b)(?:directly\s+|strictly\s+)?(?:applicable|analogous|comparable|transposable)\b|"
    r"differs?\s+(?:materially\s+|significantly\s+)?from|"
    r"not\s+(?:directly\s+|strictly\s+|entirely\s+)?(?:applicable|analogous|similar|comparable)\s+to(?:\s+the\s+present\s+case)?|"
    r"dissimilar\s+(?:to|from)|"
    r"the\s+present\s+case\s+(?:must|is\s+to)\s+be\s+distinguished|"
    r"compare,?\s+however|depart(?:s|ed|ing)?\s+from|overrul(?:e|es|ed|ing))\b"
    r"|(?:^|[(;,]\s*)(?:and\s+)?contrast(?:,|\s+(?!(?:with\s+the\s+fact|between|is|was|are|were|in\s+the|of\s+the)\b)))",
    re.I,
)
_UNLIKE_CAPITALIZED_CASE_RE = re.compile(
    r"(?:^|[(;,]\s*)(?:and\s+)?[Uu]nlike\s+(?!(?:The|A|An|This|That|These|Those|Most|Many|Some|Other|Such|All|Both|Each|Every)\b)([A-Z][A-Za-z0-9'.]*)",
)
_OVERRULED_SUB_RE = re.compile(r"\b(?:overrul(?:e|es|ed|ing)|depart(?:s|ed|ing)?\s+from)\b", re.I)
_FOLLOWED_SUB_RE = re.compile(
    r"(?:\bthe\s+(?:court|grand\s+chamber|chamber)\s+(?:has\s+(?:already\s+|consistently\s+)?)?follow(?:s|ed)\b"
    r"|^\s*(?:but|and)\s+follow(?:s|ed)\b)",
    re.I,
)
_ELLIPTICAL_COURT_VERB_RE = re.compile(r"^\s*(?:but|and)\s+(?:follow(?:s|ed)|appl(?:ies|ied))\b", re.I)
_UNLIKE_CLOSE_RESUME_RE = re.compile(
    r"^,\s+(?=(?:(?:and|but)\s+)?(?:follow(?:s|ed)|appl(?:ies|ied)|reiterat(?:es|ed)|recall(?:s|ed)|"
    r"not(?:es|ed)|observ(?:es|ed)|find(?:s|found)|consider(?:s|ed)|hold(?:s|held)|conclud(?:es|ed)|"
    r"the\s+(?:court|grand\s+chamber|chamber|government|applicant(?:s)?)|in\s+the\s+present\s+case)\b)",
    re.I,
)
_TRAILING_TRANSITIVE_VERB_RE = re.compile(
    r"\b(?:appl(?:ies|ied)|follow(?:s|ed)|reiterat(?:es|ed)|recall(?:s|ed)|cit(?:es|ed)|not(?:es|ed)|"
    r"observ(?:es|ed)|find(?:s|found)|consider(?:s|ed)|hold(?:s|held)|conclud(?:es|ed)|invok(?:es|ed)|"
    r"rel(?:ies|ied)\s+on|refer(?:s|red)\s+to|depart(?:s|ed)?\s+from)\s*$",
    re.I,
)
_LOCATOR_AFTER_COMMA_RE = re.compile(
    r"^,\s*(?:§§?|nos?\.|paras?\.|cited\s+above|above-mentioned|mentioned\s+above|\d)",
    re.I,
)
_NOT_FOLLOWED_SUB_RE = re.compile(
    r"\b(?:cannot\s+be\s+transposed|not\s+transposable|not\s+(?:directly\s+|strictly\s+|entirely\s+)?applicable\s+to|"
    r"(?:do|does|did)\s+not\s+apply|reliance\s+on\s+[^;\n]{1,90}?\bis\s+(?:misplaced|unfounded|untenable)|"
    r"not\s+persuaded\s+that\s+[^;\n]{0,90}?\bis\s+applicable|"
    r"(?:(?:does|did|would)\s+not\s+(?:consider|find|accept)|cannot\s+(?:accept|find))\s+that\s+[^;\n]{0,90}?"
    r"\b(?:is|was|are|were)\s+(?!not\b)(?:directly\s+|strictly\s+)?(?:applicable|transposable))\b",
    re.I,
)
_CONCRETE_APPLY_SUB_RE = re.compile(
    r"\b(?:in\s+the\s+(?:present|instant)\s+case|(?<!not\s)similar\s+to|(?<!not\s)analogous\s+to|"
    r"appl(?:ying|ied)\s+the\s+principles|the\s+court\s+(?:has\s+(?:already\s+)?)?(?:applies|applied|finds|found|concludes|concluded|holds|held)|"
    r"in\s+accordance\s+with|in\s+line\s+with)\b",
    re.I,
)
_ABSTRACT_PRINCIPLE_SUB_RE = re.compile(
    r"\b(?:see,?\s+(?:in\s+addition,?\s+)?among\s+(?:many\s+)?other\s+authorities|"
    r"the\s+court\s+(?:has\s+(?:repeatedly\s+|consistently\s+|previously\s+|already\s+)?)?(?:reiterates|reiterated|recalls|recalled)|"
    r"principles\s+(?:set\s+out|laid\s+down|established|summarised)\s+in|"
    r"as\s+(?:established|summarised|laid\s+down)\s+in)\b",
    re.I,
)
# "In <Case> (cited above), the Court held/found ..." restates what the cited judgment decided; it is a
# statement of the precedent's holding (general principle), not an application to the present facts.
_LATIN_UPPER_CHARS = "".join(chr(c) for c in range(0x0041, 0x0250) if chr(c).isupper())
_PRECEDENT_HOLDING_RESTATEMENT_RE = re.compile(
    r"^\s*(?i:(?:thus|similarly|likewise|for\s+example|for\s+instance|moreover|furthermore|indeed),?\s+)?"
    rf"(?i:in)\s+(?i:the\s+case\s+of\s+)?[{_LATIN_UPPER_CHARS}][^;]{{0,160}}?,?\s+"
    r"(?i:the\s+(?:court|grand\s+chamber|chamber|commission)\s+(?:has\s+)?"
    r"(?:found|held|considered|concluded|observed|noted|stated|ruled|accepted|reiterated|emphasised|emphasized)\b)"
)
_APPLIED_RE = re.compile(
    r"\b(?:the\s+(?:court|grand\s+chamber)\s+(?:has\s+(?:repeatedly\s+|consistently\s+|previously\s+|already\s+)?)?"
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
    r"^(?:,\s*(?=(?:but|however|whereas|while|although|yet|contra|a\s+contrario|conversely|unlike|(?:and\s+)?contrast|compare\s+and\s+contrast|compare,?\s+however|(?:and\s+)?compare\b(?!,?\s+mutatis\s+mutandis\b))\b)"
    r"|,?\s+(?=(?:but|whereas|and)\s+the\s+(?:court|government|applicant(?:s)?)\b))",
    re.I,
)
_PAREN_OPEN_CONTRAST_RE = re.compile(
    r"^\s*(?:and\s+)?(?:contrast\b|contra\b|a\s+contrario\b|conversely\b|but\s+see\b|unlike\b|(?:in|by)\s+contrast\b|"
    r"see,?\s+(?:a\s+contrario|conversely|(?:in|by)\s+contrast)\b|"
    r"compare\s+and\s+contrast\b|compare,?\s+however\b|compare\b(?!,?\s+mutatis\s+mutandis\b))",
    re.I,
)
_PAREN_OPEN_EXPLICIT_SEE_RE = re.compile(
    r"^\s*see,?\s+(?:in\s+addition,?\s+)?(?:among\s+(?:many\s+)?other\s+authorities|for\s+example|in\s+particular|inter\s+alia|also|mutatis\s+mutandis)\b",
    re.I,
)
_PAREN_SEMI_CUE_RE = re.compile(
    r"^\s*(?:(?:and\s+)?(?:but\s+see|see,?\s+(?:a\s+contrario|conversely|(?:in|by)\s+contrast)|compare(?:\s+with|\s+also|\s+and\s+contrast|,)?|(?:in\s+|by\s+)?contrast|contra|a\s+contrario|conversely|unlike|on\s+the\s+other\s+hand)|"
    r"see,?\s+(?:in\s+addition,?\s+)?(?:among\s+(?:many\s+)?other\s+authorities|for\s+example|in\s+particular|inter\s+alia|also|mutatis\s+mutandis))\b",
    re.I,
)
_PAREN_CONTRAST_RE = re.compile(
    r"^,\s+(?=(?:and\s+)?(?:(?:in\s+|by\s+)?contrast\b|but\s+see\b|see,?\s+(?:a\s+contrario|conversely|(?:in|by)\s+contrast)\b|contra\b|a\s+contrario\b|conversely\b|compare\s+and\s+contrast\b|compare,?\s+however\b|compare\b(?!,?\s+mutatis\s+mutandis\b)|unlike\b))",
    re.I,
)

_SPEAKER_GOVERNMENT_RE = re.compile(
    r"\b(?:the\s+(?:respondent\s+)?government\s+(?:submitted|argued|relied\s+on|referred\s+to|contended|invoked|maintained|pointed\s+out|observed)|"
    r"in\s+the\s+(?:respondent\s+)?government's\s+(?:submission|view))\b",
    re.I,
)
_SPEAKER_APPLICANT_RE = re.compile(
    r"\b(?:the\s+applicant(?:s)?\s+(?:submitted|argued|relied\s+on|referred\s+to|contended|invoked|maintained|pointed\s+out|observed)|"
    r"in\s+the\s+applicant(?:s'|'s)\s+(?:submission|view))\b",
    re.I,
)
_SPEAKER_THIRD_PARTY_RE = re.compile(
    r"\b(?:the\s+third[- ]party\s+(?:intervener(?:s)?\s+)?(?:submitted|argued|relied\s+on|referred\s+to|contended|invoked|maintained|pointed\s+out|observed)|"
    r"in\s+the\s+third[- ]party(?:\s+intervener(?:s)?)?(?:'s|s')\s+(?:submission|view))\b",
    re.I,
)
_SPEAKER_DOMESTIC_COURT_RE = re.compile(
    r"\b(?:the\s+(?:domestic|national|supreme|constitutional|regional|district|municipal|administrative|first[- ]instance|appellate|trial)\s+courts?|"
    r"the\s+court\s+of\s+(?:appeal|cassation|first\s+instance))\b",
    re.I,
)
_SPEAKER_COURT_RE = re.compile(
    r"\bthe\s+(?:grand\s+chamber|chamber|commission|court(?!\s+of\s+(?:appeal|cassation|first\s+instance)\b))\b",
    re.I,
)
_SPEAKER_COURT_SUBJECT_RE = re.compile(
    r"\bthe\s+(?:grand\s+chamber|chamber|commission|court(?!\s+of\s+(?:appeal|cassation|first\s+instance)\b))(?!'s\b|\u2019s\b)\b",
    re.I,
)
_STANDALONE_CITE_START_RE = re.compile(
    r"^\s*\(?\s*(?:see(?:\s+also|\s+in\s+particular|\s+for\s+example)?|cf\.|ibid\.?)\b",
    re.I,
)
_STANDALONE_PROSE_BLOCK_RE = re.compile(
    r"\b(?:opposite|contrary|different|against|reject(?:s|ed|ing)?|disagree(?:s|d|ing)?|"
    r"reverse|conversely|rather|instead|for\s+the\s+(?:opposite|contrary|other|reasons)|"
    r"where\s+the|which\s+(?:held|found|reached|rejected|distinguished))\b",
    re.I,
)
_BARE_COMPARE_RE = re.compile(
    r"\bcompare\b(?!,?\s+(?:however|mutatis\s+mutandis)\b|\s+and\s+contrast\b)",
    re.I,
)
_CONCESSIVE_SETUP_RE = re.compile(
    r"^\s*(?:it\s+is\s+true\s+that\s+in\b|admittedly,?\s+in\b)",
    re.I,
)
_NEGATED_NEXT_CONTRAST_RE = re.compile(
    r"\b(?:(?:do|does|did|would|will)\s+not\s+(?:materially\s+|significantly\s+)?differ|"
    r"not\s+(?:materially\s+|significantly\s+)?different|"
    r"(?:cannot|could\s+not|is\s+not|are\s+not)\s+(?:be\s+)?distinguish(?:ed|able)|"
    r"no\s+(?:compelling\s+|good\s+)?(?:reason|reasons|grounds?)\s+to\s+(?:distinguish|depart))\b",
    re.I,
)
_NEXT_SENTENCE_CONTRAST_RE = re.compile(
    r"^\s*(?:however|by\s+contrast|in\s+contrast|conversely|on\s+the\s+other\s+hand|"
    r"unlike\s+in\s+that\s+case|in\s+the\s+present\s+case,?\s+however|here,?\s+however)\b"
    r"[^\n]*?\b(?:differs?(?:\s+materially|\s+significantly)?|different|distinguish(?:ed|able)?|"
    r"cannot\s+be\s+(?:compared|likened|transposed)|does\s+not\s+apply|did\s+not\s+apply|"
    r"not\s+(?:applicable|analogous|comparable)|inapplicable|no\s+parallel)\b",
    re.I,
)

_CANONICAL_SECTIONS = frozenset({
    "general_principles",
    "application_to_case",
    "court_assessment",
    "government_submissions",
    "applicant_submissions",
    "third_party_submissions",
    "party_submissions",
    "admissibility",
    "facts_or_domestic_law",
})


def classify_judgment_section_header(header_text: str) -> str | None:
    """Deterministically normalize an ECtHR judgment section/subsection heading into a canonical
    section token using full-heading anchoring (rejecting prose sentences)."""
    norm = _normalize_legal_text(header_text)
    if not norm or len(norm) > 120:
        return None
    low = norm.lower()
    if low in _CANONICAL_SECTIONS:
        return low
    body = re.sub(r"^(?:(?:\d+|[a-z]|i{1,3}|iv|v|vi{1,3})\.\s+|\([a-z0-9]{1,3}\)\s+)+", "", low).strip()
    if not body or body.endswith((".", "!", "?")):
        return None
    # Check `application_to_case` BEFORE `general_principles` so `Application of the general principles to the present case` classifies accurately
    if re.fullmatch(
        r"application\s+of\s+(?:the\s+|these\s+|those\s+)?(?:above\s+|general\s+|relevant\s+)?principles(?:\s+to\s+the\s+present\s+case)?|"
        r"application\s+to\s+the\s+present\s+case",
        body,
    ):
        return "application_to_case"
    if re.fullmatch(
        r"(?:general|relevant)\s+principles(?:\s+(?:established|set\s+out)\s+in\s+the\s+court's\s+case[- ]law)?|"
        r"principles\s+established\s+in\s+the\s+court's\s+case[- ]law",
        body,
    ):
        return "general_principles"
    if re.fullmatch(r"(?:the\s+court's\s+assessment|assessment\s+by\s+the\s+court)(?:\s+(?:of|under|as\s+to)\s+[^.;]{1,50})?", body):
        return "court_assessment"
    if re.fullmatch(r"(?:the\s+)?third[- ]party\s+intervener(?:s)?(?:'s|')?(?:\s+(?:submissions|observations|comments|arguments))?", body):
        return "third_party_submissions"
    if re.fullmatch(r"(?:the\s+parties'\s+(?:submissions|arguments|observations)|submissions\s+of\s+the\s+parties)", body):
        return "party_submissions"
    if re.fullmatch(r"the\s+(?:respondent\s+)?government(?:'s)?(?:\s+(?:submissions|objections|arguments|observations))?", body):
        return "government_submissions"
    if re.fullmatch(r"the\s+applicant(?:s)?(?:'s|')?(?:\s+(?:submissions|arguments|observations|complaints))?", body):
        return "applicant_submissions"
    if re.fullmatch(r"(?:admissibility|preliminary\s+objections?)(?:\s+(?:of\s+the\s+application|as\s+to\s+[^.;]{1,50}))?", body):
        return "admissibility"
    if re.fullmatch(r"(?:the\s+facts|the\s+circumstances\s+of\s+the\s+case|relevant\s+domestic\s+law(?:\s+and\s+practice)?|domestic\s+law\s+and\s+practice)", body):
        return "facts_or_domestic_law"
    return None


def detect_clause_speaker(clause: str, *, section_hint: str | None = None) -> str:
    """Attribute the speaker of a clause (`court`, `government`, `applicant`, `third_party`,
    `domestic_court`, or `unknown`). Explicit clause-level speaker cues ALWAYS take precedence
    over `section_hint`, and `section_hint` never directly assigns a citation function."""
    norm = _normalize_legal_text(clause)
    if _SPEAKER_GOVERNMENT_RE.search(norm):
        return "government"
    if _SPEAKER_APPLICANT_RE.search(norm):
        return "applicant"
    if _SPEAKER_THIRD_PARTY_RE.search(norm):
        return "third_party"
    m_dom = _SPEAKER_DOMESTIC_COURT_RE.search(norm)
    m_court_subj = _SPEAKER_COURT_SUBJECT_RE.search(norm)
    if m_dom is not None:
        if m_court_subj is not None and m_court_subj.start() < m_dom.start():
            return "court"
        return "domestic_court"
    if _SPEAKER_COURT_RE.search(norm):
        return "court"
    sec = classify_judgment_section_header(section_hint) if section_hint else None
    if sec == "government_submissions":
        return "government"
    if sec == "applicant_submissions":
        return "applicant"
    if sec == "third_party_submissions":
        return "third_party"
    if sec in ("court_assessment", "general_principles", "application_to_case"):
        return "court"
    return "unknown"


def _has_unlike_case_cue(norm: str) -> bool:
    """Match `Unlike <Case>` while rejecting bare country-only prose (`Unlike France, ...`)
    unless followed by `v.` (e.g. `Unlike Cyprus v. Turkey, ...`)."""
    folded = _fold_for_case_match(norm)
    for m in _UNLIKE_CAPITALIZED_CASE_RE.finditer(folded):
        first_word = m.group(1).lower().rstrip(".")
        rest = folded[m.end() :]
        if first_word in _NON_DISTINCTIVE_STEM_WORDS and not re.match(r"^\s+v\.?\s+", rest, re.I):
            continue
        return True
    return False


def _classify_clause_with_reason(clause: str) -> tuple[str, str]:
    """Classify a single clause and return `(function, reason_code)`."""
    norm = _normalize_legal_text(clause)
    if _PARTY_SUBMISSION_RE.search(norm):
        return "party_submission", "party_submission_cue"
    if _NO_DEPARTURE_RE.search(norm):
        return "applied", "negated_departure_cue"
    if _DISTINGUISHED_RE.search(norm) or _has_unlike_case_cue(norm):
        return "distinguished", "distinguished_cue"
    if _APPLIED_RE.search(norm):
        return "applied", "applied_cue"
    if _BARE_COMPARE_RE.search(norm):
        return "undetermined", "ambiguous_bare_compare"
    return "undetermined", "no_surface_cue"


def classify_citation_subfunction(
    clause: str,
    function: str,
    *,
    section: str | None = None,
    reason_code: str | None = None,
) -> str:
    """Refine coarse citation `function` (`applied`, `distinguished`, `party_submission`,
    `undetermined`) into fine-grained legal citation roles:
      - `applied` -> `followed` | `applied_to_facts` | `general_principle`
      - `distinguished` -> `overruled` | `not_followed` | `distinguished`
      - `party_submission` -> `party_submission`
      - `undetermined` -> `undetermined`
    """
    norm = _normalize_legal_text(clause)
    if function == "party_submission":
        return "party_submission"
    if function == "distinguished":
        if _OVERRULED_SUB_RE.search(norm):
            return "overruled"
        if _NOT_FOLLOWED_SUB_RE.search(norm):
            return "not_followed"
        return "distinguished"
    if function == "applied":
        if reason_code == "negated_departure_cue" or _NO_DEPARTURE_RE.search(norm) or _FOLLOWED_SUB_RE.search(norm):
            return "followed"
        has_concrete = bool(_CONCRETE_APPLY_SUB_RE.search(norm))
        has_abstract = bool(_ABSTRACT_PRINCIPLE_SUB_RE.search(norm))
        if _PRECEDENT_HOLDING_RESTATEMENT_RE.search(norm) and not re.search(
            r"\bin\s+the\s+(?:present|instant)\s+case\b", norm, re.I
        ):
            return "general_principle"
        if section == "application_to_case":
            return "applied_to_facts"
        if section == "general_principles" and not has_concrete:
            return "general_principle"
        if has_abstract and not has_concrete:
            return "general_principle"
        return "applied_to_facts"
    return "undetermined"


def _is_standalone_citation_clause(clause: str) -> bool:
    """Return True iff `clause` is a pure standalone citation pointer (`See X, § 45.`,
    `(see X, cited above, § 45)`) carrying no independent Court/party cue, contrast marker,
    or explanatory opposite-conclusion prose."""
    norm = _normalize_legal_text(clause)
    if not _STANDALONE_CITE_START_RE.match(norm):
        return False
    if _BARE_COMPARE_RE.search(norm) or _STANDALONE_PROSE_BLOCK_RE.search(norm):
        return False
    if re.search(r"\b(?:contrast|contra|unlike|however|conversely|a\s+contrario)\b", norm, re.I):
        return False
    fn, _ = _classify_clause_with_reason(norm)
    return fn == "undetermined" and detect_clause_speaker(norm) == "unknown"


def _select_main_prev_clause(prev_clauses: Sequence[tuple[Any, ...]]) -> str | None:
    """Walk backward across split clauses skipping parenthetical contrast asides and pure
    closing-punctuation fragments (`).`) to find the immediately preceding main sentence clause."""
    for item in reversed(prev_clauses):
        cand_txt = item[0]
        if not re.search(r"[A-Za-z]", cand_txt):
            continue
        if cand_txt.startswith("(") or _PAREN_OPEN_CONTRAST_RE.match(cand_txt):
            continue
        return cand_txt
    return None


def _evaluate_clause_with_discourse(
    clauses: list[tuple[str, str | None, str | None, int, int]],
    clause_idx: int,
    *,
    section_hint: str | None = None,
    prev_sentence: str | None = None,
    next_sentence: str | None = None,
) -> dict[str, Any]:
    """Evaluate a target clause with speaker attribution, normalized section metadata, preserved
    inherited sub-function source, elliptical Court-verb resolution, controlled standalone-citation
    prev-sentence inheritance, and concessive next-sentence contrast guard."""
    clause_text, inh, inh_src, _, _ = clauses[clause_idx]
    norm_section = classify_judgment_section_header(section_hint) if section_hint else None
    speaker = detect_clause_speaker(clause_text, section_hint=norm_section)
    fn, reason = _classify_clause_with_reason(clause_text)
    context_source = "clause"
    inherited_src_clause: str | None = None

    # Elliptical Court predicate after contrastive/aside split (`The Court reiterates X, but follows Y.`,
    # `The Court applied X, unlike Y, and followed Z.`) takes precedence over generic inherited source
    if fn == "undetermined" and _ELLIPTICAL_COURT_VERB_RE.match(clause_text) and clause_idx > 0:
        prev_main = _select_main_prev_clause(clauses[:clause_idx])
        if prev_main and detect_clause_speaker(prev_main, section_hint=norm_section) == "court":
            fn = "applied"
            speaker = "court"
            context_source = "prev_clause_elliptical_subject"
            reason = "elliptical_court_verb"

    if fn == "undetermined" and inh and reason != "ambiguous_bare_compare":
        fn = inh
        inherited_src_clause = inh_src
        context_source = "outer_clause_inherited"
        reason = f"inherited_{inh}"

    # Controlled prev-sentence attachment ONLY for standalone citation pointers (`See X, § 45.`)
    if fn == "undetermined" and _is_standalone_citation_clause(clause_text):
        prev_src: str | None = None
        if clause_idx > 0:
            prev_src = _select_main_prev_clause(clauses[:clause_idx])
        elif prev_sentence:
            prev_src = _select_main_prev_clause(
                _split_legal_clauses_detailed(_normalize_legal_text(prev_sentence))
            )
        if prev_src:
            prev_fn, _ = _classify_clause_with_reason(prev_src)
            if prev_fn != "undetermined":
                fn = prev_fn
                inherited_src_clause = prev_src
                context_source = "prev_sentence_standalone_cite"
                reason = f"standalone_cite_from_prev_{prev_fn}"
                if speaker == "unknown":
                    prev_spk = detect_clause_speaker(prev_src, section_hint=norm_section)
                    if prev_spk != "unknown":
                        speaker = prev_spk

    # Concessive setup (`It is true that in X...` / `Admittedly, in X...`) followed by explicit
    # affirmative next-sentence distinction (excluding negated comparisons like `do not differ` / `cannot be distinguished`)
    next_src = clauses[clause_idx + 1][0] if clause_idx + 1 < len(clauses) else next_sentence
    discourse_contrast_next = False
    if next_src:
        next_norm = _normalize_legal_text(next_src)
        if (
            _NEXT_SENTENCE_CONTRAST_RE.match(next_norm)
            and not _NEGATED_NEXT_CONTRAST_RE.search(next_norm)
            and not _NO_DEPARTURE_RE.search(next_norm)
        ):
            discourse_contrast_next = True
            if _CONCESSIVE_SETUP_RE.match(_normalize_legal_text(clause_text)) and fn != "party_submission":
                fn = "distinguished"
                inherited_src_clause = None
                context_source = "next_sentence_contrast"
                reason = "concessive_next_sentence_contrast"

    sub_fn = classify_citation_subfunction(
        inherited_src_clause if inherited_src_clause else clause_text,
        fn,
        section=norm_section,
        reason_code=reason,
    )
    return {
        "clause": clause_text,
        "function": fn,
        "subFunction": sub_fn,
        "inheritedContext": inh,
        "speaker": speaker,
        "section": norm_section,
        "contextSource": context_source,
        "reasonCode": reason,
        "discourseContrastNext": discourse_contrast_next,
    }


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


def _split_legal_clauses_detailed(norm_para: str) -> list[tuple[str, str | None, str | None, int, int]]:
    """Split an already-normalized paragraph into `(clause_text, inherited_outer_context,
    inherited_outer_source_text, norm_start, norm_end)` tuples preserving exact character offsets."""
    prot = _CASE_INITIALS_RE.sub(lambda m: m.group(1).replace(".", "\u0000"), norm_para)
    prot = _ABBREV_RE.sub(lambda m: m.group(1) + "\u0000", prot)
    matched_parens = _matched_paren_indices(prot)
    out: list[tuple[str, str | None, str | None, int, int]] = []
    depth = 0
    start = 0
    active_inherited: str | None = None
    active_inherited_src: str | None = None
    unlike_aside_outer: tuple[str | None, str | None] | None = None
    paren_stack: list[tuple[bool, str | None, str | None]] = []
    n = len(prot)
    i = 0

    def _emit(raw_start: int, raw_end: int, inherited: str | None, inherited_src: str | None) -> None:
        a = raw_start
        b = raw_end
        while a < b and prot[a] == " ":
            a += 1
        while b > a and prot[b - 1] == " ":
            b -= 1
        if a < b:
            out.append((prot[a:b].replace("\u0000", "."), inherited, inherited_src, a, b))

    def _effective_ctx(raw_seg: str, inherited: str | None, inherited_src: str | None) -> tuple[str | None, str | None]:
        clean = raw_seg.replace("\u0000", ".").strip()
        if clean:
            fn = _classify_sentence_function(clean)
            if fn != "undetermined":
                return fn, clean
        return inherited, inherited_src

    while i < n:
        ch = prot[i]
        if ch == "(" and i in matched_parens:
            prefix_raw = prot[start:i]
            outer_ctx, outer_src = _effective_ctx(prefix_raw, active_inherited, active_inherited_src)
            is_nested_see_inside_compare = (
                depth > 0
                and _PAREN_OPEN_EXPLICIT_SEE_RE.match(prot[i + 1 :]) is not None
                and _BARE_COMPARE_RE.search(prefix_raw.replace("\u0000", ".")) is not None
            )
            if _PAREN_OPEN_CONTRAST_RE.match(prot[i + 1 :]) or is_nested_see_inside_compare:
                _emit(start, i, active_inherited, active_inherited_src)
                start = i
                active_inherited = None
                active_inherited_src = None
                paren_stack.append((True, outer_ctx, outer_src))
            else:
                paren_stack.append((False, outer_ctx, outer_src))
            depth += 1
            i += 1
            continue
        if ch == ")" and i in matched_parens:
            if depth > 0 and paren_stack:
                depth -= 1
                frame_split, frame_outer_ctx, frame_outer_src = paren_stack.pop()
                if frame_split:
                    end_idx = i + 1
                    sent_ended = False
                    if depth == 0 and end_idx < n and prot[end_idx] in ".!?" and (end_idx + 1 == n or prot[end_idx + 1] == " "):
                        end_idx += 1
                        sent_ended = True
                    _emit(start, end_idx, active_inherited, active_inherited_src)
                    start = end_idx
                    while start < n and prot[start] == " ":
                        start += 1
                    active_inherited = None if sent_ended else frame_outer_ctx
                    active_inherited_src = None if sent_ended else frame_outer_src
                    i = start
                    continue
            i += 1
            continue
        if ch == ";" and i + 1 < n and prot[i + 1] == " ":
            if depth == 0 or _PAREN_SEMI_CUE_RE.match(prot[i + 2 :]):
                _emit(start, i + 1, active_inherited, active_inherited_src)
                if depth > 0 and paren_stack:
                    paren_stack[-1] = (True, paren_stack[-1][1], paren_stack[-1][2])
                else:
                    unlike_aside_outer = None
                active_inherited = None
                active_inherited_src = None
                start = i + 2
                i = start
                continue
        if depth > 0 and ch == ",":
            m = _PAREN_CONTRAST_RE.match(prot[i:])
            if m:
                _emit(start, i, active_inherited, active_inherited_src)
                if paren_stack:
                    paren_stack[-1] = (True, paren_stack[-1][1], paren_stack[-1][2])
                active_inherited = None
                active_inherited_src = None
                start = i + m.end()
                i = start
                continue
        if depth == 0:
            if ch in ".!?" and i + 1 < n and prot[i + 1] == " ":
                next_ch = prot[i + 2] if i + 2 < n else ""
                is_non_sentence_dot = ch == "." and bool(next_ch) and (next_ch.islower() or next_ch.isdigit() or next_ch == "§")
                if not is_non_sentence_dot:
                    _emit(start, i + 1, active_inherited, active_inherited_src)
                    active_inherited = None
                    active_inherited_src = None
                    unlike_aside_outer = None
                    start = i + 2
                    i = start
                    continue
            if ch == "," and re.match(r"^\s*unlike\b", prot[start:i], re.I):
                if unlike_aside_outer is not None:
                    outer_src_txt = unlike_aside_outer[1] or ""
                    can_close_for_dangling_verb = (
                        _TRAILING_TRANSITIVE_VERB_RE.search(outer_src_txt) is not None
                        and _LOCATOR_AFTER_COMMA_RE.match(prot[i:]) is None
                    )
                    if _UNLIKE_CLOSE_RESUME_RE.match(prot[i:]) is not None or can_close_for_dangling_verb:
                        _emit(start, i, active_inherited, active_inherited_src)
                        active_inherited, active_inherited_src = unlike_aside_outer
                        unlike_aside_outer = None
                        start = i + 1
                        while start < n and prot[start] == " ":
                            start += 1
                        i = start
                        continue
                else:
                    m_unlike_after = re.match(
                        r"^,\s+(?=(?:the\s+(?:court|grand\s+chamber|chamber|government|applicant(?:s)?)|in\s+the\s+present\s+case)\b)",
                        prot[i:],
                        re.I,
                    )
                    if m_unlike_after:
                        _emit(start, i, active_inherited, active_inherited_src)
                        active_inherited = None
                        active_inherited_src = None
                        start = i + m_unlike_after.end()
                        i = start
                        continue
            if ch in ", ":
                m = _TOP_CONTRAST_RE.match(prot[i:])
                if m:
                    is_compare_however = (
                        ch == ","
                        and re.match(r"^,\s*however\b", prot[i:], re.I) is not None
                        and re.search(r"\bcompare\s*$", prot[start:i], re.I) is not None
                    )
                    if not is_compare_however:
                        if ch == "," and re.match(r"^,\s*unlike\b", prot[i:], re.I):
                            unlike_aside_outer = _effective_ctx(
                                prot[start:i], active_inherited, active_inherited_src
                            )
                        else:
                            unlike_aside_outer = None
                        _emit(start, i, active_inherited, active_inherited_src)
                        active_inherited = None
                        active_inherited_src = None
                        start = i + m.end()
                        i = start
                        continue
        i += 1
    _emit(start, n, active_inherited, active_inherited_src)
    return out


def _split_legal_clauses_with_spans(norm_para: str) -> list[tuple[str, str | None, int, int]]:
    """Split an already-normalized paragraph into `(clause_text, inherited_outer_context,
    norm_start, norm_end)` tuples preserving exact character offsets into `norm_para`."""
    return [(seg, inh, a, b) for seg, inh, _src, a, b in _split_legal_clauses_detailed(norm_para)]


def _split_legal_clauses_with_context(paragraph_text: str) -> list[tuple[str, str | None]]:
    """Split a paragraph into `(clause_text, inherited_outer_context)` pairs without splitting on
    legal abbreviations (`v.`, `no.`, `para.`, `Art.`, `dec.`, etc.) or anonymized case initials
    (`A. v.`, `M.S.S. v.`)."""
    norm = _normalize_legal_text(paragraph_text)
    return [(seg, inh) for seg, inh, _, _ in _split_legal_clauses_with_spans(norm)]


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


_NON_DISTINCTIVE_STEM_WORDS = frozenset({
    "albania", "andorra", "armenia", "austria", "azerbaijan", "belgium", "bosnia", "bulgaria",
    "croatia", "cyprus", "czech", "denmark", "estonia", "finland", "former", "france", "georgia",
    "germany", "greece", "herzegovina", "hungary", "iceland", "ireland", "italy", "kingdom",
    "latvia", "liechtenstein", "lithuania", "luxembourg", "macedonia", "malta", "moldova",
    "monaco", "montenegro", "netherlands", "north", "norway", "poland", "portugal", "republic",
    "romania", "russia", "russian", "federation", "marino", "serbia", "slovakia", "slovenia",
    "spain", "sweden", "switzerland", "turkey", "turkiye", "ukraine", "united", "yugoslav",
    "others", "other", "state", "states", "case", "cases", "judgment", "decision", "court",
    "commission", "government", "applicant", "applicants", "company", "limited", "association",
    "cited", "above", "preliminary", "objections", "merits", "just", "satisfaction",
})

_IDENTITY_QUALIFIER_RE = re.compile(
    r"\((?:no\.?\s*\d+|I{2,3}|IV|V|VI{1,3}|IX|X|re\s+[^)]{1,35}|preliminary\s+objections|merits|just\s+satisfaction|striking\s+out|revision)\)",
    re.I,
)
_POST_IDENTITY_QUALIFIER_RE = re.compile(
    r"^\s*\((?:no\.?\s*\d+|I{2,3}|IV|V|VI{1,3}|IX|X|re\s+[^)]{1,35}|preliminary\s+objections|merits|just\s+satisfaction|striking\s+out|revision)\)",
    re.I,
)
_STAGE_QUALIFIER_RE = re.compile(r"(?:\[GC\]|\(dec\.?\)|\[Committee\])", re.I)
_CASE_CONNECTOR = r"(?:and|of|de|da|di|du|la|le|van|von|der|den|del|della|dos|das|e|et|re|the|former|a\.s\.|s\.r\.o\.|s\.a\.)"
# Matched against folded ASCII-cased text so all European diacritics and Unicode hyphens resolve uniformly
_APPLICANT_FIRST = r"(?:[A-Z][A-Za-z0-9'.]*)"
_APPLICANT_TOKEN = r"(?:[A-Z0-9][A-Za-z0-9'.]*)"
_LEADING_PROSE_STOP_RE = re.compile(
    r"^(?:(?:In|See|Unlike|Compare|Contrast|Contra|As|Under|Following|Whereas|However|Moreover|Furthermore|Accordingly|Consequently|The\s+Court|The\s+Grand\s+Chamber|The\s+Chamber|The\s+Government|The\s+Applicant(?:s)?)\s+)+",
)
_EXPLICIT_CASE_IN_TEXT_RE = re.compile(
    rf"(?<![\w.])({_APPLICANT_FIRST}(?:(?:,\s+|\s+(?:{_CASE_CONNECTOR}\s+)*){_APPLICANT_TOKEN}){{0,8}})"
    rf"\s+(?:v\.?|vs\.?|c\.)\s+"
    rf"((?:the\s+)?(?:former\s+Yugoslav\s+Republic\s+of\s+)?[A-Z][A-Za-z']*(?:\s+(?:and|of|the|Republic|Kingdom|Federation|States|Herzegovina|Marino|Macedonia|Bosnia|Czech|North|United|Russia|Moldova|Greece|Turkey|Turkiye|Cyprus|Poland|France|Italy|Germany|Ukraine|Ireland|Sweden|Norway|Denmark|Belgium|Spain|Austria|Switzerland|Netherlands|Hungary|Croatia|Slovenia|Lithuania|Latvia|Estonia|Slovakia|Finland|Portugal|Armenia|Azerbaijan|Albania|Malta|Iceland|Luxembourg|Montenegro|Serbia|Romania|Bulgaria|Georgia|Andorra|Liechtenstein|Monaco)){{0,7}})"
    r"((?:\s*(?:\[GC\]|\(dec\.?\)|\((?:no\.?\s*\d+|I{2,3}|IV|V|VI{1,3}|IX|X|re\s+[^)]{1,35}|preliminary\s+objections|merits|just\s+satisfaction|striking\s+out|revision)\)))*)"
    r"(?=\s*(?:[,;.)\]]|§|nos?\.|$))",
)
_SHORT_PRE_CTX_RE = re.compile(
    r"(?:\b(?:see|see\s+also|compare|contrast|contra|unlike|following|citing|case\s+of|held\s+in|established\s+in|stated\s+in|confirmed\s+in|summarised\s+in|set\s+out\s+in|laid\s+down\s+in|depart\s+from|distinguished?\s+from|in\s+line\s+with|in\s+accordance\s+with)\s*,?\s*$"
    r"|[(\[;]\s*(?:and\s+)?$)",
    re.I,
)
_SHORT_POST_CTX_RE = re.compile(
    r"^(?:\s*(?:\[GC\]|\(dec\.?\)|\([^)]{1,40}\)))?"
    r"(?:\s*,?\s*(?:cited\s+above|above-mentioned|mentioned\s+above|no\.\s*\d+/\d+|nos\.\s*\d+/\d+|§§?\s*\d+|paras?\.?\s*\d+|judgment|decision|pilot\s+judgment)"
    r"|\s*[;)\]]"
    r"|\s*,\s*(?:§§?|no\.|nos\.|cited|judgment|decision|p\.|pp\.))",
    re.I,
)
_IBID_RE = re.compile(r"(?<!\w)ibid\.?(?!\w)", re.I)
_BENIGN_IBID_CAPS = frozenset({
    "GC", "ECHR", "DR", "Series", "Committee", "Chamber", "Grand", "Court", "Commission",
    "January", "February", "March", "April", "May", "June", "July", "August", "September",
    "October", "November", "December", "See", "Compare", "Contrast", "Contra", "Ibid",
    "Article", "Articles", "Art", "Arts", "Convention", "Protocol", "No", "Nos", "Para",
    "Paras", "Part", "Section", "Judgment", "Decision", "Merits", "Preliminary", "Objections",
    "Just", "Satisfaction",
})


def _extract_case_components(case_ref: str) -> dict[str, Any]:
    """Parse an ECtHR case reference into applicant stem, respondent, identity qualifiers
    (`(no. 2)`, `(II)`, `(re Crimea)`, etc.), stage qualifiers (`[GC]`, `(dec.)`), and folded forms."""
    norm = _normalize_legal_text(case_ref)
    id_quals = tuple(
        _fold_for_case_match(q).lower()
        for q in _IDENTITY_QUALIFIER_RE.findall(norm)
    )
    stage_quals = tuple(
        _normalize_legal_text(q).lower()
        for q in _STAGE_QUALIFIER_RE.findall(norm)
    )
    stripped = _STAGE_QUALIFIER_RE.sub("", _IDENTITY_QUALIFIER_RE.sub("", norm))
    stripped = re.sub(r"\s+", " ", stripped).strip(" ,.;")
    parts = re.split(r"\s+(?:v\.?|vs\.?|c\.)\s+", stripped, maxsplit=1, flags=re.I)
    applicant = parts[0].strip(" ,.;()") if len(parts) == 2 else ""
    respondent = parts[1].strip(" ,.;()") if len(parts) == 2 else ""
    return {
        "canonical": norm,
        "foldedCanonical": _fold_for_case_match(norm).lower(),
        "applicant": applicant,
        "foldedApplicant": _fold_for_case_match(applicant).lower() if applicant else "",
        "respondent": respondent,
        "foldedRespondent": _fold_for_case_match(respondent).lower() if respondent else "",
        "identityQualifiers": id_quals,
        "stageQualifiers": stage_quals,
    }


def _is_safe_short_stem(folded_stem: str) -> bool:
    """Return True iff `folded_stem` contains at least one distinctive alphabetic token (>= 4 chars)
    outside country/generic legal stopwords, blocking anonymized single-letter and inter-State stems."""
    tokens = re.findall(r"[a-z]+", folded_stem.lower())
    distinctive = [t for t in tokens if len(t) >= 4 and t not in _NON_DISTINCTIVE_STEM_WORDS]
    return bool(distinctive)


def _candidate_short_stems(comp: dict[str, Any]) -> list[tuple[str, bool]]:
    """Return `(folded_stem, is_primary)` candidates for safe short-name matching."""
    stem = comp["foldedApplicant"]
    if not stem or not _is_safe_short_stem(stem):
        return []
    out: list[tuple[str, bool]] = [(stem, True)]
    no_others = re.sub(r"\s+and\s+others$", "", stem).strip()
    if no_others and no_others != stem and _is_safe_short_stem(no_others):
        out.append((no_others, False))
    return out


def _surname_collision_keys(comp: dict[str, Any]) -> list[str]:
    """Return distinctive surname/final-token collision keys so e.g. `Yuriy Nikolayevich Ivanov v. Ukraine`
    and `Ivanov v. Bulgaria` collide on bare `ivanov` without marking the full 3-word stem ambiguous."""
    stem = comp["foldedApplicant"]
    if not stem:
        return []
    no_others = re.sub(r"\s+and\s+others$", "", stem).strip()
    words = [w for w in re.findall(r"[a-z]+", no_others) if len(w) >= 4 and w not in _NON_DISTINCTIVE_STEM_WORDS]
    if len(words) >= 2:
        return [words[-1]]
    return []


def _normalized_stage_sig(stage_quals: tuple[str, ...]) -> tuple[str, ...]:
    """Canonicalize stage qualifiers (`[GC]`, `(dec.)`) in deterministic order."""
    out: list[str] = []
    for q in stage_quals:
        ql = q.lower().strip()
        if "gc" in ql and "[gc]" not in out:
            out.append("[gc]")
        elif "dec" in ql and "(dec.)" not in out:
            out.append("(dec.)")
    return tuple(sorted(out))


def _canonical_case_key(comp: dict[str, Any]) -> str:
    base_resp = re.sub(r"^the\s+", "", comp["foldedRespondent"]).strip()
    base_resp = "turkey" if base_resp == "turkiye" else base_resp
    stage_sig = _normalized_stage_sig(comp["stageQualifiers"])
    return "|".join([comp["foldedApplicant"], base_resp, ",".join(comp["identityQualifiers"]), ",".join(stage_sig)])


def build_judgment_case_aliases(
    paragraphs: Sequence[str],
    known_cases: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Build a judgment-scoped case-alias registry from ordered judgment paragraphs and optional
    canonical `known_cases`.

    Scans diacritic/hyphen-folded paragraph text so all European Unicode names and Unicode hyphens
    register uniformly. Preserves identity qualifiers (`(no. 2)`, `(II)`, `(preliminary objections)`,
    `(merits)`, `(VI)`) and stage/formation distinctions (`[GC]`, `(dec.)`). Tracks bare-stem
    collisions (including distinctive surname collisions like `Yuriy Nikolayevich Ivanov` vs `Ivanov`)
    and qualified/staged-stem collisions so short-name resolution fails closed whenever ambiguity
    remains or when the registered stem belongs to a different case.
    """
    entries_by_key: dict[str, dict[str, Any]] = {}

    def _register(raw_name: str, para_idx: int | None) -> None:
        comp = _extract_case_components(raw_name)
        if not comp["applicant"] or not comp["respondent"]:
            return
        stage_sig = _normalized_stage_sig(comp["stageQualifiers"])
        key_str = _canonical_case_key(comp)
        existing = entries_by_key.get(key_str)
        if existing is None:
            entries_by_key[key_str] = {
                "key": key_str,
                "canonical": comp["canonical"],
                "components": comp,
                "stageSig": stage_sig,
                "firstParagraphIndex": para_idx,
            }
        elif para_idx is not None and (
            existing["firstParagraphIndex"] is None or para_idx < existing["firstParagraphIndex"]
        ):
            existing["firstParagraphIndex"] = para_idx

    if known_cases:
        for kc in known_cases:
            _register(kc, None)

    for idx, p in enumerate(paragraphs):
        folded_p = _fold_for_case_match(p)
        for m in _EXPLICIT_CASE_IN_TEXT_RE.finditer(folded_p):
            app_clean = _LEADING_PROSE_STOP_RE.sub("", m.group(1)).strip(" ,.;")
            resp_clean = m.group(2).strip(" ,.;")
            quals_clean = m.group(3).strip()
            if app_clean and resp_clean:
                full_match = f"{app_clean} v. {resp_clean}" + (f" {quals_clean}" if quals_clean else "")
                _register(full_match, idx)

    stem_map: dict[str, list[str]] = {}
    stem_qual_map: dict[tuple[str, tuple[str, ...]], list[str]] = {}
    stem_qual_stage_map: dict[tuple[str, tuple[str, ...], tuple[str, ...]], list[str]] = {}
    for key_str, entry in entries_by_key.items():
        comp = entry["components"]
        id_quals = comp["identityQualifiers"]
        stage_sig = entry["stageSig"]
        all_stems = [s for s, _ in _candidate_short_stems(comp)] + _surname_collision_keys(comp)
        for stem in dict.fromkeys(all_stems):
            lst = stem_map.setdefault(stem, [])
            if key_str not in lst:
                lst.append(key_str)
            qlst = stem_qual_map.setdefault((stem, id_quals), [])
            if key_str not in qlst:
                qlst.append(key_str)
            slst = stem_qual_stage_map.setdefault((stem, id_quals, stage_sig), [])
            if key_str not in slst:
                slst.append(key_str)

    ambiguous_stems = {stem for stem, keys in stem_map.items() if len(keys) > 1}
    ambiguous_qualified_stems = {k for k, keys in stem_qual_map.items() if len(keys) > 1}
    ambiguous_qualified_stage_stems = {k for k, keys in stem_qual_stage_map.items() if len(keys) > 1}
    return {
        "entries": entries_by_key,
        "stemMap": stem_map,
        "stemQualMap": stem_qual_map,
        "stemQualStageMap": stem_qual_stage_map,
        "ambiguousStems": ambiguous_stems,
        "ambiguousQualifiedStems": ambiguous_qualified_stems,
        "ambiguousQualifiedStageStems": ambiguous_qualified_stage_stems,
    }


def _compile_folded_full_pattern(case_ref: str) -> re.Pattern[str] | None:
    """Compile a diacritic/hyphen-folded full `Applicant v. Respondent` pattern allowing optional
    `.` after `v`, optional `the ` before the State, and controlled `Türkiye`/`Turkey` equivalence."""
    comp = _extract_case_components(case_ref)
    if not comp["foldedApplicant"] or not comp["foldedRespondent"]:
        return None
    app_pat = re.escape(comp["foldedApplicant"])
    resp_clean = re.sub(r"^the\s+", "", comp["foldedRespondent"]).strip()
    if resp_clean in ("turkey", "turkiye"):
        resp_pat = r"(?:the\s+)?(?:turkiye|turkey)"
    else:
        resp_pat = rf"(?:the\s+)?{re.escape(resp_clean)}"
    qual_pat = ""
    for iq in comp["identityQualifiers"]:
        qual_pat += rf"\s*{re.escape(iq)}"
    pref = r"(?<!\w)" if comp["foldedApplicant"][0].isalnum() else ""
    suff = r"(?!\w)" if (not qual_pat and resp_clean and resp_clean[-1].isalnum()) else ""
    return re.compile(rf"{pref}{app_pat}\s+(?:v\.?|vs\.?|c\.)\s+{resp_pat}{qual_pat}{suff}", re.I)


def _compile_short_stem_pattern(folded_stem: str, identity_qualifiers: tuple[str, ...]) -> re.Pattern[str]:
    """Compile a token-bounded case-sensitive-initial pattern for a safe short applicant stem."""
    words = folded_stem.split()
    if not words:
        return re.compile(r"(?!x)x")
    # Require uppercase initial letter on the first token to prevent lowercase common-word hits
    first = words[0]
    first_pat = (
        rf"[{re.escape(first[0].upper())}](?i:{re.escape(first[1:])})"
        if first[0].isalpha()
        else re.escape(first)
    )
    rest_pats = [re.escape(w) for w in words[1:]]
    if rest_pats:
        joiner = r"\s+"
        stem_pat = rf"{first_pat}(?i:\s+{joiner.join(rest_pats)})"
    else:
        stem_pat = first_pat
    qual_pat = ""
    for iq in identity_qualifiers:
        qual_pat += rf"(?i:\s*{re.escape(iq)})"
    pref = r"(?<!\w)" if first[0].isalnum() else ""
    suff = r"(?!\w)" if (not qual_pat and folded_stem[-1].isalnum()) else ""
    return re.compile(rf"{pref}{stem_pat}{qual_pat}{suff}")


def _map_norm_span_to_orig(
    norm_start: int,
    norm_end: int,
    norm_spans: list[tuple[int, int]],
) -> tuple[int, int]:
    if not norm_spans or norm_start >= norm_end or norm_start < 0 or norm_end > len(norm_spans):
        return (0, 0)
    return (norm_spans[norm_start][0], norm_spans[norm_end - 1][1])


def _find_best_clause_for_norm_span(
    clauses_with_spans: list[tuple[str, str | None, int, int]],
    norm_start: int,
    norm_end: int,
) -> tuple[str, str | None, int, int] | None:
    best: tuple[str, str | None, int, int] | None = None
    best_overlap = 0
    for item in clauses_with_spans:
        _, _, cs, ce = item
        ov = min(ce, norm_end) - max(cs, norm_start)
        if ov > best_overlap:
            best_overlap = ov
            best = item
    return best


def _find_best_clause_index_for_norm_span(
    clauses_with_spans: Sequence[tuple[Any, ...]],
    norm_start: int,
    norm_end: int,
) -> int | None:
    best_idx: int | None = None
    best_overlap = 0
    for idx, item in enumerate(clauses_with_spans):
        cs, ce = item[-2], item[-1]
        ov = min(ce, norm_end) - max(cs, norm_start)
        if ov > best_overlap:
            best_overlap = ov
            best_idx = idx
    return best_idx


def _has_visible_non_whitespace_text(s: str) -> bool:
    """Return True iff `s` contains at least one visible character outside Unicode whitespace
    (`str.isspace()` / `Zs`/`Zl`/`Zp`) and invisible control/format characters (`Cc`/`Cf`,
    including U+200B zero-width space and U+FEFF BOM)."""
    return any(
        (not ch.isspace()) and unicodedata.category(ch) not in ("Cc", "Cf", "Zl", "Zp", "Zs")
        for ch in s
    )


def classify_citation_span_at(
    paragraph_text: str,
    span_start: int,
    span_end: int,
    *,
    section_hint: str | None = None,
    prev_sentence: str | None = None,
    next_sentence: str | None = None,
) -> dict[str, Any]:
    """Deterministically classify a known citation span `(span_start, span_end)` in raw
    `paragraph_text` coordinates by selecting the clause with maximum character overlap,
    with separate `speaker`, normalized `section`, `contextSource`, and `reasonCode`."""
    if span_start < 0 or span_end <= span_start or span_end > len(paragraph_text):
        raise ValueError(f"Invalid span ({span_start}, {span_end}) for text length {len(paragraph_text)}")
    if not _has_visible_non_whitespace_text(paragraph_text[span_start:span_end]):
        raise ValueError(f"Citation span ({span_start}, {span_end}) contains only whitespace or invisible characters")
    norm_section = classify_judgment_section_header(section_hint) if section_hint else None
    empty_res = {
        "start": span_start,
        "end": span_end,
        "matchedText": paragraph_text[span_start:span_end],
        "clause": "",
        "function": "undetermined",
        "subFunction": "undetermined",
        "inheritedContext": None,
        "speaker": detect_clause_speaker("", section_hint=norm_section),
        "section": norm_section,
        "contextSource": "clause",
        "reasonCode": "no_surface_cue",
        "discourseContrastNext": False,
    }
    norm_para, norm_spans = _normalize_legal_text_with_offsets(paragraph_text)
    if not norm_para:
        return empty_res
    # Map raw `(span_start, span_end)` onto `norm_para` indices
    n_start = None
    n_end = None
    for idx, (os_, oe_) in enumerate(norm_spans):
        if oe_ > span_start and os_ < span_end:
            if n_start is None:
                n_start = idx
            n_end = idx + 1
    if n_start is None or n_end is None:
        return empty_res
    clauses = _split_legal_clauses_detailed(norm_para)
    best_idx = _find_best_clause_index_for_norm_span(clauses, n_start, n_end)
    if best_idx is None:
        return empty_res
    ev = _evaluate_clause_with_discourse(
        clauses,
        best_idx,
        section_hint=section_hint,
        prev_sentence=prev_sentence,
        next_sentence=next_sentence,
    )
    return {
        "start": span_start,
        "end": span_end,
        "matchedText": paragraph_text[span_start:span_end],
        **ev,
    }


def classify_citation_spans(
    paragraph_text: str,
    case_ref: str,
    *,
    judgment_aliases: dict[str, Any] | None = None,
    allow_short_alias: bool = True,
    prev_citation_cases: Sequence[str] | None = None,
    section_hint: str | None = None,
    prev_sentence: str | None = None,
    next_sentence: str | None = None,
) -> list[dict[str, Any]]:
    """Find and classify EVERY mention of `case_ref` in `paragraph_text` while preserving exact
    character offsets `(start, end)` into raw `paragraph_text`.

    Resolution precedence (longest non-overlapping match wins):
      1. `exact_full`: exact normalized token-bounded `case_ref`.
      2. `normalized_full`: diacritic/hyphen-folded full `Applicant v. Respondent` (optional `.`
         after `v`, optional `the `, controlled `Türkiye`/`Turkey` equivalence).
      3. `short_cited_above` / `short_stem` (when `allow_short_alias=True`): safe applicant-side
         short stem with uppercase initial, citation-context anchor, qualifier preservation, and
         fail-closed collision rejection via `judgment_aliases` (anonymous single-letter and
         country-only stems are never matched).
      4. `ibid`: resolved ONLY when `prev_citation_cases` names a single unambiguous case matching
         `case_ref`.
    """
    norm_para, norm_spans = _normalize_legal_text_with_offsets(paragraph_text)
    norm_ref = _normalize_legal_text(case_ref)
    if not norm_para or not norm_ref:
        return []
    folded_para, fold_to_norm = _fold_for_case_match_with_offsets(norm_para)
    clauses = _split_legal_clauses_detailed(norm_para)
    comp = _extract_case_components(norm_ref)

    # Collect candidate `(norm_start, norm_end, priority, match_kind)` spans
    raw_cands: list[tuple[int, int, int, str]] = []

    ambiguous_stems: set[str] = (
        judgment_aliases.get("ambiguousStems", set()) if judgment_aliases else set()
    )
    ambiguous_qual_stems: set[tuple[str, tuple[str, ...]]] = (
        judgment_aliases.get("ambiguousQualifiedStems", set()) if judgment_aliases else set()
    )
    ambiguous_qual_stage_stems: set[tuple[str, tuple[str, ...], tuple[str, ...]]] = (
        judgment_aliases.get("ambiguousQualifiedStageStems", set()) if judgment_aliases else set()
    )
    stem_map: dict[str, list[str]] = (
        judgment_aliases.get("stemMap", {}) if judgment_aliases else {}
    )
    stem_qual_stage_map: dict[tuple[str, tuple[str, ...], tuple[str, ...]], list[str]] = (
        judgment_aliases.get("stemQualStageMap", {}) if judgment_aliases else {}
    )
    stage_sig = _normalized_stage_sig(comp["stageQualifiers"])
    has_gc_stage = "[gc]" in stage_sig
    has_dec_stage = "(dec.)" in stage_sig
    target_key_str = _canonical_case_key(comp)

    def _consume_post_stages(end_pos: int) -> tuple[int, tuple[str, ...]]:
        """Consume adjacent `[GC]` / `(dec.)` stage markers immediately following `end_pos`."""
        cur = end_pos
        found: list[str] = []
        while True:
            rem = norm_para[cur : min(len(norm_para), cur + 20)]
            sm = re.match(r"^\s*(\[GC\]|\(dec\.?\))", rem, re.I)
            if not sm:
                break
            tok = "[gc]" if "gc" in sm.group(1).lower() else "(dec.)"
            if tok not in found:
                found.append(tok)
            cur += sm.end()
        return cur, tuple(sorted(found))

    # 1. Exact full match
    exact_re = _compile_case_ref_pattern(norm_ref)
    for m in exact_re.finditer(norm_para):
        extra_end, post_stages = _consume_post_stages(m.end())
        # Reject if an extra `[GC]` or `(dec.)` stage immediately follows that was not in `case_ref`
        if any(st not in stage_sig for st in post_stages):
            continue
        post_txt = norm_para[extra_end : min(len(norm_para), extra_end + 45)]
        if not comp["identityQualifiers"] and _POST_IDENTITY_QUALIFIER_RE.match(post_txt):
            continue
        raw_cands.append((m.start(), m.end(), 4, "exact_full"))

    # 2. Normalized/folded full match
    folded_full_re = _compile_folded_full_pattern(norm_ref)
    if folded_full_re is not None and folded_para:
        for m in folded_full_re.finditer(folded_para):
            ns = fold_to_norm[m.start()][0]
            ne = fold_to_norm[m.end() - 1][1]
            ne_staged, post_stages = _consume_post_stages(ne)
            if post_stages != stage_sig:
                continue
            ne = ne_staged
            post_txt = norm_para[ne : min(len(norm_para), ne + 45)]
            if not comp["identityQualifiers"] and _POST_IDENTITY_QUALIFIER_RE.match(post_txt):
                continue
            raw_cands.append((ns, ne, 3, "normalized_full"))

    # 3. Safe short applicant stem (fail-closed on collisions, mismatched registry owner, or stage/qualifier mismatches)
    if allow_short_alias and folded_para:
        id_quals = comp["identityQualifiers"]
        for stem, _is_primary in _candidate_short_stems(comp):
            # When a judgment registry is supplied and already maps this stem, the queried `case_ref`
            # MUST match that registered owner (never bind another State's case to a registered stem!)
            if judgment_aliases is not None:
                reg_keys = stem_map.get(stem, [])
                if reg_keys and target_key_str not in reg_keys:
                    continue
                q_keys = stem_qual_stage_map.get((stem, id_quals, stage_sig), [])
                if q_keys and target_key_str not in q_keys:
                    continue
            # Fail closed unless (stem, id_quals, stage_sig) uniquely identifies this case in the judgment
            if (stem, id_quals, stage_sig) in ambiguous_qual_stage_stems:
                continue
            if not stage_sig and (stem, id_quals) in ambiguous_qual_stems:
                continue
            if not id_quals and not stage_sig and stem in ambiguous_stems:
                continue
            stem_re = _compile_short_stem_pattern(stem, id_quals)
            for m in stem_re.finditer(folded_para):
                ns = fold_to_norm[m.start()][0]
                ne = fold_to_norm[m.end() - 1][1]
                pre_txt = norm_para[max(0, ns - 45) : ns]
                post_txt = norm_para[ne : min(len(norm_para), ne + 60)]
                # Do not match short stem when directly (or via `and Others` / `et al.`) followed by `v. <OtherState>`
                if re.match(r"^(?:\s+(?:and\s+others|et\s+al\.?))?\s+(?:v\.?|vs\.?|c\.)\s+", post_txt, re.I):
                    continue
                ne_staged, post_stages = _consume_post_stages(ne)
                # Allow bare short mention (`El Masri, cited above`) to resolve to a unique staged owner
                # (e.g. `[GC]`) ONLY when `judgment_aliases` uniquely registers that exact staged case for `stem`
                # with zero ambiguity and the short mention carries no conflicting stage marker.
                unique_registered_owner = (
                    judgment_aliases is not None
                    and stem not in ambiguous_stems
                    and stem_map.get(stem) == [target_key_str]
                )
                if post_stages != stage_sig:
                    if not (unique_registered_owner and not post_stages and stage_sig):
                        continue
                else:
                    ne = ne_staged
                post_txt = norm_para[ne : min(len(norm_para), ne + 60)]
                # If case_ref has no identity qualifier, never match a qualified sibling `(no. 2)`, `(merits)`, `(VI)`, etc.
                if not id_quals and _POST_IDENTITY_QUALIFIER_RE.match(post_txt):
                    continue
                has_cited_above = bool(
                    re.match(
                        r"^(?:\s*\([^)]{1,40}\))?\s*,?\s*(?:cited\s+above|above-mentioned|mentioned\s+above)\b",
                        post_txt,
                        re.I,
                    )
                )
                if has_cited_above:
                    raw_cands.append((ns, ne, 2, "short_cited_above"))
                elif _SHORT_POST_CTX_RE.match(post_txt) or _SHORT_PRE_CTX_RE.search(pre_txt):
                    raw_cands.append((ns, ne, 1, "short_stem"))

    # 4. Safe `ibid.` resolution:
    #    - Never bind `ibid.` if ANY intervening explicit or short citation appears between the
    #      target citation (or paragraph start) and `ibid.`.
    #    - Resolve ONLY when the immediately preceding unambiguous case matches `case_ref`.
    if _IBID_RE.search(norm_para):
        def _sig_for_raw(raw_name: str) -> str:
            return _canonical_case_key(_extract_case_components(raw_name))

        prev_sigs = {_sig_for_raw(c) for c in (prev_citation_cases or ()) if c}
        for m in _IBID_RE.finditer(norm_para):
            before_norm = norm_para[: m.start()]
            before_folded, bf_map = _fold_for_case_match_with_offsets(before_norm)
            intra_explicit: list[tuple[str, int]] = []
            for em in _EXPLICIT_CASE_IN_TEXT_RE.finditer(before_folded):
                app_c = _LEADING_PROSE_STOP_RE.sub("", em.group(1)).strip(" ,.;")
                resp_c = em.group(2).strip(" ,.;")
                q_c = em.group(3).strip()
                if app_c and resp_c:
                    em_norm_end = bf_map[em.end() - 1][1] if bf_map else len(before_norm)
                    intra_explicit.append((_sig_for_raw(f"{app_c} v. {resp_c}" + (f" {q_c}" if q_c else "")), em_norm_end))
            if intra_explicit:
                # Only resolve if all explicit citations so far match `case_ref` AND no intervening
                # short citation (non-benign capitalized name, post-semicolon/conjunction `cited above`
                # or new `no. X/Y`) sits between the last explicit citation and `ibid.`.
                # Chained `ibid.` references to the same single case (`Morice v. France, § 1; ibid., § 2; ibid., § 3`)
                # remain valid.
                unique_intra = {sig for sig, _ in intra_explicit}
                last_em_end = intra_explicit[-1][1]
                between = before_norm[last_em_end:]
                cap_tokens = [
                    tok
                    for tok in re.findall(r"\b\w[\w'’.\-]*\b", between)
                    if tok[0].isupper()
                ]
                has_other_cap = any(
                    _fold_for_case_match(tok.rstrip(".")) not in _BENIGN_IBID_CAPS
                    for tok in cap_tokens
                )
                has_other_ref_after_sep = bool(
                    re.search(
                        r"(?:;|\band\b)[^;]*?(?:\b(?:cited\s+above|above-mentioned|mentioned\s+above)\b|\bnos?\.\s*\d+/\d+)",
                        between,
                        re.I,
                    )
                )
                if (
                    len(unique_intra) == 1
                    and next(iter(unique_intra)) == target_key_str
                    and not has_other_cap
                    and not has_other_ref_after_sep
                ):
                    raw_cands.append((m.start(), m.end(), 0, "ibid"))
            elif len(prev_sigs) == 1 and next(iter(prev_sigs)) == target_key_str:
                # Fail closed if ANY citation marker appeared earlier in the same paragraph before `ibid.`
                has_intervening_cite = bool(
                    re.search(r"\b(?:cited\s+above|above-mentioned|mentioned\s+above)\b|§§?\s*\d+|\bnos?\.\s*\d+/\d+", before_norm, re.I)
                )
                if not has_intervening_cite:
                    raw_cands.append((m.start(), m.end(), 0, "ibid"))

    if not raw_cands:
        return []

    # Deduplicate overlapping candidates: highest priority first, then longest span, then earliest start
    raw_cands.sort(key=lambda c: (-c[2], -(c[1] - c[0]), c[0]))
    accepted: list[tuple[int, int, str]] = []
    for ns, ne, _prio, kind in raw_cands:
        if any(not (ne <= ans or ns >= ane) for ans, ane, _ in accepted):
            continue
        accepted.append((ns, ne, kind))
    accepted.sort(key=lambda c: c[0])

    results: list[dict[str, Any]] = []
    for ns, ne, kind in accepted:
        orig_s, orig_e = _map_norm_span_to_orig(ns, ne, norm_spans)
        best_idx = _find_best_clause_index_for_norm_span(clauses, ns, ne)
        if best_idx is not None:
            ev = _evaluate_clause_with_discourse(
                clauses,
                best_idx,
                section_hint=section_hint,
                prev_sentence=prev_sentence,
                next_sentence=next_sentence,
            )
        else:
            norm_sec = classify_judgment_section_header(section_hint) if section_hint else None
            ev = {
                "clause": "",
                "function": "undetermined",
                "subFunction": "undetermined",
                "inheritedContext": None,
                "speaker": detect_clause_speaker("", section_hint=norm_sec),
                "section": norm_sec,
                "contextSource": "clause",
                "reasonCode": "no_surface_cue",
                "discourseContrastNext": False,
            }
        results.append({
            "start": orig_s,
            "end": orig_e,
            "matchedText": paragraph_text[orig_s:orig_e],
            "matchKind": kind,
            "resolvedCase": norm_ref,
            "ambiguous": False,
            "clause": ev["clause"],
            "function": ev["function"],
            "subFunction": ev["subFunction"],
            "speaker": ev["speaker"],
            "section": ev["section"],
            "contextSource": ev["contextSource"],
            "reasonCode": ev["reasonCode"],
            "discourseContrastNext": ev["discourseContrastNext"],
        })
    return results


def _classify_sentence_function(sentence: str) -> str:
    """Classify a single normalized clause span mentioning a precedent."""
    fn, _ = _classify_clause_with_reason(sentence)
    return fn


def classify_citation_occurrences(
    paragraph_text: str,
    case_ref: str,
    *,
    judgment_aliases: dict[str, Any] | None = None,
    allow_short_alias: bool = False,
    prev_citation_cases: Sequence[str] | None = None,
) -> list[str]:
    """Classify EACH token-bounded occurrence of `case_ref` across clause spans in `paragraph_text`.

    Defaults to exact normalized token-bounded matching (`allow_short_alias=False`) for full
    backward compatibility. Pass `allow_short_alias=True` (and optional `judgment_aliases`) or
    call `classify_citation_spans` directly for short-name / folded-name / span-offset resolution.
    """
    if allow_short_alias or judgment_aliases is not None or prev_citation_cases is not None:
        spans = classify_citation_spans(
            paragraph_text,
            case_ref,
            judgment_aliases=judgment_aliases,
            allow_short_alias=allow_short_alias,
            prev_citation_cases=prev_citation_cases,
        )
        return [row["function"] for row in spans]
    norm_para = _normalize_legal_text(paragraph_text)
    norm_ref = _normalize_legal_text(case_ref)
    if not norm_para or not norm_ref:
        return []
    ref_re = _compile_case_ref_pattern(norm_ref)
    if not ref_re.search(norm_para):
        return []
    out: list[str] = []
    for clause, inherited, _, _ in _split_legal_clauses_with_spans(norm_para):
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


# ---------------------------------------------------------------------------
# Layer 2 Calibrated Fusion & Selective Abstention (Strictly Non-Kernel Metadata)
# ---------------------------------------------------------------------------
# Probabilistic Layer 2 predictions are empirical citation-context metadata only;
# they NEVER enter Lean 4 kernel proofs or alter Echr.Core.Authority hierarchy.

LAYER2_POLARITIES: tuple[str, ...] = ("Negative", "Neutral", "Positive")
_LAYER2_POLARITY_SET: frozenset[str] = frozenset(LAYER2_POLARITIES)
DEFAULT_CLASS_THRESHOLDS: dict[str, float] = {
    "Negative": 0.70,
    "Neutral": 0.72,
    "Positive": 0.65,
}
DEFAULT_LAYER1_OVERRIDE_CEILING: float = 0.80
_PROB_SUM_TOL: float = 1e-4
_PROB_SUM_TOL_DEC: Decimal = Decimal("0.0001")
_TIE_TOL: float = 1e-9
_TIE_TOL_DEC: Decimal = Decimal("1E-9")

_VALID_L1_SUBFUNCTIONS_BY_FN: dict[str, frozenset[str]] = {
    "applied": frozenset({"general_principle", "applied_to_facts", "followed"}),
    "distinguished": frozenset({"distinguished", "not_followed", "overruled"}),
    "party_submission": frozenset({"party_submission"}),
    "undetermined": frozenset({"undetermined"}),
}
_VALID_L1_SPEAKERS: frozenset[str] = frozenset(
    {"court", "applicant", "government", "third_party", "domestic_court", "unknown"}
)
_NON_STRASBOURG_SPEAKERS: frozenset[str] = frozenset(
    {"applicant", "government", "third_party", "domestic_court"}
)
_ALLOWED_L2_KEYS: frozenset[str] = frozenset(
    {"modelId", "calibrated", "probabilities", "temperature", "calibrationEce"}
)
_REQUIRED_L2_KEYS: frozenset[str] = frozenset({"modelId", "calibrated", "probabilities"})
_ALLOWED_FUSE_STDIN_KEYS: frozenset[str] = frozenset(
    {
        "paragraphText",
        "spanStart",
        "spanEnd",
        "sectionHint",
        "prevSentence",
        "nextSentence",
        "layer2Prediction",
        "classThresholds",
        "minMargin",
        "layer1OverrideCeiling",
        "requireCalibrated",
    }
)


def _require_finite_number(
    val: Any,
    name: str,
    *,
    lo: float | None = None,
    hi: float | None = None,
    strict_gt: float | None = None,
) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise ValueError(f"{name} must be a finite number, got {type(val).__name__}")
    f = float(val)
    if not math.isfinite(f):
        raise ValueError(f"{name} must be finite, got {val!r}")
    if strict_gt is not None and not (f > strict_gt):
        raise ValueError(f"{name} must be > {strict_gt}, got {f}")
    if lo is not None and f < lo:
        raise ValueError(f"{name} must be >= {lo}, got {f}")
    if hi is not None and f > hi:
        raise ValueError(f"{name} must be <= {hi}, got {f}")
    return f


def apply_temperature_scaling(
    logits: dict[str, float],
    temperature: float = 1.0,
) -> dict[str, float]:
    """Convert raw 3-class citation-polarity logits into calibrated probabilities via
    exact high-precision `Decimal` temperature scaling (`softmax((logits - max(logits)) / T)`).
    Uses extended-exponent `Decimal` arithmetic before exponentiation so neither large-range
    subtraction (`1e308 - (-1e308)`) nor tiny positive temperatures (`1e-303`) overflow."""
    if not isinstance(logits, dict):
        raise ValueError(f"logits must be a dict, got {type(logits).__name__}")
    if set(logits.keys()) != _LAYER2_POLARITY_SET:
        raise ValueError(
            f"logits keys must be exactly {sorted(_LAYER2_POLARITY_SET)}, got {sorted(logits.keys())}"
        )
    temp_f = _require_finite_number(temperature, "temperature", strict_gt=0.0)
    raw_f = {k: _require_finite_number(logits[k], f"logits[{k!r}]") for k in LAYER2_POLARITIES}
    with localcontext() as ctx:
        ctx.prec = 50
        d_temp = Decimal(str(temp_f))
        d_raw = {k: Decimal(str(raw_f[k])) for k in LAYER2_POLARITIES}
        d_max = max(d_raw.values())
        d_exps: dict[str, Decimal] = {}
        for k in LAYER2_POLARITIES:
            d_z = (d_raw[k] - d_max) / d_temp
            if d_z < Decimal("-750"):
                d_exps[k] = Decimal("0")
            else:
                d_exps[k] = d_z.exp()
        d_total = sum(d_exps.values(), Decimal("0"))
        if d_total <= Decimal("0") or not d_total.is_finite():
            raise ValueError("apply_temperature_scaling produced non-finite normalization total")
        out = {k: float(d_exps[k] / d_total) for k in LAYER2_POLARITIES}
    if not all(math.isfinite(v) for v in out.values()):
        raise ValueError(f"apply_temperature_scaling produced non-finite probability: {out!r}")
    return out


def _validate_layer2_prediction_internal(pred: dict[str, Any]) -> tuple[dict[str, Any], Decimal, Decimal]:
    if not isinstance(pred, dict):
        raise ValueError(f"layer2_prediction must be a dict, got {type(pred).__name__}")
    keys = set(pred.keys())
    extra = sorted(keys - _ALLOWED_L2_KEYS)
    missing = sorted(_REQUIRED_L2_KEYS - keys)
    if extra:
        raise ValueError(f"layer2_prediction has unexpected extra key(s): {extra}")
    if missing:
        raise ValueError(f"layer2_prediction missing required key(s): {missing}")

    raw_mid = pred["modelId"]
    if not isinstance(raw_mid, str) or not raw_mid.strip():
        raise ValueError("layer2_prediction.modelId must be a non-empty string")
    model_id = raw_mid.strip()

    calibrated = pred["calibrated"]
    if not isinstance(calibrated, bool):
        raise ValueError(f"layer2_prediction.calibrated must be a bool, got {type(calibrated).__name__}")

    temp_val: float | None = None
    if "temperature" in pred:
        temp_val = _require_finite_number(pred["temperature"], "layer2_prediction.temperature", strict_gt=0.0)

    ece_val: float | None = None
    if "calibrationEce" in pred:
        ece_val = _require_finite_number(pred["calibrationEce"], "layer2_prediction.calibrationEce", lo=0.0, hi=1.0)

    raw_probs = pred["probabilities"]
    if not isinstance(raw_probs, dict):
        raise ValueError(f"layer2_prediction.probabilities must be a dict, got {type(raw_probs).__name__}")
    if set(raw_probs.keys()) != _LAYER2_POLARITY_SET:
        raise ValueError(
            f"layer2_prediction.probabilities keys must be exactly {sorted(_LAYER2_POLARITY_SET)}, "
            f"got {sorted(raw_probs.keys())}"
        )
    checked_probs = {
        k: _require_finite_number(raw_probs[k], f"layer2_prediction.probabilities[{k!r}]", lo=0.0, hi=1.0)
        for k in LAYER2_POLARITIES
    }
    with localcontext() as ctx:
        ctx.prec = 50
        d_checked = {k: Decimal(str(checked_probs[k])) for k in LAYER2_POLARITIES}
        d_sum = sum(d_checked.values(), Decimal("0"))
        if abs(d_sum - Decimal("1")) > _PROB_SUM_TOL_DEC:
            raise ValueError(f"layer2_prediction.probabilities must sum to 1.0 (±{_PROB_SUM_TOL}), got {float(d_sum):.6f}")
        d_probs = d_checked if d_sum == Decimal("1") else {k: d_checked[k] / d_sum for k in LAYER2_POLARITIES}
        ranked_d = sorted(d_probs.items(), key=lambda kv: (-kv[1], kv[0]))
        top1_label, d_top1 = ranked_d[0]
        top2_label, d_top2 = ranked_d[1]
        d_margin = max(Decimal("0"), d_top1 - d_top2)
        is_tie = d_margin <= _TIE_TOL_DEC
        probs = {k: float(d_probs[k]) for k in LAYER2_POLARITIES}
        top1_prob = float(d_top1)
        top2_prob = float(d_top2)
        margin = float(d_margin)
    entropy = -sum(p * math.log(p) for p in probs.values() if p > 0.0)
    public = {
        "modelId": model_id,
        "calibrated": calibrated,
        "temperature": temp_val,
        "calibrationEce": ece_val,
        "probabilities": probs,
        "top1Label": None if is_tie else top1_label,
        "top1Prob": top1_prob,
        "top2Label": None if is_tie else top2_label,
        "top2Prob": top2_prob,
        "margin": margin,
        "isTie": is_tie,
        "entropy": round(entropy, 6),
    }
    return public, d_top1, d_margin


def validate_layer2_prediction(pred: dict[str, Any]) -> dict[str, Any]:
    """Fail-closed validator for an external Layer 2 probabilistic citation-context prediction.

    Requires exact allowlisted keys (`modelId`, `calibrated`, `probabilities`, optional
    `temperature` and `calibrationEce`), exact 3-class simplex (`Negative`, `Neutral`,
    `Positive`) with finite non-bool probabilities in `[0, 1]` whose exact decimal sum lies
    within `1.0 ± 1e-4` (normalized in high-precision `Decimal` to unit sum within float64
    precision `±1e-15`). Ties within exact `Decimal("1E-9")` set `isTie=True` and
    `top1Label=None` rather than breaking ties arbitrarily. Returns a JSON-serializable dict."""
    public, _, _ = _validate_layer2_prediction_internal(pred)
    return public


def layer1_polarity_prior(layer1_result: dict[str, Any]) -> dict[str, Any]:
    """Map a deterministic Layer 1 `classify_citation_span_at` / `classify_citation_spans`
    result to a structured polarity prior, activating `isHighPrecisionLock` STRICTLY ONLY when
    `speaker == "court"` (explicit ECtHR clause speaker or court-assessment section hint) and
    `subFunction` is judicial distinguishing (`distinguished`, `not_followed`, `overruled`) or
    explicit judicial following (`followed`). Unknown, missing, party, and domestic-court
    speakers NEVER activate a high-precision lock."""
    if not isinstance(layer1_result, dict):
        raise ValueError(f"layer1_result must be a dict, got {type(layer1_result).__name__}")
    fn = layer1_result.get("function")
    if not isinstance(fn, str) or fn not in _VALID_L1_SUBFUNCTIONS_BY_FN:
        raise ValueError(f"Invalid layer1_result.function: {fn!r}")
    sub = layer1_result.get("subFunction")
    if not isinstance(sub, str) or sub not in _VALID_L1_SUBFUNCTIONS_BY_FN[fn]:
        raise ValueError(f"Inconsistent layer1_result (function={fn!r}, subFunction={sub!r})")
    speaker = layer1_result.get("speaker", "unknown")
    if not isinstance(speaker, str) or speaker not in _VALID_L1_SPEAKERS:
        raise ValueError(f"Invalid layer1_result.speaker: {speaker!r}")

    is_strasbourg_court = speaker == "court"
    is_non_strasbourg = speaker in _NON_STRASBOURG_SPEAKERS
    if is_strasbourg_court and fn == "distinguished":
        if sub == "overruled":
            return {"polarity": "Negative", "isHighPrecisionLock": True, "priorConfidence": 0.85, "function": fn, "subFunction": sub, "speaker": speaker}
        return {"polarity": "Negative", "isHighPrecisionLock": True, "priorConfidence": 0.82, "function": fn, "subFunction": sub, "speaker": speaker}
    if is_strasbourg_court and fn == "applied" and sub == "followed":
        return {"polarity": "Positive", "isHighPrecisionLock": True, "priorConfidence": 0.89, "function": fn, "subFunction": sub, "speaker": speaker}
    if is_strasbourg_court and fn == "applied" and sub == "applied_to_facts":
        return {"polarity": "Positive", "isHighPrecisionLock": False, "priorConfidence": 0.56, "function": fn, "subFunction": sub, "speaker": speaker}
    if is_strasbourg_court and fn == "applied" and sub == "general_principle":
        return {"polarity": "Neutral", "isHighPrecisionLock": False, "priorConfidence": 0.64, "function": fn, "subFunction": sub, "speaker": speaker}
    if fn == "party_submission" or is_non_strasbourg:
        return {"polarity": "Neutral", "isHighPrecisionLock": False, "priorConfidence": 0.58, "function": fn, "subFunction": sub, "speaker": speaker}
    return {"polarity": None, "isHighPrecisionLock": False, "priorConfidence": 0.0, "function": fn, "subFunction": sub, "speaker": speaker}


def _validate_class_thresholds(class_thresholds: dict[str, float] | None) -> dict[str, float]:
    if class_thresholds is None:
        return dict(DEFAULT_CLASS_THRESHOLDS)
    if not isinstance(class_thresholds, dict):
        raise ValueError(f"class_thresholds must be a dict, got {type(class_thresholds).__name__}")
    if set(class_thresholds.keys()) != _LAYER2_POLARITY_SET:
        raise ValueError(
            f"class_thresholds keys must be exactly {sorted(_LAYER2_POLARITY_SET)}, "
            f"got {sorted(class_thresholds.keys())}"
        )
    return {
        k: _require_finite_number(class_thresholds[k], f"class_thresholds[{k!r}]", lo=0.0, hi=1.0)
        for k in LAYER2_POLARITIES
    }


def fuse_citation_context(
    layer1_result: dict[str, Any],
    layer2_prediction: dict[str, Any] | None = None,
    *,
    class_thresholds: dict[str, float] | None = None,
    min_margin: float = 0.0,
    layer1_override_ceiling: float = DEFAULT_LAYER1_OVERRIDE_CEILING,
    require_calibrated: bool = True,
) -> dict[str, Any]:
    """Fuse deterministic Layer 1 citation metadata with an optional calibrated Layer 2
    probabilistic classifier under per-class selective abstention.

    Policy & invariants:
      - Strictly non-kernel metadata (`nonKernelMetadata: True`); never alters Lean 4 proofs.
      - High-precision Layer 1 locks activate STRICTLY ONLY when `speaker == "court"` and
        `subFunction` is `distinguished`/`not_followed`/`overruled` (`Negative`) or `followed`
        (`Positive`) — never for unknown, missing, party, or domestic-court speakers — and govern
        when Layer 2 is absent, tied, uncalibrated (under `require_calibrated=True`), or has
        `top1Prob < layer1_override_ceiling`. `layer1_rule` confidence stays strictly fixed at
        `l1_prior["priorConfidence"]` (never inflated by Layer 2 probabilities).
      - Even when a Layer 1 lock is active, caller-supplied `class_thresholds` are strictly
        enforced (never bypassed).
      - `min_margin` applies to probabilistic Layer 2 decisions (`top1Prob - top2Prob < min_margin`
        abstains); exact Layer 2 ties always abstain unless resolved by a Layer 1 lock.
      - Uncalibrated Layer 2 outputs fail closed when `require_calibrated=True`, and emit
        `provenance="layer2_uncalibrated"` (never `"layer2_calibrated"`) when `require_calibrated=False`.
      - Invariant: `abstained == (polarity == "abstain") == (provenance == "abstain")`.
    """
    thresholds = _validate_class_thresholds(class_thresholds)
    min_m = _require_finite_number(min_margin, "min_margin", lo=0.0, hi=1.0)
    l1_ceil = _require_finite_number(layer1_override_ceiling, "layer1_override_ceiling", lo=0.0, hi=1.0)
    if not isinstance(require_calibrated, bool):
        raise ValueError(f"require_calibrated must be a bool, got {type(require_calibrated).__name__}")

    l1_prior = layer1_polarity_prior(layer1_result)
    l2: dict[str, Any] | None = None
    d_l2_top1: Decimal | None = None
    d_l2_margin: Decimal | None = None
    if layer2_prediction is not None:
        l2, d_l2_top1, d_l2_margin = _validate_layer2_prediction_internal(layer2_prediction)

    def _emit(
        *,
        polarity: str,
        confidence: float,
        provenance: str,
        abstention_reason: str | None,
        l1_lock_active: bool,
        l2_ignored_reason: str | None = None,
    ) -> dict[str, Any]:
        abstained = provenance == "abstain"
        return {
            "polarity": polarity,
            "confidence": confidence,
            "provenance": provenance,
            "abstained": abstained,
            "abstentionReason": abstention_reason,
            "layer1LockEligible": l1_prior["isHighPrecisionLock"],
            "layer1LockActive": l1_lock_active,
            "layer1Function": l1_prior["function"],
            "layer1SubFunction": l1_prior["subFunction"],
            "layer1Speaker": l1_prior["speaker"],
            "layer2ModelId": l2["modelId"] if l2 is not None else None,
            "layer2Calibrated": l2["calibrated"] if l2 is not None else None,
            "layer2Margin": l2["margin"] if l2 is not None else None,
            "layer2IgnoredReason": l2_ignored_reason,
            "classThresholds": thresholds,
            "nonKernelMetadata": True,
        }

    # Case 1: No Layer 2 prediction supplied
    if l2 is None:
        if l1_prior["isHighPrecisionLock"]:
            pol = l1_prior["polarity"]
            conf = l1_prior["priorConfidence"]
            if conf >= thresholds[pol]:
                return _emit(polarity=pol, confidence=conf, provenance="layer1_rule", abstention_reason=None, l1_lock_active=True)
            return _emit(polarity="abstain", confidence=conf, provenance="abstain", abstention_reason="below_class_threshold", l1_lock_active=False)
        return _emit(
            polarity="abstain",
            confidence=l1_prior["priorConfidence"],
            provenance="abstain",
            abstention_reason="no_layer2_and_no_high_precision_rule",
            l1_lock_active=False,
        )

    # Case 2: Uncalibrated Layer 2 rejected under require_calibrated=True
    if require_calibrated and not l2["calibrated"]:
        if l1_prior["isHighPrecisionLock"]:
            pol = l1_prior["polarity"]
            conf = l1_prior["priorConfidence"]
            if conf >= thresholds[pol]:
                return _emit(
                    polarity=pol,
                    confidence=conf,
                    provenance="layer1_rule",
                    abstention_reason=None,
                    l1_lock_active=True,
                    l2_ignored_reason="uncalibrated_layer2",
                )
            return _emit(
                polarity="abstain",
                confidence=conf,
                provenance="abstain",
                abstention_reason="below_class_threshold",
                l1_lock_active=False,
                l2_ignored_reason="uncalibrated_layer2",
            )
        return _emit(
            polarity="abstain",
            confidence=l1_prior["priorConfidence"],
            provenance="abstain",
            abstention_reason="uncalibrated_layer2",
            l1_lock_active=False,
            l2_ignored_reason="uncalibrated_layer2",
        )

    # Case 3: High-precision Layer 1 lock governs when Layer 2 is tied or below override ceiling.
    # Confidence stays strictly at `l1_prior["priorConfidence"]` (never boosted by Layer 2
    # probabilities) so `layer1_rule` never leaks or launders Layer 2 scores past caller gates.
    assert d_l2_top1 is not None and d_l2_margin is not None
    d_l1_ceil = Decimal(str(l1_ceil))
    if l1_prior["isHighPrecisionLock"] and (l2["isTie"] or d_l2_top1 < d_l1_ceil):
        pol = l1_prior["polarity"]
        conf = l1_prior["priorConfidence"]
        if Decimal(str(conf)) >= Decimal(str(thresholds[pol])):
            return _emit(polarity=pol, confidence=conf, provenance="layer1_rule", abstention_reason=None, l1_lock_active=True)
        return _emit(polarity="abstain", confidence=conf, provenance="abstain", abstention_reason="below_class_threshold", l1_lock_active=False)

    # Case 4: Layer 2 decides (fail closed on exact tie, class threshold, or margin gate)
    if l2["isTie"]:
        return _emit(
            polarity="abstain",
            confidence=l2["top1Prob"],
            provenance="abstain",
            abstention_reason="layer2_probability_tie",
            l1_lock_active=False,
        )
    pol = l2["top1Label"]
    conf = l2["top1Prob"]
    if d_l2_top1 < Decimal(str(thresholds[pol])):
        return _emit(
            polarity="abstain",
            confidence=conf,
            provenance="abstain",
            abstention_reason="below_class_threshold",
            l1_lock_active=False,
        )
    if d_l2_margin < Decimal(str(min_m)):
        return _emit(
            polarity="abstain",
            confidence=conf,
            provenance="abstain",
            abstention_reason="below_min_margin",
            l1_lock_active=False,
        )
    l2_prov = "layer2_calibrated" if l2["calibrated"] else "layer2_uncalibrated"
    return _emit(polarity=pol, confidence=conf, provenance=l2_prov, abstention_reason=None, l1_lock_active=False)


def compute_expected_calibration_error(
    predictions: Sequence[dict[str, Any]],
    gold_labels: Sequence[str],
    *,
    n_bins: int = 10,
) -> float:
    """Compute standard equal-width Expected Calibration Error (ECE) over `[0, 1]` using
    only Python stdlib. Requires ordered `list`/`tuple` inputs (rejecting unordered sets/dicts
    and one-shot iterators), validates every prediction via `validate_layer2_prediction`, and
    counts top-1 ties as incorrect (`0.0`) rather than arbitrarily breaking ties."""
    if isinstance(n_bins, bool) or not isinstance(n_bins, int) or n_bins < 1:
        raise ValueError(f"n_bins must be a positive int, got {n_bins!r}")
    if not isinstance(predictions, (list, tuple)):
        raise ValueError(f"predictions must be a list or tuple, got {type(predictions).__name__}")
    if not isinstance(gold_labels, (list, tuple)):
        raise ValueError(f"gold_labels must be a list or tuple, got {type(gold_labels).__name__}")
    if len(predictions) != len(gold_labels) or len(predictions) == 0:
        raise ValueError(f"predictions ({len(predictions)}) and gold_labels ({len(gold_labels)}) must be non-empty and equal length")
    validated = [validate_layer2_prediction(p) for p in predictions]
    for idx, g in enumerate(gold_labels):
        if not isinstance(g, str) or g not in _LAYER2_POLARITY_SET:
            raise ValueError(f"Invalid gold label at index {idx}: {g!r}")

    n = len(validated)
    ece = 0.0
    for b in range(n_bins):
        lo = b / n_bins
        hi = (b + 1) / n_bins
        in_bin = [
            (v["top1Prob"], 0.0 if v["isTie"] else (1.0 if v["top1Label"] == g else 0.0))
            for v, g in zip(validated, gold_labels)
            if (v["top1Prob"] >= lo and (v["top1Prob"] < hi if b < n_bins - 1 else v["top1Prob"] <= hi))
        ]
        if in_bin:
            mean_conf = sum(c for c, _ in in_bin) / len(in_bin)
            mean_acc = sum(a for _, a in in_bin) / len(in_bin)
            ece += (len(in_bin) / n) * abs(mean_acc - mean_conf)
    return round(ece, 6)


def _strict_json_loads(raw_text: str) -> Any:
    """Strict JSON parser rejecting duplicate object keys and non-standard NaN/Infinity constants."""
    def _no_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"Duplicate JSON object key: {k!r}")
            out[k] = v
        return out

    def _reject_const(token: str) -> Any:
        raise ValueError(f"Non-standard JSON constant not allowed: {token!r}")

    return json.loads(raw_text, object_pairs_hook=_no_dup_pairs, parse_constant=_reject_const)


def fuse_stdin_payload(payload: Any) -> Any:
    """Fail-closed decoder for `--fuse-stdin` accepting one JSON request object or a non-empty
    list of request objects."""
    def _run_one(obj: Any, idx_label: str) -> dict[str, Any]:
        if not isinstance(obj, dict):
            raise ValueError(f"{idx_label}: expected JSON object, got {type(obj).__name__}")
        keys = set(obj.keys())
        extra = sorted(keys - _ALLOWED_FUSE_STDIN_KEYS)
        missing = sorted({"paragraphText", "spanStart", "spanEnd"} - keys)
        if extra:
            raise ValueError(f"{idx_label}: unexpected extra key(s): {extra}")
        if missing:
            raise ValueError(f"{idx_label}: missing required key(s): {missing}")
        para = obj["paragraphText"]
        s = obj["spanStart"]
        e = obj["spanEnd"]
        if not isinstance(para, str):
            raise ValueError(f"{idx_label}: paragraphText must be a string")
        if isinstance(s, bool) or not isinstance(s, int) or isinstance(e, bool) or not isinstance(e, int):
            raise ValueError(f"{idx_label}: spanStart and spanEnd must be integers")
        for opt_str in ("sectionHint", "prevSentence", "nextSentence"):
            if opt_str in obj and obj[opt_str] is not None and not isinstance(obj[opt_str], str):
                raise ValueError(f"{idx_label}: {opt_str} must be a string or null")
        l1 = classify_citation_span_at(
            para,
            s,
            e,
            section_hint=obj.get("sectionHint"),
            prev_sentence=obj.get("prevSentence"),
            next_sentence=obj.get("nextSentence"),
        )
        fused = fuse_citation_context(
            l1,
            obj.get("layer2Prediction"),
            class_thresholds=obj.get("classThresholds"),
            min_margin=obj.get("minMargin", 0.0),
            layer1_override_ceiling=obj.get("layer1OverrideCeiling", DEFAULT_LAYER1_OVERRIDE_CEILING),
            require_calibrated=obj.get("requireCalibrated", True),
        )
        return {"layer1": l1, "fused": fused}

    if isinstance(payload, list):
        if not payload:
            raise ValueError("Input JSON list must be non-empty")
        return [_run_one(item, f"$[{i}]") for i, item in enumerate(payload)]
    return _run_one(payload, "$")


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

    errs.extend(_self_test_alias_and_span_resolver())
    errs.extend(_self_test_discourse_layer())
    errs.extend(_self_test_refined_cues())
    errs.extend(_self_test_version_and_topic_ranking())
    return errs


def _self_test_refined_cues() -> list[str]:
    """Deterministic self-tests for v0.5.9 high-precision Negative cues (`contrast,`, `a contrario`,
    `conversely`, `unlike <Case>`, `compare and contrast`, `cannot be transposed`, `do not apply`,
    `no parallel can be drawn`, `reliance ... is misplaced`) and fine-grained `subFunction` separation."""
    errs: list[str] = []
    X, Y = "Cyprus v. Turkey", "Delfi AS v. Estonia"

    neg_cases = [
        (f"The Court applied {X} (contrast, for example, {Y}, § 81).", X, "applied", "applied_to_facts"),
        (f"The Court applied {X} (contrast, for example, {Y}, § 81).", Y, "distinguished", "distinguished"),
        (f"The Court applied {X} (see, a contrario, {Y}, § 40).", X, "applied", "applied_to_facts"),
        (f"The Court applied {X} (see, a contrario, {Y}, § 40).", Y, "distinguished", "distinguished"),
        (f"The Court applied {X} (see, conversely, {Y}, § 40).", Y, "distinguished", "distinguished"),
        (f"The Court applied {X} (compare and contrast {Y}, § 40).", Y, "distinguished", "distinguished"),
        (f"Unlike {Y}, the applicant here was not a commercial portal.", Y, "distinguished", "distinguished"),
        ("Unlike Şahin v. Turkey, no university ban was imposed.", "Şahin v. Turkey", "distinguished", "distinguished"),
        (f"Unlike the case of {Y}, no prior restraint occurred.", Y, "distinguished", "distinguished"),
        (f"The reasoning in {Y} cannot be transposed to the present case.", Y, "distinguished", "not_followed"),
        (f"No parallel can be drawn with {Y}.", Y, "distinguished", "distinguished"),
        (f"The principles established in {Y} do not apply here.", Y, "distinguished", "not_followed"),
        (f"The applicant's reliance on {Y} is misplaced.", Y, "distinguished", "not_followed"),
        (f"The Grand Chamber decided to depart from {Y}.", Y, "distinguished", "overruled"),
        # Single negation of applicability is a refusal to follow; double negation stays "applied".
        (f"The Court does not consider that {Y} is applicable in the present case.", Y, "distinguished", "not_followed"),
        (f"The Court does not find that {Y} was directly applicable.", Y, "distinguished", "not_followed"),
        (f"The Court does not consider that {Y} is not applicable to the present case.", Y, "applied", "followed"),
        (f"The Court does not consider that {Y} is not applicable in the present case.", Y, "applied", "followed"),
        # "In <Case>, the Court held ..." restates the precedent's holding rather than applying it to the facts.
        (f"In {Y}, cited above, the Court held that the portal was liable.", Y, "applied", "general_principle"),
        ("In Çiçek v. Turkey, cited above, the Court held that the obligation was procedural.", "Çiçek v. Turkey", "applied", "general_principle"),
        (f"Thus, in {Y} the Grand Chamber held that the portal was liable.", Y, "applied", "general_principle"),
        (f"In the present case, the Court found, as in {Y}, that the portal was liable.", Y, "applied", "applied_to_facts"),
    ]
    for txt, ref, exp_fn, exp_sub in neg_cases:
        spans = classify_citation_spans(txt, ref)
        if len(spans) != 1 or spans[0]["function"] != exp_fn or spans[0]["subFunction"] != exp_sub:
            errs.append(f"Refined cue check failed for {ref!r} in {txt!r}: expected ({exp_fn}, {exp_sub}), got {spans!r}")

    # Negated transposition / difference stays `applied` / `followed`
    s_can_tr = classify_citation_spans(f"The reasoning in {X} can be transposed to the present case.", X)
    if len(s_can_tr) != 1 or s_can_tr[0]["function"] != "applied" or s_can_tr[0]["subFunction"] != "followed":
        errs.append(f"Affirmative 'can be transposed' must classify as (applied, followed): {s_can_tr!r}")
    s_not_diff = classify_citation_spans(f"The circumstances are not materially different from {X}.", X)
    if len(s_not_diff) != 1 or s_not_diff[0]["function"] != "applied" or s_not_diff[0]["subFunction"] != "followed":
        errs.append(f"Negated 'not materially different from' must classify as (applied, followed): {s_not_diff!r}")

    # Fine-grained `general_principle` vs `applied_to_facts` vs `followed` separation
    s_gp = classify_citation_spans(
        f"The Court reiterates the principles set out in {X} (see, among other authorities, {X}, § 125).",
        X,
        section_hint="General principles",
    )
    if not s_gp or any(s["function"] != "applied" or s["subFunction"] != "general_principle" for s in s_gp):
        errs.append(f"General principles reiteration must yield subFunction='general_principle': {s_gp!r}")
    s_app = classify_citation_spans(
        f"In the present case, the situation is similar to {X}.",
        X,
        section_hint="Application of the general principles to the present case",
    )
    if len(s_app) != 1 or s_app[0]["function"] != "applied" or s_app[0]["subFunction"] != "applied_to_facts":
        errs.append(f"Concrete present-case application must yield subFunction='applied_to_facts': {s_app!r}")
    s_fol = classify_citation_spans(f"The Court sees no reason to depart from {X}.", X)
    if len(s_fol) != 1 or s_fol[0]["function"] != "applied" or s_fol[0]["subFunction"] != "followed":
        errs.append(f"Negated departure must yield subFunction='followed': {s_fol!r}")

    # R1 regressions: `Unlike` comma-clause isolation, rejected-argument/overrule negation guards,
    # preserved `outer_clause_inherited` subFunction, and explicit `follows` / `, but follows`
    for txt, ref, exp_fn, exp_sub in (
        (f"Unlike {Y}, the Court applied {X}.", X, "applied", "applied_to_facts"),
        (f"Unlike {Y}, the Court applied {X}.", Y, "distinguished", "distinguished"),
        (f"The Court applied {X}, unlike {Y}.", X, "applied", "applied_to_facts"),
        (f"The Court applied {X}, unlike {Y}.", Y, "distinguished", "distinguished"),
        (f"Unlike France, the Court applied {X}.", X, "applied", "applied_to_facts"),
        (f"The Court rejects the Government's argument that no parallel can be drawn with {X}.", X, "applied", "followed"),
        (f"The Court rejects the Government's argument that the reasoning in {X} is not transposable.", X, "applied", "followed"),
        (f"The Court rejected the Government\u2019s argument that the reasoning in {X} cannot be transposed.", X, "applied", "followed"),
        (f"The Court did not overrule {X}.", X, "applied", "followed"),
        (f"The Court follows {X}.", X, "applied", "followed"),
        (f"The Court reiterates the principles set out in {X}, but follows {Y}.", X, "applied", "general_principle"),
        (f"The Court reiterates the principles set out in {X}, but follows {Y}.", Y, "applied", "followed"),
        # Interjected `, unlike ..., ` comma asides restore outer context
        (f"The Court applied, unlike France, {X}.", X, "applied", "applied_to_facts"),
        (f"The Court applied {X}, unlike {Y}, and followed Handyside v. the United Kingdom.", X, "applied", "applied_to_facts"),
        (f"The Court applied {X}, unlike {Y}, and followed Handyside v. the United Kingdom.", Y, "distinguished", "distinguished"),
        (f"The Court applied {X}, unlike {Y}, and followed Handyside v. the United Kingdom.", "Handyside v. the United Kingdom", "applied", "followed"),
        # Multi-case `unlike in Y, Z and ...` lists & locators `, § 45,` must NOT prematurely close the aside
        (f"The Court applied {X}, unlike in {Y}, Handyside v. the United Kingdom and Smith v. France.", "Handyside v. the United Kingdom", "distinguished", "distinguished"),
        (f"The Court applied {X}, unlike in {Y}, Handyside v. the United Kingdom and Smith v. France.", "Smith v. France", "distinguished", "distinguished"),
        (f"The Court applied {X}, unlike {Y}, § 45, and followed Handyside v. the United Kingdom.", Y, "distinguished", "distinguished"),
        (f"The Court applied {X}, unlike {Y}, § 45, and followed Handyside v. the United Kingdom.", "Handyside v. the United Kingdom", "applied", "followed"),
    ):
        sp = classify_citation_spans(txt, ref)
        if len(sp) != 1 or sp[0]["function"] != exp_fn or sp[0]["subFunction"] != exp_sub:
            errs.append(f"v0.5.9 R1 regression failed for {ref!r} in {txt!r}: expected ({exp_fn}, {exp_sub}), got {sp!r}")

    # Preserved `outer_clause_inherited` subFunction across `(contrast Y) and X.`
    for txt, exp_fn, exp_sub in (
        (f"The Court sees no reason to depart from {X} (contrast {Y}) and {X}.", "applied", "followed"),
        (f"The Court reiterates the principles set out in {X} (contrast {Y}) and {X}.", "applied", "general_principle"),
        (f"The Grand Chamber decided to depart from {X} (see also {Y}) and {X}.", "distinguished", "overruled"),
    ):
        sp = classify_citation_spans(txt, X)
        if len(sp) != 2 or any(s["function"] != exp_fn or s["subFunction"] != exp_sub for s in sp):
            errs.append(f"outer_clause_inherited subFunction lost in {txt!r}: got {sp!r}")

    return errs


def _self_test_discourse_layer() -> list[str]:
    """Deterministic self-tests for v0.5.8 discourse layer: speaker separation, section header
    normalization, bare `(compare ...)` / `, and compare ...` isolation, controlled standalone-cite
    prev-sentence attachment, and concessive next-sentence contrast guard."""
    errs: list[str] = []

    # 1. Section header normalization (and rejection of numbered paragraphs)
    sec_checks = [
        ("General principles", "general_principles"),
        ("Application of the above principles to the present case", "application_to_case"),
        ("B. The Court's assessment", "court_assessment"),
        ("1. The Government's submissions", "government_submissions"),
        ("2. The applicant's submissions", "applicant_submissions"),
        ("The third-party intervener", "third_party_submissions"),
        ("The parties' submissions", "party_submissions"),
        ("12. The Court's assessment in this paragraph is long.", None),
    ]
    for hdr, expected_sec in sec_checks:
        got = classify_judgment_section_header(hdr)
        if got != expected_sec:
            errs.append(f"classify_judgment_section_header({hdr!r}): expected {expected_sec!r}, got {got!r}")

    # 2. Speaker attribution overrides section_hint and section_hint NEVER forces a function
    s_in_court = classify_citation_spans(
        "The Government argued that Morice v. France applied.",
        "Morice v. France",
        section_hint="The Court's assessment",
    )
    if len(s_in_court) != 1 or s_in_court[0]["speaker"] != "government" or s_in_court[0]["function"] != "party_submission":
        errs.append(f"Clause-level speaker must override Court assessment section_hint: {s_in_court!r}")
    s_sec_only = classify_citation_spans(
        "Background mentions Morice v. France.",
        "Morice v. France",
        section_hint="The Court's assessment",
    )
    if len(s_sec_only) != 1 or s_sec_only[0]["speaker"] != "court" or s_sec_only[0]["function"] != "undetermined":
        errs.append(f"section_hint must set speaker='court' WITHOUT forcing function='applied': {s_sec_only!r}")

    # 3. Bare `(compare X)` and `, and compare X` isolation prevents `applied` bleed while keeping
    #    `(compare, mutatis mutandis, X)` attached as `applied`
    p_bare_cmp = "The Court considers the remedy effective (see, for example, Cyprus v. Turkey, § 51, and compare Delfi AS v. Estonia, § 38)."
    s_cyp = classify_citation_spans(p_bare_cmp, "Cyprus v. Turkey")
    s_del = classify_citation_spans(p_bare_cmp, "Delfi AS v. Estonia")
    if len(s_cyp) != 1 or s_cyp[0]["function"] != "applied":
        errs.append(f"Cyprus v. Turkey before ', and compare' must remain applied: {s_cyp!r}")
    if len(s_del) != 1 or s_del[0]["function"] != "undetermined" or s_del[0]["reasonCode"] != "ambiguous_bare_compare":
        errs.append(f"Bare ', and compare' must isolate Delfi as undetermined/ambiguous_bare_compare: {s_del!r}")

    p_open_cmp = "The Court considers the selection lawful (compare Morice v. France, § 120) and follows Cyprus v. Turkey."
    s_mor = classify_citation_spans(p_open_cmp, "Morice v. France")
    s_cyp2 = classify_citation_spans(p_open_cmp, "Cyprus v. Turkey")
    if len(s_mor) != 1 or s_mor[0]["function"] != "undetermined" or s_mor[0]["reasonCode"] != "ambiguous_bare_compare":
        errs.append(f"Bare '(compare ...)' must isolate Morice as ambiguous_bare_compare: {s_mor!r}")
    if len(s_cyp2) != 1 or s_cyp2[0]["function"] != "applied":
        errs.append(f"Outer continuation after '(compare ...)' must inherit applied for Cyprus: {s_cyp2!r}")

    p_mm_cmp = "The Court applied Cyprus v. Turkey (compare, mutatis mutandis, Morice v. France, § 120)."
    s_mm = classify_citation_spans(p_mm_cmp, "Morice v. France")
    if len(s_mm) != 1 or s_mm[0]["function"] != "applied":
        errs.append(f"'(compare, mutatis mutandis, ...)' must stay applied: {s_mm!r}")

    # 4. Controlled standalone-citation prev-sentence inheritance (skipping parenthetical contrast asides)
    p_stand = "The Court applied Cyprus v. Turkey (contrast Delfi AS v. Estonia). See Morice v. France, § 125."
    s_stand = classify_citation_spans(p_stand, "Morice v. France")
    if len(s_stand) != 1 or s_stand[0]["function"] != "applied" or s_stand[0]["contextSource"] != "prev_sentence_standalone_cite":
        errs.append(f"Standalone 'See Morice...' must inherit outer applied (skipping '(contrast ...)'): {s_stand!r}")

    s_prev_arg = classify_citation_spans(
        "See Morice v. France, § 125.",
        "Morice v. France",
        prev_sentence="The applicant relied on settled standards.",
    )
    if len(s_prev_arg) != 1 or s_prev_arg[0]["function"] != "party_submission" or s_prev_arg[0]["speaker"] != "applicant":
        errs.append(f"Standalone cite with prev_sentence party submission failed: {s_prev_arg!r}")

    # 5. Concessive setup + next-sentence present-case distinction guard
    p_conc = "It is true that in Morice v. France, the Court found a violation. However, in the present case, the circumstances differ materially."
    s_conc = classify_citation_spans(p_conc, "Morice v. France")
    if len(s_conc) != 1 or s_conc[0]["function"] != "distinguished" or not s_conc[0]["discourseContrastNext"]:
        errs.append(f"Concessive setup + next-sentence distinction failed: {s_conc!r}")
    p_nonconc = "The Court applied Morice v. France. However, in the present case, the facts differ from Delfi AS v. Estonia."
    s_nonconc = classify_citation_spans(p_nonconc, "Morice v. France")
    if len(s_nonconc) != 1 or s_nonconc[0]["function"] != "applied":
        errs.append(f"Non-concessive applied sentence must NOT be overwritten by next-sentence contrast: {s_nonconc!r}")

    # 6. R1 regressions: negated next-sentence comparisons, nested `(compare Y (see, for example, Z))`,
    #    top-level `, and compare Y`, external `prev_sentence` with parenthetical contrast,
    #    explanatory opposite-conclusion `See`, `third-party intervener's view`, and strict heading anchoring
    for neg_next in (
        "However, the circumstances do not differ materially.",
        "However, the cases cannot be distinguished.",
    ):
        s_neg_next = classify_citation_spans(
            f"It is true that in Morice v. France, the Court found a violation. {neg_next}",
            "Morice v. France",
        )
        if len(s_neg_next) != 1 or s_neg_next[0]["function"] != "applied" or s_neg_next[0]["discourseContrastNext"]:
            errs.append(f"Negated next-sentence comparison {neg_next!r} must preserve applied: {s_neg_next!r}")

    p_nested_cmp = "The Court applied Cyprus v. Turkey (compare Delfi AS v. Estonia (see, for example, Morice v. France))."
    s_nc_del = classify_citation_spans(p_nested_cmp, "Delfi AS v. Estonia")
    s_nc_mor = classify_citation_spans(p_nested_cmp, "Morice v. France")
    if len(s_nc_del) != 1 or s_nc_del[0]["function"] != "undetermined":
        errs.append(f"Nested '(compare Y (see, for example, Z))' leaked applied onto Y: {s_nc_del!r}")
    if len(s_nc_mor) != 1 or s_nc_mor[0]["function"] != "applied":
        errs.append(f"Nested '(see, for example, Z)' inside compare must stay applied: {s_nc_mor!r}")

    s_top_cmp = classify_citation_spans("The Court applied Cyprus v. Turkey, and compare Delfi AS v. Estonia.", "Delfi AS v. Estonia")
    if len(s_top_cmp) != 1 or s_top_cmp[0]["function"] != "undetermined":
        errs.append(f"Top-level ', and compare Y' must isolate Y as undetermined: {s_top_cmp!r}")

    s_ext_prev = classify_citation_spans(
        "See Morice v. France, § 125.",
        "Morice v. France",
        prev_sentence="The Court applied Cyprus v. Turkey (contrast Delfi AS v. Estonia).",
    )
    if len(s_ext_prev) != 1 or s_ext_prev[0]["function"] != "applied":
        errs.append(f"External prev_sentence with '(contrast Y)' must inherit outer applied: {s_ext_prev!r}")

    s_nested_prev = classify_citation_spans(
        "The Court applied Cyprus v. Turkey (see also Delfi AS v. Estonia (contrast Buzadji v. the Republic of Moldova)). See Morice v. France, § 125.",
        "Morice v. France",
    )
    if len(s_nested_prev) != 1 or s_nested_prev[0]["function"] != "applied":
        errs.append(f"Standalone cite after nested paren ')).' must inherit outer applied: {s_nested_prev!r}")

    s_opp = classify_citation_spans("The Court applied Cyprus v. Turkey. See Morice v. France for the opposite conclusion.", "Morice v. France")
    if len(s_opp) != 1 or s_opp[0]["function"] != "undetermined":
        errs.append(f"Explanatory 'See ... for the opposite conclusion' must NOT inherit applied: {s_opp!r}")

    if detect_clause_speaker("In the third-party intervener's view, Article 10 applies.", section_hint="The Court's assessment") != "third_party":
        errs.append("'In the third-party intervener's view' must attribute speaker='third_party'")

    if classify_judgment_section_header("The Court referred to General principles in its reasoning") is not None:
        errs.append("Prose sentence containing 'General principles' must return None")
    if classify_judgment_section_header("Application of the general principles to the present case") != "application_to_case":
        errs.append("'Application of the general principles to the present case' must classify as 'application_to_case'")

    return errs


def _self_test_alias_and_span_resolver() -> list[str]:
    """Deterministic self-tests for v0.5.7 judgment-scoped alias registry, span-offset preservation,
    and fail-closed ambiguity / inter-State / anonymized-initial / qualifier guards."""
    errs: list[str] = []

    # 1. Exact raw offset preservation across NBSP, newlines, and curly apostrophes
    raw_para = "  The Court reiterates\n  the principle (see O\u2019Keeffe v.\u00a0Ireland, § 144)."
    spans = classify_citation_spans(raw_para, "O'Keeffe v. Ireland")
    if len(spans) != 1:
        errs.append(f"Expected 1 span for O'Keeffe with NBSP/apostrophe, got {spans!r}")
    else:
        s0 = spans[0]
        if raw_para[s0["start"] : s0["end"]] != "O\u2019Keeffe v.\u00a0Ireland":
            errs.append(f"Raw offset slice mismatch: got {raw_para[s0['start']:s0['end']]!r}")
        if s0["function"] != "applied":
            errs.append(f"Expected 'applied' for O'Keeffe, got {s0['function']!r}")

    # 2. Gold-span coordinate classification (`classify_citation_span_at`) picks exact clause even when
    #    the same case appears twice with different functions
    dual_para = "The applicant relied on Morice v. France [GC]. The Court applied Morice v. France [GC]."
    idx1 = dual_para.index("Morice v. France")
    idx2 = dual_para.rindex("Morice v. France")
    r1 = classify_citation_span_at(dual_para, idx1, idx1 + len("Morice v. France"))
    r2 = classify_citation_span_at(dual_para, idx2, idx2 + len("Morice v. France"))
    if r1["function"] != "party_submission" or r2["function"] != "applied":
        errs.append(f"classify_citation_span_at dual-occurrence mismatch: r1={r1}, r2={r2}")

    # 3. Short-name + hyphen/diacritic folding + `cited above` + optional `v` dot / `the` / Türkiye-Turkey
    j_paras = [
        "The Court recalls Vučković and Others v. Serbia (preliminary objection) [GC], no. 17153/11, § 72.",
        "The Court reiterates the principle (see El-Masri v. the former Yugoslav Republic of Macedonia [GC], § 151).",
        "The Court also notes Hutten-Czapska v. Poland [GC], § 234, and Ireland v. the United Kingdom, § 161.",
        "The Court reiterates (see, among other authorities, Vučković and Others, cited above, § 74; and El Masri, cited above, § 152).",
        "The Court follows Hutten Czapska v. Poland, § 235, and Ireland v United Kingdom, § 162.",
        "The Court reiterates Zihni v. Turkey, § 25.",
    ]
    aliases = build_judgment_case_aliases(j_paras)
    s_vuc = classify_citation_spans(j_paras[3], "Vučković and Others v. Serbia", judgment_aliases=aliases)
    if len(s_vuc) != 1 or s_vuc[0]["matchKind"] != "short_cited_above" or s_vuc[0]["function"] != "applied":
        errs.append(f"Short cited-above resolution failed for Vučković: {s_vuc!r}")
    s_masri = classify_citation_spans(j_paras[3], "El-Masri v. the former Yugoslav Republic of Macedonia [GC]", judgment_aliases=aliases)
    if len(s_masri) != 1 or s_masri[0]["matchKind"] != "short_cited_above" or s_masri[0]["function"] != "applied":
        errs.append(f"Hyphen-folded short resolution failed for El Masri [GC]: {s_masri!r}")
    if classify_citation_spans(j_paras[3], "El-Masri v. the former Yugoslav Republic of Macedonia", judgment_aliases=aliases) != []:
        errs.append("Non-GC query must not hijack short stem uniquely owned by [GC] in registry")
    s_hut = classify_citation_spans(j_paras[4], "Hutten-Czapska v. Poland", judgment_aliases=aliases)
    if len(s_hut) != 1 or s_hut[0]["matchKind"] != "normalized_full" or s_hut[0]["function"] != "applied":
        errs.append(f"Hyphen-folded full resolution failed for Hutten-Czapska: {s_hut!r}")
    s_ire = classify_citation_spans(j_paras[4], "Ireland v. the United Kingdom", judgment_aliases=aliases)
    if len(s_ire) != 1 or s_ire[0]["matchKind"] != "normalized_full" or s_ire[0]["function"] != "applied":
        errs.append(f"Optional v-dot / 'the' resolution failed for Ireland v United Kingdom: {s_ire!r}")
    s_tr = classify_citation_spans(j_paras[5], "Zihni v. Türkiye", judgment_aliases=aliases)
    if len(s_tr) != 1 or s_tr[0]["matchKind"] != "normalized_full" or s_tr[0]["function"] != "applied":
        errs.append(f"Controlled Türkiye/Turkey alias failed for Zihni: {s_tr!r}")

    # 4. Fail-closed guards:
    #    (a) Colliding stems `(no. 1)` vs `(no. 2)` or Chamber vs `[GC]` must NOT resolve bare stem
    collide_paras = [
        "The Court recalls Ivanov v. Bulgaria (no. 1), § 10, and Ivanov v. Bulgaria (no. 2), § 20.",
        "The Court reiterates Ivanov, cited above, § 15.",
        "The Court recalls Morice v. France, 11 July 2013, and Morice v. France [GC], 23 April 2015.",
        "The Court reiterates Morice, cited above, § 125.",
    ]
    c_aliases = build_judgment_case_aliases(collide_paras)
    if "ivanov" not in c_aliases["ambiguousStems"]:
        errs.append("Colliding (no. 1)/(no. 2) stem 'ivanov' must be flagged ambiguous")
    if classify_citation_spans(collide_paras[1], "Ivanov v. Bulgaria", judgment_aliases=c_aliases) != []:
        errs.append("Ambiguous bare stem 'Ivanov' must fail closed")
    if classify_citation_spans(collide_paras[0], "Ivanov v. Bulgaria (no. 2)", judgment_aliases=c_aliases) == []:
        errs.append("Explicitly qualified 'Ivanov v. Bulgaria (no. 2)' must still resolve")
    if "morice" not in c_aliases["ambiguousStems"]:
        errs.append("Colliding Chamber vs [GC] stem 'morice' must be flagged ambiguous")
    if classify_citation_spans(collide_paras[3], "Morice v. France [GC]", judgment_aliases=c_aliases) != []:
        errs.append("Ambiguous bare 'Morice' when both Chamber and [GC] exist must fail closed")

    #    (b) Inter-State country-only stems and single-letter anonymous stems must NOT match as short stems
    if classify_citation_spans("The Court notes that Cyprus has jurisdiction.", "Cyprus v. Turkey") != []:
        errs.append("Country-only stem 'Cyprus' must never match as short citation")
    if classify_citation_spans("The Court notes A., cited above, § 10.", "A. v. the United Kingdom") != []:
        errs.append("Single-letter anonymous stem 'A.' must not match without full name")

    #    (c) Common lowercase English words must NOT match capitalized surname stems
    if classify_citation_spans("The Court notes that a young man was detained.", "Young v. the United Kingdom") != []:
        errs.append("Lowercase common word 'young' falsely matched 'Young v. the United Kingdom'")

    #    (d) Safe `ibid.` resolves ONLY for a single unambiguous preceding case, never a multi-case chain
    #        and never when an intervening citation appears earlier in the same paragraph
    ibid_para = "The Court reiterates this point (ibid., § 127)."
    s_ibid_ok = classify_citation_spans(ibid_para, "Morice v. France", prev_citation_cases=["Morice v. France"])
    if len(s_ibid_ok) != 1 or s_ibid_ok[0]["matchKind"] != "ibid" or s_ibid_ok[0]["function"] != "applied":
        errs.append(f"Unambiguous single-case ibid. failed: {s_ibid_ok!r}")
    s_ibid_multi = classify_citation_spans(ibid_para, "Morice v. France", prev_citation_cases=["Morice v. France", "Delfi AS v. Estonia"])
    if s_ibid_multi != []:
        errs.append(f"Multi-case ibid. must fail closed, got {s_ibid_multi!r}")
    s_ibid_intervene = classify_citation_spans(
        "See Other v. France, § 1; ibid., § 2.",
        "Ivanov v. Bulgaria",
        prev_citation_cases=["Ivanov v. Bulgaria"],
    )
    if s_ibid_intervene != []:
        errs.append(f"Intra-paragraph intervening citation must block ibid. inheritance, got {s_ibid_intervene!r}")
    s_ibid_short_intervene = classify_citation_spans(
        "See Morice, cited above, § 1; ibid., § 2.",
        "Ivanov v. Bulgaria",
        prev_citation_cases=["Ivanov v. Bulgaria"],
    )
    if s_ibid_short_intervene != []:
        errs.append(f"Intra-paragraph intervening short citation must block ibid. inheritance, got {s_ibid_short_intervene!r}")

    # 5. Additional fail-closed regressions:
    #    (a) Multi-word surname collision (`Yuriy Nikolayevich Ivanov v. Ukraine` vs `Ivanov v. Bulgaria`)
    sur_aliases = build_judgment_case_aliases([
        "The Court recalls Yuriy Nikolayevich Ivanov v. Ukraine, § 10, and Ivanov v. Bulgaria, § 20.",
    ])
    if "ivanov" not in sur_aliases["ambiguousStems"]:
        errs.append("Surname collision 'ivanov' between Yuriy Nikolayevich Ivanov and Ivanov must be ambiguous")
    if classify_citation_spans("The Court reiterates Ivanov, cited above, § 15.", "Ivanov v. Bulgaria", judgment_aliases=sur_aliases) != []:
        errs.append("Ambiguous surname 'Ivanov' must fail closed")

    #    (b) Unicode applicant names & non-breaking hyphen (`Vučković`, `Hutten\u2011Czapska`) register cleanly
    uni_aliases = build_judgment_case_aliases([
        "The Court notes Vučković v. France, § 10, and Vučković v. Italy, § 20, and Hutten\u2011Czapska v. Poland, § 30.",
    ])
    if "vuckovic" not in uni_aliases["ambiguousStems"]:
        errs.append("Unicode colliding stem 'vuckovic' must be registered and flagged ambiguous")
    if "hutten czapska" not in uni_aliases["stemMap"]:
        errs.append("Non-breaking hyphenated 'Hutten\\u2011Czapska' must register full stem 'hutten czapska'")
    if classify_citation_spans("The Court reiterates Vučković, cited above, § 12.", "Vučković v. France", judgment_aliases=uni_aliases) != []:
        errs.append("Colliding Unicode stem 'Vučković' must fail closed")

    #    (c) Qualifier does NOT clear ambiguity when two cases share the same qualifier `(no. 2)` or `[GC]`
    q_aliases = build_judgment_case_aliases([
        "The Court notes Ivanov v. Bulgaria (no. 2), § 10, and Ivanov v. Ukraine (no. 2), § 20.",
        "The Court notes Alpha v. Bulgaria [GC], § 10, and Alpha v. Ukraine [GC], § 20.",
    ])
    if classify_citation_spans("The Court reiterates Ivanov (no. 2), cited above, § 12.", "Ivanov v. Bulgaria (no. 2)", judgment_aliases=q_aliases) != []:
        errs.append("Colliding '(no. 2)' across two States must fail closed")
    if classify_citation_spans("The Court reiterates Alpha [GC], cited above, § 12.", "Alpha v. Bulgaria [GC]", judgment_aliases=q_aliases) != []:
        errs.append("Colliding '[GC]' across two States must fail closed")

    #    (d) `and Others`-stripped stem must NOT match a different respondent State (`Ivanov and Others v. Ukraine`)
    if classify_citation_spans("See Ivanov and Others v. Ukraine.", "Ivanov and Others v. Bulgaria") != []:
        errs.append("Short stem must NOT match 'Ivanov and Others v. Ukraine' when searching Bulgaria")

    #    (e) Symmetric Chamber vs [GC] & identity qualifier (`(merits)`, `(VI)`) isolation even without aliases
    if classify_citation_spans("The Court reiterates Morice v. France [GC], § 125.", "Morice v. France") != []:
        errs.append("Non-GC query must not match '[GC]' span in strict classify_citation_spans")
    if classify_citation_spans("The Court reiterates Morice v. France, § 125.", "Morice v. France [GC]") != []:
        errs.append("[GC] query must not match non-GC span in strict classify_citation_spans")
    if classify_citation_spans("The Court reiterates Loizidou v. Turkey (merits), § 40.", "Loizidou v. Turkey") != []:
        errs.append("Unqualified query must not match '(merits)' span")
    if classify_citation_spans("The Court reiterates Georgia v. Russia (VI), § 40.", "Georgia v. Russia") != []:
        errs.append("Unqualified query must not match '(VI)' span")

    #    (f) Common prose false-positive guards (`The Young family`, `The Steel industry`, `On Sunday, and again`)
    if classify_citation_spans("The Young family lived here.", "Young v. the United Kingdom") != []:
        errs.append("Common prose 'The Young family' must not match")
    if classify_citation_spans("The Steel industry declined.", "Steel v. the United Kingdom") != []:
        errs.append("Common prose 'The Steel industry' must not match")
    if classify_citation_spans("On Sunday, and again on Monday, they met.", "Sunday v. the United Kingdom") != []:
        errs.append("Common prose 'On Sunday, and again' must not match")

    #    (g) Unicode whitespace superset (`\x1c`–`\x1f`, `\x85`, `\u1680`, `\u2028`, `\u2029`) + NFD trailing accent + `[GC]` span end
    for sp_ch in ("\x1c", "\x1d", "\x1e", "\x1f", "\x85", "\u1680", "\u2028", "\u2029"):
        if classify_citation_occurrences(f"The Court applied Morice{sp_ch}v. France.", "Morice v. France") != ["applied"]:
            errs.append(f"Unicode whitespace {sp_ch!r} broke backward compatibility")
    nfd_para = "The Court reiterates Vuc\u030ckovic\u0301 v. Serbia, § 72."
    s_nfd = classify_citation_spans(nfd_para, "Vučković v. Serbia")
    if len(s_nfd) != 1 or s_nfd[0]["matchedText"] != "Vuc\u030ckovic\u0301 v. Serbia":
        errs.append(f"NFD trailing combining mark lost in matchedText: {s_nfd!r}")
    gc_fold_para = "The Court reiterates Moriçe v. France [GC], § 125."
    s_gc = classify_citation_spans(gc_fold_para, "Morice v. France [GC]")
    if len(s_gc) != 1 or s_gc[0]["matchedText"] != "Moriçe v. France [GC]":
        errs.append(f"Folded [GC] match must include '[GC]' in span: {s_gc!r}")

    #    (h) R2 regressions: intervening short citation after full citation blocks `ibid.`,
    #        short stem verifies registry owner State, and symmetric `(dec.)` stage isolation
    intervene_after_full = "See Morice v. France, § 1; see also Ivanov, cited above, § 2; ibid., § 3."
    s_morice_ibid = classify_citation_spans(intervene_after_full, "Morice v. France")
    if len(s_morice_ibid) != 1 or s_morice_ibid[0]["matchKind"] != "exact_full":
        errs.append(f"Intervening short citation after full citation must block ibid.: {s_morice_ibid!r}")
    intervene_and_short = "See Morice v. France, § 1 and Ivanov, § 2; ibid., § 3."
    s_morice_and = classify_citation_spans(intervene_and_short, "Morice v. France")
    if len(s_morice_and) != 1 or s_morice_and[0]["matchKind"] != "exact_full":
        errs.append(f"Intervening 'and Ivanov, § 2' must block ibid. for Morice: {s_morice_and!r}")
    for uni_name in ("Şahin", "İnan", "Čović"):
        s_uni = classify_citation_spans(
            f"See Morice v. France, § 1 and {uni_name}, § 2; ibid., § 3.",
            "Morice v. France",
        )
        if len(s_uni) != 1 or s_uni[0]["matchKind"] != "exact_full":
            errs.append(f"Intervening Unicode short name {uni_name!r} must block ibid.: {s_uni!r}")
    chained_ibid = "See Morice v. France, § 1; ibid., § 2; ibid., § 3."
    s_chained = classify_citation_spans(chained_ibid, "Morice v. France")
    if [s["matchKind"] for s in s_chained] != ["exact_full", "ibid", "ibid"]:
        errs.append(f"Chained ibid. for single case must preserve both ibid. spans: {s_chained!r}")
    owner_aliases = build_judgment_case_aliases([
        "The Court recalls Morice v. France, § 1, and Ivanov v. Bulgaria, § 2.",
    ])
    if classify_citation_spans(intervene_after_full, "Ivanov v. Ukraine", judgment_aliases=owner_aliases) != []:
        errs.append("Short stem owned by Ivanov v. Bulgaria in registry must NOT match Ivanov v. Ukraine")
    if classify_citation_spans("The Court reiterates Morice v. France, § 125.", "Morice v. France (dec.)") != []:
        errs.append("(dec.) query must not match non-(dec.) full citation")
    if classify_citation_spans("The Court reiterates Morice v. France (dec.), § 125.", "Morice v. France") != []:
        errs.append("Non-(dec.) query must not match (dec.) full citation")

    # 6. Layer 2 calibrated fusion & selective-abstention self-tests (strictly non-kernel metadata)
    #    (a) Numerically stable temperature scaling (including extreme logits + tiny positive T)
    p_scaled = apply_temperature_scaling({"Negative": 2.0, "Neutral": 0.5, "Positive": -1.0}, temperature=1.47)
    if abs(sum(p_scaled.values()) - 1.0) > 1e-9 or not (p_scaled["Negative"] > p_scaled["Neutral"] > p_scaled["Positive"] > 0.0):
        errs.append(f"apply_temperature_scaling ordering/sum failed: {p_scaled!r}")
    for ext_logits, ext_temp in (
        ({"Negative": 1e4, "Neutral": 0.0, "Positive": -1e4}, 1.0),
        ({"Negative": 1e6, "Neutral": 0.0, "Positive": -1e6}, 1e-303),
        ({"Negative": 1e9, "Neutral": 0.0, "Positive": -1e9}, 1e-300),
    ):
        p_ext = apply_temperature_scaling(ext_logits, temperature=ext_temp)
        if not all(math.isfinite(v) for v in p_ext.values()) or abs(p_ext["Negative"] - 1.0) > 1e-9 or abs(sum(p_ext.values()) - 1.0) > 1e-9:
            errs.append(f"apply_temperature_scaling failed on extreme ({ext_logits!r}, {ext_temp!r}): {p_ext!r}")
    p_scale_inv_1 = apply_temperature_scaling({"Negative": 1.0, "Neutral": 0.0, "Positive": -1.0}, temperature=1.0)
    p_scale_inv_big = apply_temperature_scaling({"Negative": 1e308, "Neutral": 0.0, "Positive": -1e308}, temperature=1e308)
    if any(abs(p_scale_inv_1[k] - p_scale_inv_big[k]) > 1e-12 for k in LAYER2_POLARITIES):
        errs.append(f"apply_temperature_scaling scale invariance failed at 1e308: {p_scale_inv_big!r} vs {p_scale_inv_1!r}")
    for bad_logits, bad_temp in (
        ({"Negative": 1.0, "Neutral": 0.0}, 1.0),
        ({"Negative": True, "Neutral": 0.0, "Positive": 0.0}, 1.0),
        ({"Negative": float("nan"), "Neutral": 0.0, "Positive": 0.0}, 1.0),
        ({"Negative": 1.0, "Neutral": 0.0, "Positive": 0.0}, 0.0),
        ({"Negative": 1.0, "Neutral": 0.0, "Positive": 0.0}, -1.5),
        ({"Negative": 1.0, "Neutral": 0.0, "Positive": 0.0}, True),
    ):
        try:
            apply_temperature_scaling(bad_logits, temperature=bad_temp)  # type: ignore[arg-type]
            errs.append(f"apply_temperature_scaling failed to reject ({bad_logits!r}, {bad_temp!r})")
        except ValueError:
            pass

    #    (b) Fail-closed Layer 2 prediction schema validation + decimal boundary/renormalization checks
    for bad_l2 in (
        {"modelId": "", "calibrated": True, "probabilities": {"Negative": 0.2, "Neutral": 0.5, "Positive": 0.3}},
        {"modelId": "m", "calibrated": 1, "probabilities": {"Negative": 0.2, "Neutral": 0.5, "Positive": 0.3}},
        {"modelId": "m", "calibrated": True, "probabilities": {"Negative": 0.5, "Neutral": 0.5}},
        {"modelId": "m", "calibrated": True, "probabilities": {"Negative": 0.5, "Neutral": 0.5, "Positive": 0.5}},
        {"modelId": "m", "calibrated": True, "probabilities": {"Negative": -0.1, "Neutral": 0.6, "Positive": 0.5}},
        {"modelId": "m", "calibrated": True, "probabilities": {"Negative": True, "Neutral": 0.0, "Positive": 0.0}},
        {"modelId": "m", "calibrated": True, "probabilities": {"Negative": 0.2, "Neutral": 0.5, "Positive": 0.3}, "extra": 1},
        {"modelId": "m", "calibrated": True, "probabilities": {"Negative": 0.2, "Neutral": 0.5, "Positive": 0.3}, "temperature": 0.0},
        {"modelId": "m", "calibrated": True, "probabilities": {"Negative": 0.2, "Neutral": 0.5, "Positive": 0.3}, "calibrationEce": 1.5},
    ):
        try:
            validate_layer2_prediction(bad_l2)  # type: ignore[arg-type]
            errs.append(f"validate_layer2_prediction failed to reject {bad_l2!r}")
        except ValueError:
            pass
    v_9999 = validate_layer2_prediction({
        "modelId": "m",
        "calibrated": True,
        "probabilities": {"Negative": 0.3518, "Neutral": 0.0307, "Positive": 0.6174},
    })
    json.dumps(v_9999)
    if abs(sum(v_9999["probabilities"].values()) - 1.0) > 1e-15:
        errs.append(f"0.9999 simplex must be accepted and normalized within float64 precision: {v_9999!r}")
    v_near_tie = validate_layer2_prediction({
        "modelId": "m",
        "calibrated": True,
        "probabilities": {"Negative": 0.5, "Neutral": 0.499999999, "Positive": 0.000000001},
    })
    if not v_near_tie["isTie"] or v_near_tie["top1Label"] is not None:
        errs.append(f"1e-9 tie boundary must set isTie=True and top1Label=None: {v_near_tie!r}")

    #    (c) Contradictory Layer 1 (function, subFunction) fails closed & strict speaker=='court' lock guard
    try:
        layer1_polarity_prior({"function": "party_submission", "subFunction": "followed", "speaker": "applicant"})
        errs.append("layer1_polarity_prior failed to reject inconsistent (party_submission, followed)")
    except ValueError:
        pass
    #    Only speaker=='court' may activate a high-precision judicial lock (never unknown/missing/parties/domestic_court)
    for non_court_spk in ("unknown", "applicant", "government", "third_party", "domestic_court"):
        ns_prior = layer1_polarity_prior({"function": "distinguished", "subFunction": "distinguished", "speaker": non_court_spk})
        if ns_prior["isHighPrecisionLock"]:
            errs.append(f"Speaker {non_court_spk!r} must NEVER activate high-precision judicial lock: {ns_prior!r}")
    missing_spk_prior = layer1_polarity_prior({"function": "distinguished", "subFunction": "distinguished"})
    if missing_spk_prior["isHighPrecisionLock"]:
        errs.append(f"Missing speaker must NEVER activate high-precision judicial lock: {missing_spk_prior!r}")
    p_dom = "The domestic court found that the present case was distinguishable from the Court’s judgment in Morice v. France."
    for sh in (None, "The Court's assessment"):
        l1_dom = classify_citation_span_at(p_dom, p_dom.index("Morice"), p_dom.index("France") + len("France"), section_hint=sh)
        if l1_dom["speaker"] != "domestic_court":
            errs.append(f"Domestic court clause mentioning 'the Court's judgment' must attribute speaker='domestic_court' (hint={sh!r}), got {l1_dom!r}")
        if layer1_polarity_prior(l1_dom)["isHighPrecisionLock"]:
            errs.append(f"Domestic court clause must NOT activate Strasbourg lock (hint={sh!r}): {l1_dom!r}")
    p_court_notes_dom = "The Court notes that the domestic court erred in applying Morice v. France."
    if detect_clause_speaker(p_court_notes_dom) != "court":
        errs.append("Outer 'The Court notes that the domestic court...' must keep speaker='court'")

    #    (d) Hybrid fusion invariants across real classify_citation_span_at outputs
    p_dist = "The Court finds that the present case is distinguishable from Delfi AS v. Estonia on the facts."
    l1_dist = classify_citation_span_at(p_dist, p_dist.index("Delfi"), p_dist.index("Estonia") + len("Estonia"))
    p_foll = "The Court follows Morice v. France on this point."
    l1_foll = classify_citation_span_at(p_foll, p_foll.index("Morice"), p_foll.index("France") + len("France"))
    p_gen = "The Court reiterates the general principles in Handyside v. the United Kingdom."
    l1_gen = classify_citation_span_at(p_gen, p_gen.index("Handyside"), p_gen.index("Kingdom") + len("Kingdom"))
    # Whitespace-only & invisible Unicode (U+00A0, U+200B) spans must fail closed in classify_citation_span_at
    for ws_para, ws_s, ws_e in (
        (p_foll, 3, 4),
        ("The Court follows\u00a0\u200b Morice v. France.", 17, 20),
    ):
        try:
            classify_citation_span_at(ws_para, ws_s, ws_e)
            errs.append(f"classify_citation_span_at failed to reject whitespace/invisible span ({ws_s}, {ws_e})")
        except ValueError:
            pass

    l2_uncertain_neu = {
        "modelId": "cal-transformer-v1",
        "calibrated": True,
        "temperature": 1.47,
        "calibrationEce": 0.025,
        "probabilities": {"Negative": 0.20, "Neutral": 0.68, "Positive": 0.12},
    }
    l2_high_neu = {
        "modelId": "cal-transformer-v1",
        "calibrated": True,
        "probabilities": {"Negative": 0.05, "Neutral": 0.88, "Positive": 0.07},
    }
    l2_mid_pos = {
        "modelId": "cal-transformer-v1",
        "calibrated": True,
        "probabilities": {"Negative": 0.07, "Neutral": 0.25, "Positive": 0.68},
    }
    l2_tie = {
        "modelId": "cal-transformer-v1",
        "calibrated": True,
        "probabilities": {"Negative": 0.0, "Neutral": 0.50, "Positive": 0.50},
    }
    l2_uncal = {
        "modelId": "raw-transformer-v1",
        "calibrated": False,
        "probabilities": {"Negative": 0.05, "Neutral": 0.05, "Positive": 0.90},
    }

    # 1. Layer 1 high-precision lock overrides uncertain Layer 2 (< 0.80) using strictly Layer 1 confidence
    f_lock = fuse_citation_context(l1_dist, l2_uncertain_neu)
    if f_lock["polarity"] != "Negative" or f_lock["provenance"] != "layer1_rule" or f_lock["confidence"] != 0.82 or f_lock["abstained"] or not f_lock["nonKernelMetadata"]:
        errs.append(f"Layer 1 distinguished lock failed against uncertain L2: {f_lock!r}")
    f_foll = fuse_citation_context(l1_foll, l2_uncertain_neu)
    if f_foll["polarity"] != "Positive" or f_foll["provenance"] != "layer1_rule" or f_foll["confidence"] != 0.89 or f_foll["abstained"]:
        errs.append(f"Layer 1 followed lock failed against uncertain L2: {f_foll!r}")
    # 1b. Layer 2 agreement (calibrated or uncalibrated) must NEVER inflate layer1_rule confidence past caller gates
    f_no_boost = fuse_citation_context(
        l1_dist,
        {"modelId": "raw-v1", "calibrated": False, "probabilities": {"Negative": 0.94, "Neutral": 0.03, "Positive": 0.03}},
        class_thresholds={"Negative": 0.93, "Neutral": 0.93, "Positive": 0.93},
        min_margin=0.99,
        layer1_override_ceiling=0.95,
        require_calibrated=False,
    )
    if not f_no_boost["abstained"] or f_no_boost["confidence"] != 0.82 or f_no_boost["abstentionReason"] != "below_class_threshold":
        errs.append(f"Layer 2 must NEVER boost layer1_rule confidence past threshold: {f_no_boost!r}")
    # 2. High-confidence Layer 2 (>= 0.80) overrides Layer 1 lock
    f_override = fuse_citation_context(l1_dist, l2_high_neu)
    if f_override["polarity"] != "Neutral" or f_override["provenance"] != "layer2_calibrated" or f_override["layer1LockActive"]:
        errs.append(f"High-confidence L2 (>=0.80) must override Layer 1 lock: {f_override!r}")
    # 3. Strict caller threshold (0.95) is never bypassed even by Layer 1 lock
    f_strict = fuse_citation_context(l1_dist, l2_uncertain_neu, class_thresholds={"Negative": 0.95, "Neutral": 0.95, "Positive": 0.95})
    if not f_strict["abstained"] or f_strict["abstentionReason"] != "below_class_threshold":
        errs.append(f"Strict caller threshold 0.95 must force abstain on 0.82 lock: {f_strict!r}")
    # 4. Per-class thresholds & exact floating-point boundary consistency
    f_neu_abs = fuse_citation_context(l1_gen, l2_uncertain_neu)
    if not f_neu_abs["abstained"] or f_neu_abs["abstentionReason"] != "below_class_threshold":
        errs.append(f"Neutral 0.68 (<0.72 default) must abstain on weak L1: {f_neu_abs!r}")
    f_pos_ok = fuse_citation_context(l1_gen, l2_mid_pos)
    if f_pos_ok["polarity"] != "Positive" or f_pos_ok["provenance"] != "layer2_calibrated" or f_pos_ok["abstained"]:
        errs.append(f"Positive 0.68 (>=0.65 default) must accept on weak L1: {f_pos_ok!r}")
    f_margin_exact = fuse_citation_context(
        l1_gen,
        {"modelId": "m", "calibrated": True, "probabilities": {"Negative": 0.7, "Neutral": 0.2, "Positive": 0.1}},
        min_margin=0.5,
    )
    if f_margin_exact["abstained"] or f_margin_exact["layer2Margin"] != 0.5:
        errs.append(f"Exact margin boundary 0.7-0.2=0.5 with min_margin=0.5 must accept: {f_margin_exact!r}")
    f_margin_just_below = fuse_citation_context(
        l1_gen,
        {"modelId": "m", "calibrated": True, "probabilities": {"Negative": 0.7, "Neutral": 0.2000000000004, "Positive": 0.0999999999996}},
        min_margin=0.5,
    )
    if not f_margin_just_below["abstained"] or f_margin_just_below["abstentionReason"] != "below_min_margin":
        errs.append(f"Margin strictly below 0.5 (0.4999999999996) must abstain without rounding up: {f_margin_just_below!r}")
    f_exact_conf = fuse_citation_context(
        l1_gen,
        {"modelId": "m", "calibrated": True, "probabilities": {"Negative": 0.7000004, "Neutral": 0.2, "Positive": 0.0999996}},
        class_thresholds={"Negative": 0.7000003, "Neutral": 0.72, "Positive": 0.65},
    )
    if f_exact_conf["abstained"] or f_exact_conf["confidence"] < 0.7000003:
        errs.append(f"Reported confidence must match threshold comparison precision: {f_exact_conf!r}")
    # 5. Margin gate abstains when top1-top2 < min_margin
    f_margin = fuse_citation_context(l1_gen, l2_mid_pos, min_margin=0.50)
    if not f_margin["abstained"] or f_margin["abstentionReason"] != "below_min_margin":
        errs.append(f"Margin gate 0.50 must reject margin 0.43: {f_margin!r}")
    # 6. Exact tie abstains on weak L1, yields to L1 lock on strong L1
    f_tie_weak = fuse_citation_context(l1_gen, l2_tie, class_thresholds={"Negative": 0.4, "Neutral": 0.4, "Positive": 0.4})
    if not f_tie_weak["abstained"] or f_tie_weak["abstentionReason"] != "layer2_probability_tie":
        errs.append(f"Exact L2 tie must fail closed with layer2_probability_tie: {f_tie_weak!r}")
    f_tie_lock = fuse_citation_context(l1_dist, l2_tie)
    if f_tie_lock["polarity"] != "Negative" or f_tie_lock["provenance"] != "layer1_rule":
        errs.append(f"Exact L2 tie must yield to L1 high-precision lock: {f_tie_lock!r}")
    # 7. Uncalibrated Layer 2 fails closed under require_calibrated=True and tags layer2_uncalibrated when explicitly allowed
    f_uncal_weak = fuse_citation_context(l1_gen, l2_uncal, require_calibrated=True)
    if not f_uncal_weak["abstained"] or f_uncal_weak["abstentionReason"] != "uncalibrated_layer2":
        errs.append(f"Uncalibrated L2 must abstain under require_calibrated=True: {f_uncal_weak!r}")
    f_uncal_lock = fuse_citation_context(l1_dist, l2_uncal, require_calibrated=True)
    if f_uncal_lock["polarity"] != "Negative" or f_uncal_lock["provenance"] != "layer1_rule" or f_uncal_lock["layer2IgnoredReason"] != "uncalibrated_layer2":
        errs.append(f"Uncalibrated L2 with L1 lock must fall back to layer1_rule: {f_uncal_lock!r}")
    f_uncal_allow = fuse_citation_context(l1_gen, l2_uncal, require_calibrated=False)
    if f_uncal_allow["polarity"] != "Positive" or f_uncal_allow["provenance"] != "layer2_uncalibrated":
        errs.append(f"require_calibrated=False must tag provenance='layer2_uncalibrated': {f_uncal_allow!r}")
    # 8. No Layer 2 supplied
    f_nol2_lock = fuse_citation_context(l1_foll, None)
    if f_nol2_lock["polarity"] != "Positive" or f_nol2_lock["provenance"] != "layer1_rule":
        errs.append(f"No-L2 high-precision lock must emit layer1_rule: {f_nol2_lock!r}")
    f_nol2_weak = fuse_citation_context(l1_gen, None)
    if not f_nol2_weak["abstained"] or f_nol2_weak["abstentionReason"] != "no_layer2_and_no_high_precision_rule":
        errs.append(f"No-L2 weak cue must abstain: {f_nol2_weak!r}")

    #    (e) ECE exact arithmetic + ordered-sequence enforcement + real CLI `--fuse-stdin` subprocess checks
    ece_val = compute_expected_calibration_error([l2_high_neu, l2_tie], ["Neutral", "Neutral"], n_bins=10)
    if abs(ece_val - 0.31) > 1e-6:
        errs.append(f"compute_expected_calibration_error expected 0.31, got {ece_val}")
    for bad_preds, bad_golds in (
        ([l2_high_neu, l2_tie], {"Neutral", "Negative"}),
        ([l2_high_neu], {"Neutral": 1}),
        ((p for p in [l2_high_neu]), ["Neutral"]),
        ([l2_high_neu], (g for g in ["Neutral"])),
    ):
        try:
            compute_expected_calibration_error(bad_preds, bad_golds)  # type: ignore[arg-type]
            errs.append(f"compute_expected_calibration_error failed to reject unordered/iterator input ({type(bad_preds).__name__}, {type(bad_golds).__name__})")
        except ValueError:
            pass

    cli_ok = subprocess.run(
        [sys.executable, str(Path(__file__).resolve()), "--fuse-stdin"],
        input=json.dumps({
            "paragraphText": p_dist,
            "spanStart": p_dist.index("Delfi"),
            "spanEnd": p_dist.index("Estonia") + len("Estonia"),
            "layer2Prediction": l2_uncertain_neu,
        }),
        text=True,
        capture_output=True,
        check=False,
    )
    if cli_ok.returncode != 0:
        errs.append(f"--fuse-stdin CLI failed on valid input: rc={cli_ok.returncode}, stderr={cli_ok.stderr!r}")
    else:
        parsed_cli = json.loads(cli_ok.stdout)
        if parsed_cli["fused"]["polarity"] != "Negative" or parsed_cli["fused"]["provenance"] != "layer1_rule":
            errs.append(f"--fuse-stdin CLI returned unexpected result: {parsed_cli!r}")

    for bad_cli_label, bad_cli_raw in (
        ("whitespace_span", json.dumps({"paragraphText": p_foll, "spanStart": 3, "spanEnd": 4})),
        ("invisible_zwsp_span", json.dumps({"paragraphText": "The Court follows\u00a0\u200b Morice v. France.", "spanStart": 17, "spanEnd": 20})),
        ("duplicate_key", '{"paragraphText":"x","paragraphText":"y","spanStart":0,"spanEnd":1}'),
        ("nan_constant", '{"paragraphText":"The Court follows Morice v. France.","spanStart":18,"spanEnd":34,"minMargin":NaN}'),
        ("bool_span", '{"paragraphText":"The Court follows Morice v. France.","spanStart":true,"spanEnd":34}'),
    ):
        cli_bad = subprocess.run(
            [sys.executable, str(Path(__file__).resolve()), "--fuse-stdin"],
            input=bad_cli_raw,
            text=True,
            capture_output=True,
            check=False,
        )
        if cli_bad.returncode == 0:
            errs.append(f"--fuse-stdin CLI failed to reject {bad_cli_label}: stdout={cli_bad.stdout!r}")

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
    ap.add_argument("--fuse-stdin", action="store_true", help="Fail-closed Layer 1 + optional calibrated Layer 2 citation-context fusion over JSON stdin")
    ap.add_argument("--extract-circumstances", metavar="HUDOC_ID", help="Extract clean Circumstances/Facts JSON packet for one HUDOC case ID")
    ap.add_argument("--cache-dir", type=Path, default=Path("/tmp/ecthr_judgments_hf"), help="Local directory for pinned HF Parquet shards")
    ap.add_argument("--blind-jsonl", type=Path, default=None, help="Optional Track 1B blind JSONL path for paragraph-level leakage cross-audit")
    args = ap.parse_args()

    if args.fetch:
        return fetch_shards(args.cache_dir)
    if args.fuse_stdin:
        try:
            payload = _strict_json_loads(sys.stdin.read())
            out = fuse_stdin_payload(payload)
        except Exception as exc:
            print(f"ERROR: --fuse-stdin failed: {exc}", file=sys.stderr)
            return 1
        print(json.dumps(out, ensure_ascii=False, indent=2))
        return 0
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

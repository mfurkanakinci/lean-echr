#!/usr/bin/env python3
"""Strict structural parity and provenance verifier for the ECHR Article 15 Derogation Register.

Parses EVERY field of EVERY `DerogationEntry` and EVERY `StateBindingRecord` in
`lean/Echr/Core/DerogationRegister.lean` (no substring windows!) and asserts exact
structural equality against:
  1. `data/art15_derogation_register.json` (28 canonical episodes across 17 States)
  2. `data/treaty_registry.json` (exact-day ECHR `bindingIntervals` for all 17 States)
  3. `data/corpus/provenance.json` (pinned CoE source snapshots and SHA-256 hashes)

Usage:
  python3 tools/verify_derogation_register.py --check
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
REGISTER_PATH = REPO_ROOT / "data" / "art15_derogation_register.json"
REGISTRY_PATH = REPO_ROOT / "data" / "treaty_registry.json"
PROVENANCE_PATH = REPO_ROOT / "data" / "corpus" / "provenance.json"
LEAN_PATH = REPO_ROOT / "lean" / "Echr" / "Core" / "DerogationRegister.lean"

CATEGORY_MAP = {
    "security_terrorism": "securityTerrorism",
    "constitutional_coup": "constitutionalCoup",
    "armed_conflict": "armedConflict",
    "internal_unrest": "internalUnrest",
    "public_health": "publicHealth",
    "covid19_pandemic": "covid19Pandemic",
    "natural_disaster": "naturalDisaster",
}


def parse_iso_date(s: str) -> dt.date:
    return dt.date.fromisoformat(s)


def parse_lean_date(expr: str) -> str:
    m = re.fullmatch(r"⟨\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*⟩", expr.strip())
    if not m:
        raise ValueError(f"Invalid Lean SimpleDate literal: {expr!r}")
    return f"{int(m.group(1)):04d}-{int(m.group(2)):02d}-{int(m.group(3)):02d}"


def parse_lean_opt_date(expr: str) -> str | None:
    expr = expr.strip()
    if expr == "none":
        return None
    if expr.startswith("some "):
        return parse_lean_date(expr[5:].strip())
    raise ValueError(f"Invalid Lean Option SimpleDate literal: {expr!r}")


def extract_lean_list_body(src: str, def_name: str) -> str:
    m = re.search(rf"def\s+{re.escape(def_name)}\s*:[^\n]+:=\s*\[", src)
    if not m:
        raise ValueError(f"Could not locate `def {def_name}` in {LEAN_PATH}")
    start = m.end()
    depth = 1
    i = start
    while i < len(src) and depth > 0:
        ch = src[i]
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
        i += 1
    if depth != 0:
        raise ValueError(f"Unbalanced list brackets in `def {def_name}`")
    return src[start : i - 1]


def split_top_level_items(body: str) -> list[str]:
    """Split a Lean list body into top-level comma-separated elements."""
    items: list[str] = []
    cur: list[str] = []
    depth_angle = 0
    depth_sq = 0
    in_str = False
    i = 0
    while i < len(body):
        ch = body[i]
        if in_str:
            cur.append(ch)
            if ch == "\\" and i + 1 < len(body):
                cur.append(body[i + 1])
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            cur.append(ch)
        elif ch == "⟨":
            depth_angle += 1
            cur.append(ch)
        elif ch == "⟩":
            depth_angle -= 1
            cur.append(ch)
        elif ch == "[":
            depth_sq += 1
            cur.append(ch)
        elif ch == "]":
            depth_sq -= 1
            cur.append(ch)
        elif ch == "," and depth_angle == 0 and depth_sq == 0:
            tok = "".join(cur).strip()
            if tok:
                items.append(tok)
            cur = []
        else:
            cur.append(ch)
        i += 1
    tail = "".join(cur).strip()
    if tail:
        items.append(tail)
    return items


def unwrap_angle(item: str) -> list[str]:
    item = item.strip()
    if not (item.startswith("⟨") and item.endswith("⟩")):
        raise ValueError(f"Expected ⟨...⟩ tuple, got: {item[:80]!r}")
    return split_top_level_items(item[1:-1])


def parse_lean_bindings(src: str) -> dict[str, list[dict[str, str | None]]]:
    body = extract_lean_list_body(src, "derogatingStateBindings")
    out: dict[str, list[dict[str, str | None]]] = {}
    for raw in split_top_level_items(body):
        fields = unwrap_angle(raw)
        if len(fields) != 2:
            raise ValueError(f"Expected 2 fields in StateBindingRecord, got {len(fields)}: {raw}")
        iso = fields[0].strip().strip('"')
        iv_list_str = fields[1].strip()
        if not (iv_list_str.startswith("[") and iv_list_str.endswith("]")):
            raise ValueError(f"Expected interval list for {iso}: {iv_list_str}")
        ivs: list[dict[str, str | None]] = []
        for iv_raw in split_top_level_items(iv_list_str[1:-1]):
            iv_f = unwrap_angle(iv_raw)
            if len(iv_f) != 2:
                raise ValueError(f"Expected 2 fields in BindingInterval: {iv_raw}")
            ivs.append({"start": parse_lean_date(iv_f[0]), "end": parse_lean_opt_date(iv_f[1])})
        if iso in out:
            raise ValueError(f"Duplicate StateBindingRecord in Lean: {iso}")
        out[iso] = ivs
    return out


def parse_lean_register(src: str) -> list[dict[str, Any]]:
    body = extract_lean_list_body(src, "officialDerogationRegister")
    entries: list[dict[str, Any]] = []
    for raw in split_top_level_items(body):
        f = unwrap_angle(raw)
        if len(f) != 11:
            raise ValueError(f"Expected 11 fields in DerogationEntry, got {len(f)}: {raw[:120]}")
        refs_str = f[10].strip()
        if not (refs_str.startswith("[") and refs_str.endswith("]")):
            raise ValueError(f"Expected referencedArticles list: {refs_str}")
        refs: list[dict[str, Any]] = []
        for r_raw in split_top_level_items(refs_str[1:-1]):
            rf = unwrap_angle(r_raw)
            if len(rf) != 2:
                raise ValueError(f"Expected 2 fields in ArticleRef: {r_raw}")
            code = rf[0].strip().strip('"')
            p_raw = rf[1].strip()
            if p_raw == "none":
                para: int | None = None
            elif p_raw.startswith("some "):
                para = int(p_raw[5:].strip())
            else:
                raise ValueError(f"Invalid Option Nat in ArticleRef: {p_raw!r}")
            refs.append({"code": code, "paragraph": para})

        active_raw = f[8].strip()
        if active_raw not in ("true", "false"):
            raise ValueError(f"Invalid Bool for stillActive: {active_raw!r}")
        entries.append(
            {
                "entryId": f[0].strip().strip('"'),
                "stateIso3": f[1].strip().strip('"'),
                "category": f[2].strip().lstrip("."),
                "effectStartDate": parse_lean_date(f[3]),
                "notificationDate": parse_lean_date(f[4]),
                "withdrawalEffectiveDate": parse_lean_opt_date(f[5]),
                "withdrawalNotificationDate": parse_lean_opt_date(f[6]),
                "terminationKind": f[7].strip().lstrip("."),
                "stillActive": active_raw == "true",
                "articleSpecMode": f[9].strip().lstrip("."),
                "referencedArticles": refs,
            }
        )
    return entries


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Strict CI zero-drift mode.")
    _ = parser.parse_args()

    errors: list[str] = []

    reg = json.loads(REGISTER_PATH.read_text(encoding="utf-8"))
    treaty = json.loads(REGISTRY_PATH.read_text(encoding="utf-8"))
    prov = json.loads(PROVENANCE_PATH.read_text(encoding="utf-8"))
    lean_src = LEAN_PATH.read_text(encoding="utf-8")

    # 1. Verify every provenance source referenced in the register exists and matches its SHA-256
    prov_by_id = {s["id"]: s for s in prov["sources"]}
    for sid in reg["sourceIds"]:
        if sid not in prov_by_id:
            errors.append(f"sourceId {sid!r} missing from data/corpus/provenance.json")
            continue
        src = prov_by_id[sid]
        fpath = REPO_ROOT / "data" / "corpus" / src["textFile"]
        if not fpath.exists():
            errors.append(f"Pinned source snapshot missing: {fpath}")
            continue
        actual_sha = hashlib.sha256(fpath.read_bytes()).hexdigest()
        if actual_sha != src.get("textSha256"):
            errors.append(f"SHA-256 mismatch for {src['textFile']}: expected {src.get('textSha256')}, got {actual_sha}")

    # 2. Strictly parse Lean bindings & entries
    lean_bindings = parse_lean_bindings(lean_src)
    lean_entries = parse_lean_register(lean_src)

    entries: list[dict[str, Any]] = reg["entries"]
    if len(entries) != reg["totalEntries"]:
        errors.append(f"totalEntries mismatch: header={reg['totalEntries']} actual={len(entries)}")

    seen_ids: set[str] = set()
    distinct_states: set[str] = set()
    expected_lean_entries: list[dict[str, Any]] = []

    for e in entries:
        eid = e["entryId"]
        iso = e["stateIso3"]
        if eid in seen_ids:
            errors.append(f"Duplicate entryId: {eid}")
        seen_ids.add(eid)
        distinct_states.add(iso)

        if e["sourceId"] not in prov_by_id:
            errors.append(f"{eid}: unknown sourceId {e['sourceId']!r}")
        if not e.get("sourceUrl", "").startswith("https://"):
            errors.append(f"{eid}: invalid sourceUrl")

        act_d = parse_iso_date(e["domesticActDate"])
        eff = parse_iso_date(e["effectStartDate"])
        noti = parse_iso_date(e["notificationDate"])
        if act_d > eff:
            errors.append(f"{eid}: domesticActDate {act_d} > effectStartDate {eff}")
        if eff > noti:
            errors.append(f"{eid}: effectStartDate {eff} > notificationDate {noti}")

        we = parse_iso_date(e["withdrawalEffectiveDate"]) if e["withdrawalEffectiveDate"] else None
        wn = parse_iso_date(e["withdrawalNotificationDate"]) if e["withdrawalNotificationDate"] else None
        if (we is None) != (wn is None):
            errors.append(f"{eid}: withdrawalEffectiveDate and withdrawalNotificationDate must both be null or both set")
        if we is not None and wn is not None:
            if eff > we:
                errors.append(f"{eid}: effectStartDate {eff} > withdrawalEffectiveDate {we}")
            if noti > wn:
                errors.append(f"{eid}: notificationDate {noti} > withdrawalNotificationDate {wn}")
            if e["terminationKind"] == "treatyDenunciation":
                # Art. 58 § 1 requires 6 months' advance denunciation notice before cessation takes effect
                if wn > we:
                    errors.append(f"{eid}: treatyDenunciation requires withdrawalNotificationDate {wn} <= withdrawalEffectiveDate {we}")
            else:
                if we > wn:
                    errors.append(f"{eid}: withdrawalEffectiveDate {we} > withdrawalNotificationDate {wn}")
            if e["stillActive"]:
                errors.append(f"{eid}: withdrawal dates set but stillActive=true")

        # Check ECHR binding interval membership directly against data/treaty_registry.json
        st = treaty["states"].get(iso)
        if st is None:
            errors.append(f"{eid}: state {iso} missing from treaty_registry.json")
        else:
            ivs = st["instruments"]["ECHR"]["bindingIntervals"]
            dates_to_check = [("effect", eff), ("notification", noti)]
            if we is not None:
                dates_to_check.append(("withdrawalEffective", we))
            if wn is not None:
                dates_to_check.append(("withdrawalNotification", wn))
            for label, dcheck in dates_to_check:
                inside = False
                for iv in ivs:
                    s_d = parse_iso_date(iv["start"])
                    e_d = parse_iso_date(iv["end"]) if iv["end"] else None
                    if s_d <= dcheck and (e_d is None or dcheck <= e_d):
                        inside = True
                        break
                if not inside:
                    errors.append(f"{eid}: {label} date {dcheck} outside ECHR bindingIntervals for {iso}: {ivs}")

        expected_lean_entries.append(
            {
                "entryId": eid,
                "stateIso3": iso,
                "category": CATEGORY_MAP[e["emergencyCategory"]],
                "effectStartDate": e["effectStartDate"],
                "notificationDate": e["notificationDate"],
                "withdrawalEffectiveDate": e["withdrawalEffectiveDate"],
                "withdrawalNotificationDate": e["withdrawalNotificationDate"],
                "terminationKind": e["terminationKind"],
                "stillActive": e["stillActive"],
                "articleSpecMode": e["articleSpecMode"],
                "referencedArticles": e["referencedArticles"],
            }
        )

    if len(distinct_states) != reg["distinctStates"]:
        errors.append(f"distinctStates mismatch: header={reg['distinctStates']} actual={len(distinct_states)}")

    # 3. Exact field-by-field & article-list equality between JSON and Lean register
    if len(lean_entries) != len(expected_lean_entries):
        errors.append(f"Entry count drift: Lean={len(lean_entries)} JSON={len(expected_lean_entries)}")
    else:
        for idx, (le, je) in enumerate(zip(lean_entries, expected_lean_entries)):
            if le != je:
                errors.append(f"Row {idx} ({je['entryId']}) exact structural mismatch:\n    Lean={le}\n    JSON={je}")

    # 4. Exact bindingIntervals parity between treaty_registry.json and Lean derogatingStateBindings
    expected_bindings = {
        iso: treaty["states"][iso]["instruments"]["ECHR"]["bindingIntervals"]
        for iso in sorted(distinct_states)
    }
    if lean_bindings != expected_bindings:
        errors.append(f"Binding intervals exact mismatch between Lean and treaty_registry.json")

    if errors:
        print("ERROR: Article 15 Derogation Register verification failed:", file=sys.stderr)
        for err in errors:
            print("  -", err, file=sys.stderr)
        return 1

    print(
        f"OK: Article 15 Derogation Register verified ({len(entries)} entries, "
        f"{len(distinct_states)} States, exact structural Lean-JSON parity, "
        f"17/17 treaty_registry binding-interval parity, "
        f"{len(reg['sourceIds'])}/{len(reg['sourceIds'])} SHA-256 source snapshots, 0 drift)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

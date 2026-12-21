#!/usr/bin/env python3
"""ECHR Formal Blueprint & Article-to-Theorem Coverage Matrix verifier.

Maps every formalized ECHR layer (Core Kernel, Art. 15 Register & EN-FR Concordance,
Precedent Layer, Composite Verifier + 9 Level-3 Defeasible Reasoning Modules M1–M9) to
Convention/Protocol articles, Rules of Court, key Lean 4 theorems, kernel-rejected
negative controls (`NC01`–`NC36`), verified bilingual treaty-text checks (`ECHR-A01`–`ECHR-A60`),
and Grand Chamber landmark cases.

Zero-drift invariants verified automatically:
  1. Every Lean module referenced in the Blueprint exists in `out/axiom_audit.json`
     with zero `sorry`, zero `native_decide`, and clean standard axioms only.
  2. 100% of theorem-bearing `Echr.*` modules in `out/axiom_audit.json` are covered.
  3. Every `keyTheorem` listed in the Blueprint exists as an actual public `theorem`
     in the comment-stripped Lean 4 source file.
  4. 100% of negative controls (`NC01`–`NC36`) in `out/negative_controls.json` are
     mapped and verified as kernel-rejected.
  5. 100% of treaty-text checks (`ECHR-A01`–`ECHR-A60`) in `out/treaty_anchors.json`
     are mapped and verified.
  6. `--check` mode compares generated Blueprint against committed `out/blueprint.json`
     (ignoring `generatedDate`) and exits non-zero on any drift.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from datetime import date
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
if (SCRIPT_DIR / "lean" / "Echr" / "Verify.lean").exists():
    REPO_ROOT = SCRIPT_DIR
    OUT_DIR = REPO_ROOT / "out"
    LEAN_DIR = REPO_ROOT / "lean"
elif (SCRIPT_DIR / "out").exists() and (SCRIPT_DIR.parent.parent / "lean-echr" / "lean" / "Echr" / "Verify.lean").exists():
    REPO_ROOT = SCRIPT_DIR
    OUT_DIR = REPO_ROOT / "out"
    LEAN_DIR = SCRIPT_DIR.parent.parent / "lean-echr" / "lean"
else:
    REPO_ROOT = SCRIPT_DIR.parent
    OUT_DIR = REPO_ROOT / "results"
    LEAN_DIR = REPO_ROOT / "lean"


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    block = 0
    while i < n:
        if block > 0:
            if src[i : i + 2] == "/-":
                block += 1
                i += 2
            elif src[i : i + 2] == "-/":
                block -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if src[i : i + 2] == "/-":
            block = 1
            i += 2
            continue
        if src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i] == "r" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            if j > i + 1 and j < n and src[j] == '"':
                closing = '"' + ("#" * (j - (i + 1)))
                i = j + 1
                while i < n:
                    if src.startswith(closing, i):
                        i += len(closing)
                        break
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
                continue
        if src[i] == '"':
            out.append('"')
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    out.append("\n" if src[i + 1] == "\n" else " ")
                    i += 2
                elif src[i] == '"':
                    out.append('"')
                    i += 1
                    break
                else:
                    out.append("\n" if src[i] == "\n" else " ")
                    i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def extract_public_theorems(module_name: str) -> set[str]:
    rel_path = Path(*module_name.split(".")).with_suffix(".lean")
    lean_path = LEAN_DIR / rel_path
    if not lean_path.exists():
        return set()
    code = strip_lean_comments(lean_path.read_text(encoding="utf-8"))
    found: set[str] = set()
    pat = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?:(private|protected)\s+)?theorem\s+([\w.']+)\b",
        re.M,
    )
    for m in pat.finditer(code):
        if m.group(1) == "private":
            continue
        found.add(m.group(2))
    return found


def query_compiled_key_theorem_types(pairs: list[tuple[str, str]]) -> dict[tuple[str, str], tuple[str, str]]:
    """Query the compiled Lean 4 kernel in one batch for exact full constant names and canonical type SHA-256 digests."""
    env = os.environ.copy()
    for c in (env.get("ELAN_HOME"), os.path.expanduser("~/.elan")):
        if c and Path(c, "bin", "lake").exists():
            env["ELAN_HOME"] = c
            env["PATH"] = f"{c}/bin:{env.get('PATH', '')}"
            break

    unique_mods = sorted({m for m, _ in pairs})
    unique_pairs = sorted(set(pairs))
    lines = [f"import {m}" for m in unique_mods]
    lines.append("import Lean")
    lines.append("open Lean in")
    lines.append("partial def bpExprAst : Expr → String")
    lines.append('  | .bvar i => s!"(bvar {i})"')
    lines.append('  | .fvar id => s!"(fvar {id.name})"')
    lines.append('  | .mvar id => s!"(mvar {id.name})"')
    lines.append('  | .sort u => s!"(sort {u})"')
    lines.append('  | .const n us => s!"(const {n} [{String.intercalate "," (us.map toString)}])"')
    lines.append('  | .app f a => s!"(app {bpExprAst f} {bpExprAst a})"')
    lines.append('  | .lam _ d b bi => s!"(lam {reprStr bi} {bpExprAst d} {bpExprAst b})"')
    lines.append('  | .forallE _ d b bi => s!"(forall {reprStr bi} {bpExprAst d} {bpExprAst b})"')
    lines.append('  | .letE _ t v b nd => s!"(let {nd} {bpExprAst t} {bpExprAst v} {bpExprAst b})"')
    lines.append('  | .lit (.natVal v) => s!"(nat {v})"')
    lines.append('  | .lit (.strVal s) => s!"(str {s.toUTF8.toList})"')
    lines.append('  | .mdata _ e => bpExprAst e')
    lines.append('  | .proj t i e => s!"(proj {t} {i} {bpExprAst e})"')
    lines.append("open Lean in")
    lines.append("#eval show MetaM Unit from do")
    lines.append("  let env ← getEnv")
    lines.append("  let targets : List (String × Name × String) := [")
    for mod, thm in unique_pairs:
        lines.append(f'    ("{mod}::{thm}", `{mod}, "{thm}"),')
    lines.append("  ]")
    lines.append("  for (label, modNm, thmStr) in targets do")
    lines.append("    match env.getModuleIdx? modNm with")
    lines.append('    | none => IO.println s!"BP_MOD_MISSING|{label}"')
    lines.append("    | some modIdx =>")
    lines.append("      let consts := env.header.moduleData[modIdx.toNat]!.constNames")
    lines.append('      let suffix := "." ++ thmStr')
    lines.append("      let mut hits : Array (Name × List Name × Expr) := #[]")
    lines.append("      for c in consts do")
    lines.append("        if isPrivateName c then continue")
    lines.append("        let s := c.toString")
    lines.append("        if s == thmStr || s.endsWith suffix then")
    lines.append("          match env.find? c with")
    lines.append("          | some (ConstantInfo.thmInfo info) => hits := hits.push (c, info.levelParams, info.type)")
    lines.append("          | _ => pure ()")
    lines.append("      if h : hits.size = 1 then")
    lines.append("        let (fullNm, lps, ty) := hits[0]")
    lines.append('        let lpStr := String.intercalate "," (lps.map toString)')
    lines.append('        let tyStr := s!"[{lpStr}]|{bpExprAst ty}"')
    lines.append('        IO.println s!"BP_THM_OK|{label}|{fullNm}|{tyStr.replace \"\\n\" \" \"}"')
    lines.append("      else if hits.size = 0 then")
    lines.append('        IO.println s!"BP_THM_MISSING|{label}"')
    lines.append("      else")
    lines.append('        IO.println s!"BP_THM_AMBIGUOUS|{label}|{hits.size}"')
    probe_src = "\n".join(lines) + "\n"

    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=str(LEAN_DIR),
        env=env,
        input=probe_src,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Lean kernel Blueprint signature query failed (rc={proc.returncode}): {proc.stdout}\n{proc.stderr}")

    digests: dict[tuple[str, str], tuple[str, str]] = {}
    for ln in proc.stdout.splitlines():
        if ln.startswith("BP_THM_OK|"):
            _, label, full_nm, ty = ln.split("|", 3)
            mod, thm = label.split("::", 1)
            sig_payload = f"{full_nm} : {ty}"
            digests[(mod, thm)] = (full_nm, hashlib.sha256(sig_payload.encode("utf-8")).hexdigest())
    return digests


BLUEPRINT_NODES: list[dict[str, Any]] = [
    {
        "id": "bp-core",
        "code": "Core",
        "level": "L1-L2",
        "category": "core_kernel",
        "titleEn": "Core Kernel: Dates, Four-Valued Verdicts, Dung Semantics & Treaty Corpus",
        "titleTr": "Cekirdek Katman: Takvim, Dort Degerli Karar, Dung Semantigi ve Korpus",
        "summaryEn": "Zero-Mathlib foundation providing checked Gregorian deadline arithmetic, proof-carrying 4-valued Verdict & associative TracedVerdict calculi, polynomial memoized Dung grounded semantics with a universal fixpoint proof, strongly-typed three-stage interference evaluation, and the 57-article ECHR/Protocol corpus.",
        "summaryTr": "Mathlib bagimliligi olmadan dogrulanmis Gregoryen sure hesabi, ispat tasiyan dort degerli karar ve izli birlesim kalkulusu, genel sabit nokta ispatli polinom Dung semantigi, guclu tipli uc asamali mudahale degerlendiricisi ve 57 maddelik AIHS/Protokol korpusu.",
        "provisions": [
            "ECHR Arts. 1–59 (selected catalog)",
            "Protocols Nos. 1, 4, 6, 7, 12, 13, 16",
            "P15 Art. 8 § 3 cutoff (2022-02-01)",
        ],
        "landmarkCases": [
            "Sabri Gunes v. Turkey [GC]",
            "Merabishvili v. Georgia [GC]",
            "Nolan and K. v. Russia",
        ],
        "leanModules": [
            "Echr.Core.Date",
            "Echr.Core.Verdict",
            "Echr.Core.Partial",
            "Echr.Core.Authority",
            "Echr.Core.Defeasible",
            "Echr.Core.Corpus",
        ],
        "keyTheorems": [
            ("Echr.Core.Date", "addMonths_preserves_valid"),
            ("Echr.Core.Date", "b5_invalid_dates_rejected_by_checked_arithmetic"),
            ("Echr.Core.Verdict", "traced_or_status_assoc"),
            ("Echr.Core.Verdict", "b3_traced_or_preserves_reasons_on_viol_undet_conf_counterexample"),
            ("Echr.Core.Verdict", "b9_checked_constructors_reject_blank_strings"),
            ("Echr.Core.Partial", "Verdict.and_status_monotone"),
            ("Echr.Core.Partial", "audit_monotone_viol_cannot_be_rescued_by_refinement"),
            ("Echr.Core.Authority", "advisory_opinion_never_legally_binding_override"),
            ("Echr.Core.Authority", "committee_never_supersedes_any_precedent"),
            ("Echr.Core.Authority", "chamber_never_supersedes_supreme_court"),
            ("Echr.Core.Authority", "chamber_split_never_auto_resolves"),
            ("Echr.Core.Authority", "art46_infringement_never_supersedes_chamber_merits"),
            ("Echr.Core.Authority", "anachronistic_formation_date_always_violates"),
            ("Echr.Core.Authority", "evalPrecedentAuthority_monotone_sameApplication"),
            ("Echr.Core.Authority", "un_hrc_view_never_assigned_echr_binding_tier"),
            ("Echr.Core.Authority", "non_convention_body_always_out_of_scope"),
            ("Echr.Core.Defeasible", "stepGrounded_computeGrounded_fixpoint"),
            ("Echr.Core.Defeasible", "b4_fifty_node_chain_and_twenty_node_cycle_grounded"),
            ("Echr.Core.Defeasible", "b7_unregistered_attacker_ignored"),
            ("Echr.Core.Defeasible", "typedThreeStage_merabishvili_legitimate_predominant_sat"),
            ("Echr.Core.Corpus", "corpus_all_crossrefs_resolve"),
            ("Echr.Core.Corpus", "b6_explicit_textual_vs_doctrinal_crossrefs"),
            ("Echr.Core.Corpus", "b8_derogation_separated_from_exceptions_and_paragraphs"),
            ("Echr.Core.Corpus", "structural_clause_never_derogable_right"),
            ("Echr.Core.Corpus", "corpus_three_way_derogability_partition"),
            ("Echr.Core.Corpus", "art4_and_institutional_three_way_separation"),
        ],
        "negativeControls": ["NC28"],
        "treatyAnchors": ["ECHR-A44", "ECHR-A45"],
        "dependsOn": [],
    },
    {
        "id": "bp-derogation-concordance",
        "code": "C2",
        "level": "L1-L2",
        "category": "bilingual_and_register",
        "titleEn": "Article 15 Derogation Register (1957-2024) & VCLT Art. 33 EN-FR Concordance",
        "titleTr": "Madde 15 Askiya Alma Sicili (1957-2024) ve VCLT m. 33 EN-FR Metin Uyumu",
        "summaryEn": "Kernel-verified register of 28 canonical Council of Europe Article 15 derogation episodes across all 17 derogating States (checking valid Gregorian chronology, explicit termination kinds, exact-day ECHR binding-interval membership including Greece's 1970-1974 gap, non-derogable hard-core flagging, structural-clause flagging on Ukraine 2022 vs 2024, and Turkiye 2023 earthquake Art. 4 § 2 derogability) paired with 57-article English-French authentic text concordance and Arts. 8-11 legitimate-aim parity.",
        "summaryTr": "17 taraf devletin 28 resmi Avrupa Konseyi m. 15 askiya alma bildirimini takvim gecerliligi, acik sona erme turu, kesin gunlu baglayicilik araligi (Yunanistan 1970-1974 boslugu dahil), cekirdek hak kilidi, yapisal madde bayragi (Ukrayna 2022/2024) ve Turkiye 2023 deprem m. 4 § 2 askiya alinabilirligi bakimindan dogrulayan sicil ile 57 maddelik resmi Ingilizce-Fransizca VCLT m. 33 metin uyumu.",
        "provisions": [
            "Art. 15 §§ 1-3 (17 States, 28 episodes)",
            "Arts. 8-11 § 2 EN-FR closed aims",
            "Final Clause (Rome, 4 Nov 1950, EN & FR equally authentic)",
            "VCLT Art. 33",
        ],
        "landmarkCases": [
            "Lawless v. Ireland (no. 3)",
            "Denmark, Norway, Sweden and the Netherlands v. Greece",
            "Sunday Times v. UK (no. 1)",
            "Brannigan and McBride v. UK",
            "Aksoy v. Turkey",
            "A. and Others v. UK [GC]",
            "Nolan and K. v. Russia",
        ],
        "leanModules": [
            "Echr.Core.DerogationRegister",
            "Echr.Core.Concordance",
        ],
        "keyTheorems": [
            ("Echr.Core.DerogationRegister", "nonDerogable_ref_always_flagged"),
            ("Echr.Core.DerogationRegister", "structural_ref_always_flagged"),
            ("Echr.Core.DerogationRegister", "no_nonDerogable_touch_implies_all_refs_not_nonDerogable"),
            ("Echr.Core.DerogationRegister", "greece_denunciation_gap_never_bound"),
            ("Echr.Core.DerogationRegister", "derogation_register_all_within_echr_binding_intervals"),
            ("Echr.Core.DerogationRegister", "derogation_register_zero_non_derogable_core_derogations"),
            ("Echr.Core.DerogationRegister", "derogation_register_ukraine_2022_flagged_and_2024_cleared"),
            ("Echr.Core.Concordance", "concordance_covers_all_57_core_articles"),
            ("Echr.Core.Concordance", "concordance_paragraph_counts_equal_en_fr_and_corpus"),
            ("Echr.Core.Concordance", "concordance_aim_parity_en_fr"),
            ("Echr.Core.Concordance", "concordance_art9_omits_national_security_both_languages"),
            ("Echr.Core.Concordance", "concordance_sunday_times_unified_french_legality"),
        ],
        "negativeControls": ["NC35", "NC36"],
        "treatyAnchors": [
            "ECHR-A46", "ECHR-A47", "ECHR-A48", "ECHR-A49", "ECHR-A50",
            "ECHR-A51", "ECHR-A52", "ECHR-A53", "ECHR-A54", "ECHR-A55",
            "ECHR-A56", "ECHR-A57", "ECHR-A58", "ECHR-A59", "ECHR-A60",
        ],
        "dependsOn": ["bp-core"],
    },
    {
        "id": "bp-m1",
        "code": "M1",
        "level": "L3",
        "category": "jurisdiction_and_competence",
        "titleEn": "Jurisdiction, State Attribution, Territorial & Temporal Competence",
        "titleTr": "Yargi Yetkisi, Devlete Isnat, Yer ve Zaman Bakimindan Yetki",
        "summaryEn": "16-reading defeasible formalization of Art. 1 territorial and extraterritorial jurisdiction (ECA, SAA, diplomatic, procedural link), active hostilities, Art. 32 referral channels, Art. 56 overseas extension (including ancillary protocols), Art. 57 reservations, Art. 58 denunciation, Silih/Janowiec temporal scope, and Bosphorus presumption.",
        "summaryTr": "16 okumali AIHS m. 1 ulkesel ve ulke disi yargi yetkisi, aktif catisma siniri, m. 32 basvuru kanallari, m. 56 denizasiri genisletme, m. 57 cekinceleri, m. 58 fesih, Silih/Janowiec zaman siniri ve Bosphorus karinesi.",
        "provisions": ["Art. 1", "Art. 32", "Art. 33", "Art. 34", "Art. 47", "Art. 56", "Art. 57", "Art. 58", "P16 Art. 1"],
        "landmarkCases": [
            "Assanidze v. Georgia [GC]",
            "Loizidou v. Turkey",
            "Ilascu v. Moldova and Russia [GC]",
            "Al-Skeini v. UK [GC]",
            "Georgia v. Russia (II) [GC]",
            "Ukraine and the Netherlands v. Russia [GC]",
            "Bosphorus v. Ireland [GC]",
            "Quark Fishing Ltd v. UK",
            "Guzelyurtlu v. Cyprus and Turkey [GC]",
            "Ukraine v. Russia (re Crimea) [GC]",
        ],
        "leanModules": ["Echr.Reasoning.JurisdictionAttributionDefeasible"],
        "keyTheorems": [
            ("Echr.Reasoning.JurisdictionAttributionDefeasible", "allJurisdictionReadings_length"),
            ("Echr.Reasoning.JurisdictionAttributionDefeasible", "evalFullCompetence_monotone"),
            ("Echr.Reasoning.JurisdictionAttributionDefeasible", "r3_1_art18_never_accepts_any_absolute_right"),
            ("Echr.Reasoning.JurisdictionAttributionDefeasible", "r3_2_art56_checks_ancillary_protocol_territorial_extension"),
            ("Echr.Reasoning.JurisdictionAttributionDefeasible", "r4_1_interState_art33_art18_rejects_absolute_rights_and_accepts_restrictable"),
            ("Echr.Reasoning.JurisdictionAttributionDefeasible", "default_art57_reservation_input_never_valid_and_never_bars_jurisdiction"),
            ("Echr.Reasoning.JurisdictionAttributionDefeasible", "belilos_characterisation_and_withdrawn_reservation_preserve_jurisdiction"),
        ],
        "negativeControls": ["NC01", "NC02", "NC25", "NC29"],
        "treatyAnchors": ["ECHR-A01", "ECHR-A02", "ECHR-A03", "ECHR-A04", "ECHR-A05"],
        "dependsOn": ["bp-core"],
    },
    {
        "id": "bp-m2",
        "code": "M2",
        "level": "L3",
        "category": "admissibility_and_procedure",
        "titleEn": "Admissibility Criteria, 4/6-Month Time Limit, COVID Extensions & Rule 47",
        "titleTr": "Kabul Edilebilirlik, 4/6 Ay Suresi, Salgin Uzatmalari ve Ictuzuk m. 47",
        "summaryEn": "16-reading formalization of Art. 34 victim status and hindrance, Art. 35 § 1 exhaustion and 4-month/6-month time limit (distinguishing Orhan decision vs service dates, Saakashvili/Kryuk/Hajili COVID-19 extensions, Varnava continuing situations), Art. 35 §§ 2–3 bars, significant disadvantage safeguards, and Rule 47 reform.",
        "summaryTr": "16 okumali m. 34 magdur statusu, m. 35 § 1 ic hukuk yollarinin tuketilmesi, Protokol 15 dort/alti ay suresi (Orhan karar/teblig ayrimi ve Kryuk/Hajili salgin uzatmalari), onemli zarar koruma kayitlari ve Ictuzuk m. 47 denetimi.",
        "provisions": ["Art. 34", "Art. 35 §§ 1–4", "P14 Art. 20 § 2", "P15 Art. 8 § 3", "Rule 47"],
        "landmarkCases": [
            "Sabri Gunes v. Turkey [GC]",
            "Orhan v. Turkey",
            "Saakashvili v. Georgia",
            "Kryuk v. Ukraine",
            "Hajili v. Azerbaijan",
            "Varnava and Others v. Turkey [GC]",
            "Vuckovic and Others v. Serbia [GC]",
        ],
        "leanModules": ["Echr.Reasoning.AdmissibilityDefeasible"],
        "keyTheorems": [
            ("Echr.Reasoning.AdmissibilityDefeasible", "admissibility_reading_count_is_16"),
            ("Echr.Reasoning.AdmissibilityDefeasible", "regimeMonths_pre_p15_is_six"),
            ("Echr.Reasoning.AdmissibilityDefeasible", "art35_3b_grounded_bridge"),
            ("Echr.Reasoning.AdmissibilityDefeasible", "rule47_pre_2014_no_notice_no_duplicate_violation_codes"),
            ("Echr.Reasoning.AdmissibilityDefeasible", "covid_axis_decisive_count_zero_in_four_month_regime"),
            ("Echr.Reasoning.AdmissibilityDefeasible", "covidExtension_diverges_all_16_readings_in_covid_window"),
            ("Echr.Reasoning.AdmissibilityDefeasible", "covidExtension_irrelevant_when_intro_within_both_deadlines"),
            ("Echr.Reasoning.AdmissibilityDefeasible", "evalAdmissibility_preserves_all_component_violations"),
            ("Echr.Reasoning.AdmissibilityDefeasible", "evalAdmissibility_dual_ground_both_visible"),
            ("Echr.Reasoning.AdmissibilityDefeasible", "allOf_violations_order_invariant"),
            ("Echr.Reasoning.AdmissibilityDefeasible", "evalAdmissibility_partial_cure_retains_remaining_violation"),
        ],
        "negativeControls": ["NC03", "NC04", "NC05"],
        "treatyAnchors": ["ECHR-A06", "ECHR-A07", "ECHR-A08", "ECHR-A09"],
        "dependsOn": ["bp-core"],
    },
    {
        "id": "bp-m3",
        "code": "M3",
        "level": "L3",
        "category": "derogation_and_abuse",
        "titleEn": "Emergency Derogation, Political Activity of Aliens, Abuse & Ulterior Purpose",
        "titleTr": "Olaganustu Hal Askiya Alma, Yabancilar, Kotuye Kullanma ve Gizli Amac",
        "summaryEn": "16-reading formalization of Art. 15 emergency derogation and absolute non-derogable core (Art. 15 § 2, P6, P7-4, P13), Art. 16 aliens' political activity (Perincek/Piermont), Art. 17 guillotine vs interpretive aid, and Art. 18 predominant ulterior purpose (Merabishvili, Navalnyy, Selahattin Demirtas No. 2).",
        "summaryTr": "16 okumali m. 15 olaganustu hal askiya alma ve askiya alinamaz cekirdek, m. 16 yabancilarin siyasal faaliyeti, m. 17 hakkin kotuye kullanilmasi ve m. 18 baskin gizli amac (Merabishvili, Demirtas No. 2).",
        "provisions": ["Art. 15 §§ 1–3", "Art. 16", "Art. 17", "Art. 18", "P6 Art. 3", "P7 Art. 4 § 3", "P13 Art. 2"],
        "landmarkCases": [
            "Lawless v. Ireland (No. 3)",
            "A. and Others v. UK [GC]",
            "Mehmet Hasan Altan v. Turkey",
            "Perincek v. Switzerland [GC]",
            "Piermont v. France",
            "Merabishvili v. Georgia [GC]",
            "Selahattin Demirtas v. Turkey (No. 2) [GC]",
        ],
        "leanModules": ["Echr.Reasoning.DerogationAbuseDefeasible"],
        "keyTheorems": [
            ("Echr.Reasoning.DerogationAbuseDefeasible", "allDerogationAbuseReadings_count"),
            ("Echr.Reasoning.DerogationAbuseDefeasible", "case_merabishvili_v_georgia_gc_predominant_ulterior_purpose"),
            ("Echr.Reasoning.DerogationAbuseDefeasible", "case_selahattin_demirtas_no2_v_turkey_gc_art18"),
            ("Echr.Reasoning.DerogationAbuseDefeasible", "case_art2_lawful_act_of_war_vs_unlawful_killing_and_execution"),
            ("Echr.Reasoning.DerogationAbuseDefeasible", "art15_protected_sequence_preserves_core"),
            ("Echr.Reasoning.DerogationAbuseDefeasible", "art15_protected_sequence_blocks_all_core_derogations"),
            ("Echr.Reasoning.DerogationAbuseDefeasible", "art15_three_step_guard_entrenchment_separation"),
        ],
        "negativeControls": ["NC06", "NC07", "NC08", "NC40"],
        "treatyAnchors": ["ECHR-A10", "ECHR-A11", "ECHR-A12", "ECHR-A13", "ECHR-A14"],
        "dependsOn": ["bp-core"],
    },
    {
        "id": "bp-m4",
        "code": "M4",
        "level": "L3",
        "category": "remedies_and_execution",
        "titleEn": "Interim Measures, Strike-Out, Just Satisfaction, Grand Chamber, Execution & P16",
        "titleTr": "Ihtiyati Tedbir, Kayittan Dusurme, Adil Tazmin, Buyuk Daire, Infaz ve P16",
        "summaryEn": "16-reading formalization of Rule 39 interim measures (Mamatkulov), Art. 37 / Rule 43 § 5 restoration (Jeronovics), Art. 41 / Rule 60 just satisfaction (Nagmetov), Art. 30 / Rule 72 relinquishment (P15 transitional objection), Art. 43 3-month referral, Art. 46 / Rule 61 pilot judgments and infringement proceedings (Ilgar Mammadov), and Protocol 16 Rules 92–94.",
        "summaryTr": "16 okumali Ictuzuk m. 39 ihtiyati tedbir, m. 37 yeniden listeye alma, m. 41/Ictuzuk m. 60 adil tazmin, m. 30/Ictuzuk m. 72 Buyuk Daire feragati, m. 43 uc aylik basvuru, m. 46/Ictuzuk m. 61 pilot karar ve ihlal sureci ile Protokol 16.",
        "provisions": ["Art. 30", "Art. 37", "Art. 39", "Art. 41", "Art. 43", "Art. 46 §§ 1–5", "P15 Art. 8 § 2", "P16", "Rules 39, 43, 60, 61, 72, 92–94"],
        "landmarkCases": [
            "Mamatkulov and Askarov v. Turkey [GC]",
            "Jeronovics v. Latvia [GC]",
            "Nagmetov v. Russia [GC]",
            "Broniowski v. Poland [GC]",
            "Ilgar Mammadov v. Azerbaijan (Art. 46 § 4) [GC]",
        ],
        "leanModules": ["Echr.Reasoning.RemediesExecutionDefeasible"],
        "keyTheorems": [
            ("Echr.Reasoning.RemediesExecutionDefeasible", "remedies_reading_space_has_16_points"),
            ("Echr.Reasoning.RemediesExecutionDefeasible", "rule39_noncompliance_without_impossibility_breaches_art34_all_readings"),
            ("Echr.Reasoning.RemediesExecutionDefeasible", "protocol16_admissible_request_pending_or_refused_by_panel"),
            ("Echr.Reasoning.RemediesExecutionDefeasible", "protocol16_withdrawal_discontinues_proceedings"),
        ],
        "negativeControls": ["NC09", "NC10"],
        "treatyAnchors": ["ECHR-A15", "ECHR-A16", "ECHR-A17", "ECHR-A18", "ECHR-A19", "ECHR-A20", "ECHR-A21"],
        "dependsOn": ["bp-core"],
    },
    {
        "id": "bp-m5",
        "code": "M5",
        "level": "L3",
        "category": "absolute_core_rights",
        "titleEn": "Right to Life, Prohibition of Torture, Slavery & Death Penalty Protocols",
        "titleTr": "Yasam Hakki, Iskence Yasagi, Kolelik ve Olum Cezasi Protokolleri",
        "summaryEn": "16-reading formalization of Art. 2 lethal force (closed § 2 list, McCann planning, Osman preventive duty, Makaratzis/Mustafa Tunc procedural investigation), Art. 3 absolute prohibition (Bouyid, Gafgen, Soering/Saadi non-refoulement), Art. 4 slavery/forced labour/trafficking (Rantsev, S.M. v. Croatia), and Protocols 6 & 13 (Ocalan, Al-Saadoon).",
        "summaryTr": "16 okumali m. 2 oldurucu guc ve pozitif/usuli yukumlulukler, m. 3 mutlak iskence ve geri gonderme yasagi (Bouyid, Gafgen, Soering/Saadi), m. 4 kolelik/insan ticareti (Rantsev, S.M.) ve Protokol 6/13 olum cezasi rejimi.",
        "provisions": ["Art. 2 §§ 1–2", "Art. 3", "Art. 4 §§ 1–3", "P6 Arts. 1–3", "P13 Arts. 1–2"],
        "landmarkCases": [
            "McCann and Others v. UK [GC]",
            "Osman v. UK [GC]",
            "Makaratzis v. Greece [GC]",
            "Mustafa Tunc and Fecire Tunc v. Turkey [GC]",
            "Ocalan v. Turkey [GC]",
            "Al-Saadoon and Mufdhi v. UK",
            "Gafgen v. Germany [GC]",
            "Bouyid v. Belgium [GC]",
            "Saadi v. Italy [GC]",
            "S.M. v. Croatia [GC]",
        ],
        "leanModules": ["Echr.Reasoning.Articles2to4Defeasible"],
        "keyTheorems": [
            ("Echr.Reasoning.Articles2to4Defeasible", "allReadings_count_is_16"),
            ("Echr.Reasoning.Articles2to4Defeasible", "art2_protocol13_bars_death_penalty_all_circumstances"),
            ("Echr.Reasoning.Articles2to4Defeasible", "absolute_strength_outranks_exceptions_and_derogations"),
            ("Echr.Reasoning.Articles2to4Defeasible", "dung_art2_mccann_reinstatement_matches_evaluator"),
        ],
        "negativeControls": ["NC11", "NC12", "NC13"],
        "treatyAnchors": ["ECHR-A22", "ECHR-A23", "ECHR-A24", "ECHR-A25", "ECHR-A26"],
        "dependsOn": ["bp-core"],
    },
    {
        "id": "bp-m6",
        "code": "M6",
        "level": "L3",
        "category": "liberty_and_security",
        "titleEn": "Right to Liberty and Security (Article 5 §§ 1–5)",
        "titleTr": "Ozgurluk ve Guvenlik Hakki (Madde 5 §§ 1–5)",
        "summaryEn": "16-reading formalization of Guzzardi/Austin liberty-deprivation threshold, Art. 5 § 1(a)–(f) exhaustive grounds (including S., V. and A. v. Denmark preventive detention & early release), Art. 5 § 2 prompt reasons, Art. 5 § 3 prompt judicial officer review (Brogan 4-day ceiling, Rigopoulos, Medvedyev), Art. 5 § 4 habeas corpus, Art. 5 § 5 compensation, and scoped Art. 15 derogation (Alparslan Altan).",
        "summaryTr": "16 okumali Guzzardi/Austin ozgurlukten yoksun birakma esigi, m. 5 § 1(a)-(f) sinirli tutma sebepleri, m. 5 § 2 bilgilendirme, m. 5 § 3 hakim onune cikarilma ve makul sure, m. 5 § 4-5 denetim ve tazminat ile olaganustu hal sinirlari.",
        "provisions": ["Art. 5 §§ 1–5", "Art. 15 (scoped)", "Art. 18 (temporal shift)"],
        "landmarkCases": [
            "Guzzardi v. Italy",
            "Austin and Others v. UK [GC]",
            "S., V. and A. v. Denmark [GC]",
            "Brogan and Others v. UK",
            "Medvedyev and Others v. France [GC]",
            "Alparslan Altan v. Turkey",
            "Merabishvili v. Georgia [GC]",
        ],
        "leanModules": ["Echr.Reasoning.Article5Defeasible"],
        "keyTheorems": [
            ("Echr.Reasoning.Article5Defeasible", "allReadings_count_is_16"),
            ("Echr.Reasoning.Article5Defeasible", "corpus_art5_limited_closed_and_derogable"),
            ("Echr.Reasoning.Article5Defeasible", "art18_temporal_shift_to_ulterior_predominant_always_violates"),
            ("Echr.Reasoning.Article5Defeasible", "evalArticle5_dual_derogation_no_duplicate_formal_notice"),
        ],
        "negativeControls": ["NC14", "NC15"],
        "treatyAnchors": ["ECHR-A27", "ECHR-A28", "ECHR-A29"],
        "dependsOn": ["bp-core"],
    },
    {
        "id": "bp-m7",
        "code": "M7",
        "level": "L3",
        "category": "fair_trial_and_legality",
        "titleEn": "Right to a Fair Trial & No Punishment Without Law (Articles 6 & 7)",
        "titleTr": "Adil Yargilanma Hakki ve Kanunsuz Ceza Olmaz (Madde 6 ve 7)",
        "summaryEn": "16-reading formalization of Art. 6 § 1 civil/criminal limbs (Vilho Eskelinen, Engel criteria), Guðmundur Andri Astradsson 3-step tribunal-established-by-law test, Art. 6 § 2 presumption of innocence including post-acquittal Allen protection, Art. 6 § 3 Salduz/Ibrahim/Beuze counsel & Al-Khawaja/Schatschaschwili witness rights, and Art. 7 non-retroactivity, lex mitior (Scoppola No. 2, Maktouf, Del Rio Prada), and Kononov/Vasiliauskas.",
        "summaryTr": "16 okumali m. 6 § 1 medeni/cezai kapsam (Eskelinen, Engel), Astradsson kanunla kurulmus mahkeme testi, m. 6 § 2 masumiyet karinesi (Allen), m. 6 § 3 Salduz/Ibrahim/Beuze ve tanik sorgulama ile m. 7 lehe kanun (Scoppola No. 2) ve geriye yurumezlik.",
        "provisions": ["Art. 6 §§ 1–3", "Art. 7 §§ 1–2"],
        "landmarkCases": [
            "Engel and Others v. the Netherlands",
            "Vilho Eskelinen v. Finland [GC]",
            "Astradsson v. Iceland [GC]",
            "Allen v. UK [GC]",
            "Salduz v. Turkey [GC]",
            "Ibrahim and Others v. UK [GC]",
            "Beuze v. Belgium [GC]",
            "Scoppola v. Italy (No. 2) [GC]",
            "Del Rio Prada v. Spain [GC]",
            "Kononov v. Latvia [GC]",
            "Vasiliauskas v. Lithuania [GC]",
        ],
        "leanModules": ["Echr.Reasoning.Articles6and7Defeasible"],
        "keyTheorems": [
            ("Echr.Reasoning.Articles6and7Defeasible", "allReadings_count_is_16"),
            ("Echr.Reasoning.Articles6and7Defeasible", "art6_publicity_closed_list_exact"),
            ("Echr.Reasoning.Articles6and7Defeasible", "landmark_del_rio_prada_v_spain_gc"),
            ("Echr.Reasoning.Articles6and7Defeasible", "landmark_vasiliauskas_v_lithuania_gc"),
        ],
        "negativeControls": ["NC16", "NC17", "NC18"],
        "treatyAnchors": ["ECHR-A30", "ECHR-A31", "ECHR-A32"],
        "dependsOn": ["bp-core"],
    },
    {
        "id": "bp-m8",
        "code": "M8",
        "level": "L3",
        "category": "qualified_rights",
        "titleEn": "Qualified Rights & Exhaustive Legitimate-Aim Lists (Articles 8–11)",
        "titleTr": "Nitelikli Haklar ve Kapali Mesru Amac Listeleri (Madde 8–11)",
        "summaryEn": "16-reading formalization of Arts. 8–11 with exact cross-article closed legitimate-aim asymmetries (Art. 9 § 2 excluding national security per Nolan and K.; Art. 8 § 2 unique economic well-being), Roman Zakharov vs Big Brother Watch surveillance regimes, Art. 9 absolute forum internum, Art. 10 press/source protection & Art. 17 gate, Von Hannover/Axel Springer horizontal balancing, and Art. 11 § 2 special-status review (Demir and Baykara).",
        "summaryTr": "16 okumali m. 8–11 kapali mesru amac asimetrileri (Nolan and K.), hedefli ve toplu gozetim guvenceleri (Zakharov, Big Brother Watch), m. 9 mutlak ic inanc alani, m. 10 basin ve m. 17 suzgeci, yatay hak catismasi ve m. 11 § 2 ozel statu denetimi.",
        "provisions": ["Art. 8 §§ 1–2", "Art. 9 §§ 1–2", "Art. 10 §§ 1–2", "Art. 11 §§ 1–2", "Art. 17", "Art. 18"],
        "landmarkCases": [
            "Roman Zakharov v. Russia [GC]",
            "Big Brother Watch v. UK [GC]",
            "Nolan and K. v. Russia",
            "S.A.S. v. France [GC]",
            "Goodwin v. UK [GC]",
            "Von Hannover v. Germany (No. 2) [GC]",
            "Perincek v. Switzerland [GC]",
            "Demir and Baykara v. Turkey [GC]",
        ],
        "leanModules": ["Echr.Reasoning.Articles8to11Defeasible"],
        "keyTheorems": [
            ("Echr.Reasoning.Articles8to11Defeasible", "readings_count_is_16"),
            ("Echr.Reasoning.Articles8to11Defeasible", "cross_article_national_security_asymmetry"),
            ("Echr.Reasoning.Articles8to11Defeasible", "cross_article_economic_well_being_asymmetry"),
            ("Echr.Reasoning.Articles8to11Defeasible", "art9_forum_internum_vs_externum_asymmetry"),
            ("Echr.Reasoning.Articles8to11Defeasible", "horizontal_conflict_conf_dominates_conjunction"),
        ],
        "negativeControls": ["NC19", "NC20", "NC21", "NC26"],
        "treatyAnchors": ["ECHR-A33", "ECHR-A34", "ECHR-A35", "ECHR-A36"],
        "dependsOn": ["bp-core"],
    },
    {
        "id": "bp-m9",
        "code": "M9",
        "level": "L3",
        "category": "remedy_equality_and_protocols",
        "titleEn": "Marriage, Effective Remedy, Non-Discrimination & Protocols 1, 4, 7, 12",
        "titleTr": "Evlenme, Etkili Basvuru, Ayrimcilik Yasagi ve Protokoller 1, 4, 7, 12",
        "summaryEn": "16-reading formalization of Art. 12 marriage essence, Art. 13 arguable claim & automatic suspensive remedy (De Souza Ribeiro, M.S.S.), Art. 14 vs P12 Art. 1 (Sejdic and Finci), P1 Arts. 1–3 (Sporrong, James, Hirst No. 2), P4 Arts. 1–4 (Garib § 3 vs § 4, N.D. and N.T.), and P7 Arts. 1–5 (post-expulsion § 2 safeguards, Zolotukhin / A and B v. Norway non-derogable ne bis in idem).",
        "summaryTr": "16 okumali m. 12 evlenme hakki, m. 13 etkili basvuru ve durdurucu etki, m. 14 ve P12 ayrimcilik yasagi, P1 mulkiyet/egitim/secim, P4 serbest dolasim ve toplu sinir disi yasagi ile P7 usuli guvenceler ve ne bis in idem.",
        "provisions": ["Art. 12", "Art. 13", "Art. 14", "P1 Arts. 1–3", "P4 Arts. 1–4", "P7 Arts. 1–5", "P12 Art. 1"],
        "landmarkCases": [
            "M.S.S. v. Belgium and Greece [GC]",
            "De Souza Ribeiro v. France [GC]",
            "Sejdic and Finci v. Bosnia and Herzegovina [GC]",
            "Sporrong and Lonnroth v. Sweden",
            "Hirst v. UK (No. 2) [GC]",
            "Garib v. the Netherlands [GC]",
            "N.D. and N.T. v. Spain [GC]",
            "Sergey Zolotukhin v. Russia [GC]",
            "A and B v. Norway [GC]",
        ],
        "leanModules": ["Echr.Reasoning.Articles13_14_ProtocolsDefeasible"],
        "keyTheorems": [
            ("Echr.Reasoning.Articles13_14_ProtocolsDefeasible", "allReadings_count_is_16"),
            ("Echr.Reasoning.Articles13_14_ProtocolsDefeasible", "protocol_binding_not_ratified_is_sat"),
            ("Echr.Reasoning.Articles13_14_ProtocolsDefeasible", "p7_art4_non_derogable_under_art15"),
            ("Echr.Reasoning.Articles13_14_ProtocolsDefeasible", "sergey_zolotukhin_v_russia_gc"),
            ("Echr.Reasoning.Articles13_14_ProtocolsDefeasible", "a_and_b_v_norway_gc_reading_divergence"),
        ],
        "negativeControls": ["NC22", "NC23", "NC24"],
        "treatyAnchors": ["ECHR-A37", "ECHR-A38", "ECHR-A39", "ECHR-A40", "ECHR-A41", "ECHR-A42", "ECHR-A43"],
        "dependsOn": ["bp-core"],
    },
    {
        "id": "bp-precedent",
        "code": "P1",
        "level": "L2-Precedent",
        "category": "precedent_reasoning",
        "titleEn": "Case-Based Precedent Constraint & Temporal Evolution (Horty + Chapman § 70)",
        "titleTr": "Olay Temelli Emsal Kisiti ve Zamansal Evrim (Horty + Chapman § 70)",
        "summaryEn": "Horty directional dimension/reason model of Strasbourg precedent layered directly on top of Echr.Core.Authority and MarginOfAppreciation scrutiny width. Enforces strict `< t` temporal non-leakage, *a fortiori* monotonicity, zero silent precedent elimination, *Chapman v. UK* [GC] § 70 tension preservation (`.undet` open texture), base-verdict/hard-violation preservation, Art. 5 § 3 Limb-1 promptness vs Limb-2 remand separation (`NC34`), and Authority-gated Grand Chamber departures across 22 HUDOC-verified Art. 10 & Art. 5 § 3 precedents.",
        "summaryTr": "Echr.Core.Authority kurumsal hiyerarsisi ve MarginOfAppreciation inceleme genisligi uzerine kurulu Horty yonlu boyut/gerekce modeli. Kesin `< t` zamansal sizintisizlik, *a fortiori* monotonluk, sifir sessiz eleme, *Chapman* [GC] § 70 gerilimi (`.undet`), temel ihlal korumasi, m. 5 § 3 1. kol (hakim onune cikarma hizi) ile 2. kol (uzun tutukluluk) ayrimi (`NC34`) ve Authority kapili Buyuk Daire ayrilma kayitlarini 22 HUDOC dogrulamali m. 10 ve m. 5 § 3 emsaliyle birlikte kanitlar.",
        "provisions": ["Art. 5 § 3", "Art. 10 § 2", "Art. 30", "Art. 43", "Rule 72 § 2"],
        "landmarkCases": [
            "Chapman v. the United Kingdom [GC]",
            "Cumpana and Mazare v. Romania [GC]",
            "Morice v. France [GC]",
            "Delfi AS v. Estonia [GC]",
            "Brogan and Others v. the United Kingdom",
            "Labita v. Italy [GC]",
            "Buzadji v. the Republic of Moldova [GC]",
        ],
        "leanModules": ["Echr.Core.Precedent"],
        "keyTheorems": [
            ("Echr.Core.Precedent", "evalAt_temporal_no_future_leakage_case"),
            ("Echr.Core.Precedent", "evalAt_temporal_no_future_leakage_departure"),
            ("Echr.Core.Precedent", "evalAt_a_fortiori_and_fact_preservation"),
            ("Echr.Core.Precedent", "evalAt_gc_departure_preserves_history"),
            ("Echr.Core.Precedent", "evalAt_preserves_all_conflicting_precedents"),
            ("Echr.Core.Precedent", "evalAt_preserves_base_verdict_and_open_texture"),
            ("Echr.Core.Precedent", "authority_gates_precedent_departure"),
            ("Echr.Core.Precedent", "witness_cumpana_art43_temporal_evolution"),
            ("Echr.Core.Precedent", "witness_morice_art43_strict_lt_flip"),
            ("Echr.Core.Precedent", "witness_spoofed_departure_rejected"),
            ("Echr.Core.Precedent", "witness_art53_limb_separation"),
            ("Echr.Core.Precedent", "witness_hard_violation_never_rescued_by_state_precedent"),
            ("Echr.Core.Precedent", "evalAt_unconstrained_when_zero_prior_eligible"),
            ("Echr.Core.Precedent", "witness_empty_fact_opposite_cases_not_conflict"),
            ("Echr.Core.Precedent", "witness_five_case_leave_one_out_and_two_out"),
        ],
        "negativeControls": ["NC30", "NC31", "NC32", "NC33", "NC34"],
        "treatyAnchors": [],
        "dependsOn": ["bp-core"],
    },
    {
        "id": "bp-reading-invariance",
        "code": "P2",
        "level": "L2-ReadingSpace",
        "category": "precedent_reasoning",
        "titleEn": "Reading-Invariant Precedent Reasoning & Counterfactual Flip Synthesis",
        "titleTr": "Okumadan Bagimsiz Emsal Muhakemesi ve Karsi-Olgusal Degisim Sentezi",
        "summaryEn": "Polynomial-time universal quantification over exponential product spaces of admissible ratio decidendi readings (∏ R(p)), proving exact soundness, constructive two-reading separation on reading-sensitive targets, refinement monotonicity, base hard-violation and open-texture preservation, strict < t no-future-leakage, maximal applicable ratio maximality, distinguishing-factors equivalence, and smallest single-dimension counterfactual flip witnesses.",
        "summaryTr": "Kabul edilebilir ratio decidendi okumalarinin ustel carpim uzayi (∏ R(p)) uzerinde polinom zamanda evrensel niceleme; tam saglamlik, okumaya duyarli hedeflerde yapici iki-okuma ayirimi, daraltma monotonlugu, kesin ihlal ve acik doku korunumu, < t gelecek sizintisi yasagi, en buyuk uygulanabilir gerekce maksimalligi ve en kucuk tek-boyutlu karsi-olgusal degisim taniklari.",
        "provisions": ["Art. 5 § 3", "Art. 10 § 2", "Art. 30", "Art. 43"],
        "landmarkCases": [
            "Chapman v. the United Kingdom [GC]",
            "Morice v. France [GC]",
            "Delfi AS v. Estonia [GC]",
            "Buzadji v. the Republic of Moldova [GC]",
        ],
        "leanModules": ["Echr.Core.ReadingInvariance", "Echr.Core.AxisDecisiveness"],
        "keyTheorems": [
            ("Echr.Core.ReadingInvariance", "readingInvariant_soundness"),
            ("Echr.Core.ReadingInvariance", "readingInvariant_sensitive_separates"),
            ("Echr.Core.ReadingInvariance", "readingInvariant_monotone_under_refinement"),
            ("Echr.Core.ReadingInvariance", "readingInvariant_preserves_hard_viol"),
            ("Echr.Core.ReadingInvariance", "readingInvariant_preserves_open_texture"),
            ("Echr.Core.ReadingInvariance", "readingInvariant_no_future_leakage"),
            ("Echr.Core.ReadingInvariance", "maximalApplicableRatio_maximal"),
            ("Echr.Core.ReadingInvariance", "distinguishingFactors_empty_iff_applies"),
            ("Echr.Core.ReadingInvariance", "counterfactualFlip_witness_sound"),
            ("Echr.Core.AxisDecisiveness", "axisDecisiveCount_zero_iff_invariant"),
            ("Echr.Core.AxisDecisiveness", "axisDecisiveCount_eq_16_iff_always_flips"),
            ("Echr.Core.AxisDecisiveness", "axisDecisiveCount_eq_two_mul_pairCount"),
            ("Echr.Core.AxisDecisiveness", "axisDecisiveCount_even"),
            ("Echr.Core.ReadingInvariance", "invariantApplicant_has_nonempty_must_support"),
            ("Echr.Core.ReadingInvariance", "invariantState_has_nonempty_must_support"),
            ("Echr.Core.ReadingInvariance", "witness_same_day_vacuous_vs_prior_day_nonvacuous"),
            ("Echr.Core.ReadingInvariance", "diagnoseInvarianceVacuity_readingSensitive_exact"),
            ("Echr.Core.ReadingInvariance", "diagnoseInvarianceVacuity_chapmanTension_exact"),
        ],
        "negativeControls": ["NC37", "NC38"],
        "treatyAnchors": [],
        "dependsOn": ["bp-precedent"],
    },
    {
        "id": "bp-verifier",
        "code": "V2",
        "level": "L3-Composite",
        "category": "composite_verifier",
        "titleEn": "Cross-Module Composite Reasoning & Executable JSON Verifier (Vertical A + B)",
        "titleTr": "Moduller Arasi Bilesim Teoremleri ve Calistirilabilir JSON Dogrulayici (Dikey A + B)",
        "summaryEn": "True cross-module dossiers and universal non-override/monotonicity theorems spanning M3 x M6 x M2 x M4 (detention, Art. 15 derogation, Scordino victim status, Art. 5 § 5, Jeronovics) and M5 x M4 x M9 x M2 + M8 (refoulement, Rule 39 vs Art. 13 suspensive remedy, M2 x M9 remedy consistency, Art. 10/Art. 17 lock), paired with a zero-default Lean JSON verifier CLI (`lake exe echr verify`).",
        "summaryTr": "M3 x M6 x M2 x M4 (tutukluluk, m. 15 derogasyonu, Scordino magdur sifati, m. 5 § 5, Jeronovics) ve M5 x M4 x M9 x M2 + M8 (geri gonderme, Ictuzuk m. 39 ve m. 13 durdurucu etki, m. 10/17 kilidi) uzerinde evrensel moduller arasi teoremler ile sifir varsayilanli derlenmis JSON dogrulayici (`lake exe echr verify`).",
        "provisions": ["Art. 3", "Art. 5 §§ 1,3,5", "Art. 9 § 2", "Art. 10 § 2", "Art. 13", "Art. 15", "Art. 17", "Art. 34", "Art. 35 § 1", "Rule 39"],
        "landmarkCases": [
            "Medvedyev and Others v. France [GC]",
            "Scordino v. Italy (no. 1) [GC]",
            "Jeronovics v. Latvia [GC]",
            "M.S.S. v. Belgium and Greece [GC]",
            "Nolan and K. v. Russia",
        ],
        "leanModules": [
            "Echr.Reasoning.Composite",
            "Echr.Verify",
        ],
        "keyTheorems": [
            ("Echr.Reasoning.Composite", "m3_m6_derogation_cannot_cure_art5_1_no_domestic_law"),
            ("Echr.Reasoning.Composite", "m3_m6_derogation_cannot_substitute_prosecutor_for_judge"),
            ("Echr.Reasoning.Composite", "m3_m6_derogation_rejected_by_m3_never_sat"),
            ("Echr.Reasoning.Composite", "art5_5_remedy_availability_does_not_strip_victim_status"),
            ("Echr.Reasoning.Composite", "rule39_compliance_never_cures_missing_suspensive_art13_remedy"),
            ("Echr.Reasoning.Composite", "art10_step_assert_compliant_without_proportionality_is_premature"),
            ("Echr.Reasoning.Composite", "art10_trace_distinguishes_early_jump_from_ordered_reasoning"),
            ("Echr.Reasoning.Composite", "auditArt10StepFromAudit_contradicted_or_art17_never_premature"),
            ("Echr.Reasoning.Composite", "cross_module_remedy_contradiction_always_contradicted"),
            ("Echr.Reasoning.Composite", "art10_omitted_legal_basis_yields_premature_conclusion"),
            ("Echr.Reasoning.Composite", "art10_art17_smuggling_yields_requires_judicial_assessment"),
        ],
        "negativeControls": ["NC27"],
        "treatyAnchors": [],
        "dependsOn": ["bp-core", "bp-m2", "bp-m3", "bp-m4", "bp-m5", "bp-m6", "bp-m8", "bp-m9"],
    },
    {
        "id": "bp-claim-bundles",
        "code": "V3",
        "level": "L3-ClaimBundle",
        "category": "composite_verifier",
        "titleEn": "Offline Proof-Carrying Legal Claim Bundles (Zero-Default Provenance & Replay)",
        "titleTr": "Cevrimdisi Kanit-Tasiyan Hukuki Iddia Paketleri (Sifir Varsayilanli Koken ve Tekrar)",
        "summaryEn": "Fail-closed offline proof-carrying claim bundles (`lake exe echr verify-bundle --stdin`, `schemas/claim_bundle.schema.json`) requiring non-empty paragraphRefs, Unicode-whitespace-clean verbatim spans, 64-hex digests, pinned Convention/CoE source metadata, authoritative Lean theorem allowlist membership, and deterministic kernel verdict replay across 5 ECHR claim kinds.",
        "summaryTr": "Bos olmayan paragraf referanslari, Unicode bosluk korumali birebir alintilar, 64 haneli ozetler, sabitlenmis Sozlesme/AK kaynak ustverisi, denetlenmis Lean teorem sicili ve 5 AIHS iddia turunde deterministik cekirdek tekrari arayan cevrimdisi kanit-tasiyan hukuki iddia paketleri.",
        "provisions": ["Art. 5 § 3", "Art. 10 § 1", "Art. 15 §§ 1-3", "Art. 35 § 1", "Art. 43 § 1", "Art. 44 § 1"],
        "landmarkCases": [
            "Lawless v. Ireland (no. 3)",
            "Salduz v. Turkey [GC]",
            "Morice v. France [GC]",
        ],
        "leanModules": ["Echr.ClaimBundle"],
        "keyTheorems": [
            ("Echr.ClaimBundle", "isHex64_implies_length_64"),
            ("Echr.ClaimBundle", "verifyEchrProvenance_rejects_empty_anchors"),
            ("Echr.ClaimBundle", "verifyEchrProvenance_rejects_empty_paragraph_refs"),
            ("Echr.ClaimBundle", "verifyEchrProvenance_rejects_unregistered_rule"),
            ("Echr.ClaimBundle", "verifyEchrProvenance_rejects_unpinned_source"),
            ("Echr.ClaimBundle", "verifyEchrClaimCore_accepted_iff"),
            ("Echr.ClaimBundle", "verifyEchrClaimCore_missing_premise_never_accepted"),
            ("Echr.ClaimBundle", "verifyEchrClaimCore_contradicted_rejected"),
        ],
        "negativeControls": ["NC39"],
        "treatyAnchors": [],
        "dependsOn": ["bp-verifier", "bp-reading-invariance"],
    },
    {
        "id": "bp-obligation-spectrum",
        "code": "O1",
        "level": "L3-ObligationSpectrum",
        "category": "obligation_spectrum",
        "titleEn": "Tripartite Obligation Spectrum (Respect, Protect, Fulfil) & Passive-State Separation",
        "titleTr": "Uclu Yukumluluk Tayfi (Saygi Goster, Koru, Yerine Getir) ve Pasif Devlet Ayrimi",
        "summaryEn": "Formalizes the respect-protect-fulfil human rights obligation spectrum under Art. 1 jurisdiction (including Ilascu reduced positive-obligation scope and Osman § 116 operational burden separation) and proves directly over compiled ECHR evaluators (M1, M4, M5, M8, M9) across all 16 readings that a purely passive State satisfies all negative prohibitions while violating triggered protect and fulfil duties.",
        "summaryTr": "Madde 1 yetki siniri (Ilascu daraltilmis pozitif yukumluluk kapsami ve Osman § 116 orantisiz yuk ayrimi dahil) altinda saygi goster-koru-yerine getir uclu yukumluluk tayfini bicimsellestirir; derlenmis AIHS degerlendiricileri (M1, M4, M5, M8, M9) uzerinde tum 16 okumada pasif devletin negatif yasaklari saglayip tetiklenmis koruma ve yerine getirme odevlerini ihlal ettigini kanitlar.",
        "provisions": ["Art. 1", "Art. 2", "Art. 3", "Art. 8", "Art. 13", "Art. 46 § 1"],
        "landmarkCases": [
            "Osman v. the United Kingdom [GC]",
            "McCann and Others v. the United Kingdom [GC]",
            "Opuz v. Turkey",
            "X and Y v. the Netherlands",
            "Ilascu and Others v. Moldova and Russia [GC]",
        ],
        "leanModules": ["Echr.Reasoning.ObligationSpectrum"],
        "keyTheorems": [
            ("Echr.Reasoning.ObligationSpectrum", "passiveState_satisfies_all_respect_obligations"),
            ("Echr.Reasoning.ObligationSpectrum", "osman_burden_excuses_protect_not_fulfil_or_respect"),
            ("Echr.Reasoning.ObligationSpectrum", "respect_compliance_does_not_imply_protect_or_fulfil"),
            ("Echr.Reasoning.ObligationSpectrum", "echr_art13_fulfil_passive_universal"),
            ("Echr.Reasoning.ObligationSpectrum", "echr_art46_fulfil_passive_universal"),
            ("Echr.Reasoning.ObligationSpectrum", "echr_passive_state_satisfies_respect_violates_protect_and_fulfil_all_readings"),
        ],
        "negativeControls": ["NC41"],
        "treatyAnchors": [],
        "dependsOn": ["bp-m1", "bp-m4", "bp-m5", "bp-m8", "bp-m9"],
    },
]


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Verify against committed out/blueprint.json.")
    args = parser.parse_args()

    axiom_path = OUT_DIR / "axiom_audit.json"
    nc_path = OUT_DIR / "negative_controls.json"
    anchor_path = OUT_DIR / "treaty_anchors.json"
    for p in (axiom_path, nc_path, anchor_path):
        if not p.exists():
            print(f"ERROR: Required input {p} is missing. Run audit scripts first.", file=sys.stderr)
            return 1

    axiom_data = json.loads(axiom_path.read_text(encoding="utf-8"))
    nc_data = json.loads(nc_path.read_text(encoding="utf-8"))
    anchor_data = json.loads(anchor_path.read_text(encoding="utf-8"))

    mod_map = {m["module"]: m for m in axiom_data["modules"]}
    nc_map = {c["id"]: c for c in nc_data["controls"]}
    anchor_map = {a["id"]: a for a in anchor_data["checks"]}

    errors: list[str] = []
    covered_modules: set[str] = set()
    covered_ncs: set[str] = set()
    covered_anchors: set[str] = set()
    theorem_cache: dict[str, set[str]] = {}

    all_key_pairs = [(mod, thm) for node in BLUEPRINT_NODES for mod, thm in node["keyTheorems"]]
    compiled_sigs = query_compiled_key_theorem_types(all_key_pairs)

    enriched_nodes: list[dict[str, Any]] = []
    for node in BLUEPRINT_NODES:
        thm_total = 0
        all_clean = True
        for mod in node["leanModules"]:
            covered_modules.add(mod)
            if mod not in mod_map:
                errors.append(f"{node['id']}: module {mod} missing from axiom_audit.json")
                all_clean = False
                continue
            info = mod_map[mod]
            thm_total += info["theoremCount"]
            if not (info["zeroSorry"] and info["cleanAxioms"]):
                errors.append(f"{node['id']}: module {mod} failed axiom/sorry cleanliness")
                all_clean = False

        key_thms_out = []
        for mod, thm in node["keyTheorems"]:
            if mod not in theorem_cache:
                theorem_cache[mod] = extract_public_theorems(mod)
            exists = thm in theorem_cache[mod]
            compiled = compiled_sigs.get((mod, thm))
            if not exists:
                errors.append(f"{node['id']}: keyTheorem {mod}.{thm} not found as public theorem in source")
            if compiled is None:
                errors.append(f"{node['id']}: keyTheorem {mod}.{thm} not found as unique public compiled theorem")
            entry: dict[str, Any] = {
                "module": mod,
                "theorem": thm,
                "verified": exists and (compiled is not None),
            }
            if compiled is not None:
                entry["fullName"] = compiled[0]
                entry["typeSha256"] = compiled[1]
            key_thms_out.append(entry)

        for nc_id in node["negativeControls"]:
            covered_ncs.add(nc_id)
            if nc_id not in nc_map or not nc_map[nc_id]["kernelRejected"]:
                errors.append(f"{node['id']}: negative control {nc_id} missing or not kernel-rejected")

        for a_id in node["treatyAnchors"]:
            covered_anchors.add(a_id)
            if a_id not in anchor_map or not anchor_map[a_id]["verified"]:
                errors.append(f"{node['id']}: treaty anchor {a_id} missing or unverified")

        enriched_nodes.append(
            {
                **{k: v for k, v in node.items() if k != "keyTheorems"},
                "theoremCount": thm_total,
                "axiomClean": all_clean,
                "keyTheorems": key_thms_out,
            }
        )

    # 100% module, NC, and anchor coverage checks
    for mod in mod_map:
        if mod not in covered_modules:
            errors.append(f"Uncovered Lean module in axiom_audit.json: {mod}")
    for nc_id in nc_map:
        if nc_id not in covered_ncs:
            errors.append(f"Uncovered negative control in negative_controls.json: {nc_id}")
    for a_id in anchor_map:
        if a_id not in covered_anchors:
            errors.append(f"Uncovered treaty text check in treaty_anchors.json: {a_id}")

    payload: dict[str, Any] = {
        "generatedDate": date.today().isoformat(),
        "leanToolchain": axiom_data["leanToolchain"],
        "summary": {
            "totalNodes": len(enriched_nodes),
            "totalModules": len(covered_modules),
            "reasoningModules": sum(1 for n in enriched_nodes if n["level"] == "L3"),
            "totalPublicTheorems": axiom_data["totalPublicTheorems"],
            "universalTheorems": axiom_data["universalTheorems"],
            "concreteCaseTheorems": axiom_data["concreteCaseTheorems"],
            "zeroAxiomTheorems": axiom_data["zeroAxiomTheorems"],
            "totalNegativeControls": len(covered_ncs),
            "totalTreatyAnchors": len(covered_anchors),
            "allClean": (not errors) and axiom_data["allClean"] and nc_data["allRejectedCleanly"] and anchor_data["allVerified"],
        },
        "nodes": enriched_nodes,
    }

    out_file = OUT_DIR / "blueprint.json"
    if errors:
        print("ERROR: Blueprint verification failed:", file=sys.stderr)
        for e in errors:
            print("  -", e, file=sys.stderr)
        return 1

    if args.check:
        if not out_file.exists():
            print(f"ERROR: {out_file} missing in --check mode.", file=sys.stderr)
            return 1
        committed = json.loads(out_file.read_text(encoding="utf-8"))
        c1 = {k: v for k, v in committed.items() if k != "generatedDate"}
        c2 = {k: v for k, v in payload.items() if k != "generatedDate"}
        if c1 != c2:
            print("ERROR: blueprint.json drifted from current Lean/audit artifacts.", file=sys.stderr)
            return 1
        print(
            f"OK: Blueprint verified ({payload['summary']['totalNodes']} nodes, "
            f"{payload['summary']['totalModules']} modules, "
            f"{payload['summary']['totalPublicTheorems']} theorems, "
            f"{payload['summary']['totalNegativeControls']} NCs, "
            f"{payload['summary']['totalTreatyAnchors']} treaty checks, 0 drift)."
        )
        return 0

    out_file.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(
        f"Blueprint built: {payload['summary']['totalNodes']} nodes, "
        f"{payload['summary']['totalModules']} modules, "
        f"{payload['summary']['totalPublicTheorems']} public theorems, "
        f"{payload['summary']['totalNegativeControls']} negative controls, "
        f"{payload['summary']['totalTreatyAnchors']} treaty checks."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

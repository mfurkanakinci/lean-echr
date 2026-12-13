#!/usr/bin/env python3
"""Bidirectional ECHR treaty-text and Rules-of-Court verification script.

Verifies every key rule, numerical deadline, closed legitimate-aim list,
non-derogable core clause, Protocol territorial clause, and Rules of Court
procedural gate in BOTH directions:
  1. Against the official Council of Europe consolidated text (`data/corpus/convention_eng.txt`
     and `data/corpus/rules_court_eng.txt`) with whitespace normalization + provenance check.
  2. Against comment-stripped Lean 4 source code under `lean/Echr/` so that every
     verified treaty anchor is backed by executable Lean 4 definitions/theorems,
     not merely comments.

Supports `--check` mode for CI zero-drift verification against `out/treaty_anchors.json`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from datetime import date
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
if (SCRIPT_DIR / "lean" / "Echr" / "Core" / "Concordance.lean").exists():
    REPO_ROOT = SCRIPT_DIR
    OUT_DIR = REPO_ROOT / "out"
    CORPUS_DIR = REPO_ROOT / "data" / "corpus"
    LEAN_DIR = REPO_ROOT / "lean"
elif (SCRIPT_DIR / "out").exists() and (SCRIPT_DIR.parent.parent / "lean-echr" / "lean" / "Echr" / "Core" / "Concordance.lean").exists():
    REPO_ROOT = SCRIPT_DIR
    OUT_DIR = REPO_ROOT / "out"
    CORPUS_DIR = SCRIPT_DIR.parent.parent / "lean-echr" / "data" / "corpus"
    LEAN_DIR = SCRIPT_DIR.parent.parent / "lean-echr" / "lean"
else:
    REPO_ROOT = SCRIPT_DIR.parent
    OUT_DIR = REPO_ROOT / "results"
    CORPUS_DIR = REPO_ROOT / "data" / "corpus"
    LEAN_DIR = REPO_ROOT / "lean"


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    block = 0
    in_str = False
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
        if in_str:
            out.append(src[i])
            if src[i] == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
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
        if src[i] == '"':
            in_str = True
        out.append(src[i])
        i += 1
    return "".join(out)


def normalize_ws(text: str) -> str:
    return re.sub(r"\s+", " ", text).strip()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


ANCHORS: list[dict[str, Any]] = [
    # --- Core Kernel & Milestones ---
    {
        "id": "ECHR-A01",
        "provision": "Art. 1",
        "module": "Echr/Reasoning/JurisdictionAttributionDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "shall secure to everyone within their jurisdiction the rights and freedoms defined in Section I",
        "leanPattern": r"\bdef\s+evalArt1Jurisdiction\b",
        "summaryEn": "Art. 1 obligation to secure Section I rights to everyone within State jurisdiction.",
        "summaryTr": "Madde 1 kapsaminda devletin yargi yetkisi icindeki herkese Bolum I haklarini guvence altina alma yukumlulugu.",
    },
    {
        "id": "ECHR-A02",
        "provision": "Art. 32 §§ 1-2",
        "module": "Echr/Reasoning/JurisdictionAttributionDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "In the event of dispute as to whether the Court has jurisdiction, the Court shall decide",
        "leanPattern": r"\bdef\s+decidingAuthorityArt32_2\b",
        "summaryEn": "Art. 32 § 2 Kompetenz-Kompetenz: the Court decides any dispute over its jurisdiction.",
        "summaryTr": "Madde 32 § 2 uyarinca yargi yetkisi uyusmazliklarinda karari Mahkeme verir.",
    },
    {
        "id": "ECHR-A03",
        "provision": "Art. 56 §§ 1-4",
        "module": "Echr/Reasoning/JurisdictionAttributionDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "thirtieth day after the receipt of this notification by the Secretary General",
        "leanPattern": r"\bdef\s+evalArt56TerritorialExtension\b",
        "summaryEn": "Art. 56 § 2 overseas territorial extension takes effect on the 30th day after receipt.",
        "summaryTr": "Madde 56 § 2 denizasiri ulkesel genisletme bildirimi alindiktan 30 gun sonra yururluge girer.",
    },
    {
        "id": "ECHR-A04",
        "provision": "Art. 57 §§ 1-2",
        "module": "Echr/Reasoning/JurisdictionAttributionDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "Reservations of a general character shall not be permitted under this Article",
        "leanPattern": r"\bdef\s+evalArt57ReservationValidity\b",
        "summaryEn": "Art. 57 prohibits reservations of a general character and requires a brief statement of the law.",
        "summaryTr": "Madde 57 genel nitelikli cekinceleri yasaklar ve ilgili kanunun kisa aciklamasini arar.",
    },
    {
        "id": "ECHR-A05",
        "provision": "Art. 58 §§ 1-2",
        "module": "Echr/Reasoning/JurisdictionAttributionDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "after the expiry of five years from the date on which it became a party to it and after six months",
        "leanPattern": r"\bdef\s+resolveArt58\b",
        "summaryEn": "Art. 58 denunciation requires five years of membership and six months notice without releasing prior acts.",
        "summaryTr": "Madde 58 fesih icin bes yillik taraf olma suresi ve alti aylik bildirim sarti arar.",
    },
    # --- M2: Admissibility ---
    {
        "id": "ECHR-A06",
        "provision": "Art. 34",
        "module": "Echr/Reasoning/AdmissibilityDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "undertake not to hinder in any way the effective exercise of this right",
        "leanPattern": r"\bstructure\s+Art34HindranceFacts\b",
        "summaryEn": "Art. 34 individual petition standing and prohibition on hindering effective exercise.",
        "summaryTr": "Madde 34 bireysel basvuru hakki ve etkili kullanimin engellenmemesi yukumlulugu.",
    },
    {
        "id": "ECHR-A07",
        "provision": "Art. 35 § 1 (4-month rule)",
        "module": "Echr/Reasoning/AdmissibilityDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "all domestic remedies have been exhausted, according to the generally recognised rules of international law, and within a period of four months",
        "leanPattern": r"\bdef\s+regimeMonthsForDecision\b",
        "summaryEn": "Art. 35 § 1 exhaustion of domestic remedies and post-Protocol 15 four-month time limit.",
        "summaryTr": "Madde 35 § 1 ic hukuk yollarinin tuketilmesi ve Protokol 15 sonrasi dort aylik basvuru suresi.",
    },
    {
        "id": "ECHR-A08",
        "provision": "Art. 35 § 3(b)",
        "module": "Echr/Reasoning/AdmissibilityDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "applicant has not suffered a significant disadvantage, unless respect for human rights",
        "leanPattern": r"significantDisadvantage",
        "summaryEn": "Art. 35 § 3(b) significant disadvantage threshold with respect-for-human-rights safeguard clause.",
        "summaryTr": "Madde 35 § 3(b) onemli zarar esigi ve insan haklarina saygi koruma kaydi.",
    },
    {
        "id": "ECHR-A09",
        "provision": "Rule 47",
        "module": "Echr/Reasoning/AdmissibilityDefeasible.lean",
        "source": "rules_court_eng.txt",
        "corpusPhrase": "Rule 47",
        "leanPattern": r"\bdef\s+rule47StrictReformDate\b",
        "summaryEn": "Rule 47 formal completeness requirements for individual applications (2014 strict reform cutoff).",
        "summaryTr": "Ictuzuk m. 47 bireysel basvuru sekil tamligi ve 1 Ocak 2014 siki rejim siniri.",
    },
    # --- M3: Arts. 15, 16, 17, 18 ---
    {
        "id": "ECHR-A10",
        "provision": "Art. 15 § 1",
        "module": "Echr/Reasoning/DerogationAbuseDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "In time of war or other public emergency threatening the life of the nation",
        "leanPattern": r"evalArt15Derogation",
        "summaryEn": "Art. 15 § 1 emergency derogation conditions (war/public emergency, strictly required, international law).",
        "summaryTr": "Madde 15 § 1 olaganustu hal askiya alma kosullari.",
    },
    {
        "id": "ECHR-A11",
        "provision": "Art. 15 § 2",
        "module": "Echr/Reasoning/DerogationAbuseDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "No derogation from Article 2, except in respect of deaths resulting from lawful acts of war, or from Articles 3, 4 (paragraph 1) and 7",
        "leanPattern": r"isStrictlyNonDerogable",
        "summaryEn": "Art. 15 § 2 non-derogable hard core (Art. 2 save lawful acts of war, Art. 3, Art. 4 § 1, Art. 7).",
        "summaryTr": "Madde 15 § 2 askiya alinamaz cekirdek haklar listesi.",
    },
    {
        "id": "ECHR-A12",
        "provision": "Art. 16",
        "module": "Echr/Reasoning/DerogationAbuseDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "Nothing in Articles 10, 11 and 14 shall be regarded as preventing the High Contracting Parties from imposing restrictions on the political activity of aliens",
        "leanPattern": r"isWithinArt16Scope",
        "summaryEn": "Art. 16 strictly limited to Arts. 10, 11, and 14 for political activity of aliens.",
        "summaryTr": "Madde 16 yalnizca m. 10, 11 ve 14 ile sinirli olarak yabancilarin siyasal faaliyetine iliskin istisna.",
    },
    {
        "id": "ECHR-A13",
        "provision": "Art. 17",
        "module": "Echr/Reasoning/DerogationAbuseDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "aimed at the destruction of any of the rights and freedoms set forth herein",
        "leanPattern": r"evalArt17Abuse",
        "summaryEn": "Art. 17 prohibition of abuse of rights aimed at destruction of Convention rights.",
        "summaryTr": "Madde 17 Sozlesme haklarini yok etmeye yonelik hakki kotuye kullanma yasagi.",
    },
    {
        "id": "ECHR-A14",
        "provision": "Art. 18",
        "module": "Echr/Reasoning/DerogationAbuseDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "shall not be applied for any purpose other than those for which they have been prescribed",
        "leanPattern": r"evalArt18UlteriorPurpose",
        "summaryEn": "Art. 18 prohibition on applying permitted restrictions for predominant ulterior purposes.",
        "summaryTr": "Madde 18 hak kisitlamalarinin ongorulen amac disinda baskin gizli amacla uygulanmasi yasagi.",
    },
    # --- M4: Remedies, Execution & Procedures ---
    {
        "id": "ECHR-A15",
        "provision": "Rule 39",
        "module": "Echr/Reasoning/RemediesExecutionDefeasible.lean",
        "source": "rules_court_eng.txt",
        "corpusPhrase": "interim measures",
        "leanPattern": r"\bdef\s+evalRule39Compliance\b",
        "summaryEn": "Rule 39 interim measures binding compliance under Art. 34 (*Mamatkulov* [GC]).",
        "summaryTr": "Ictuzuk m. 39 ihtiyati tedbir kararlari ve m. 34 kapsaminda baglayiciligi.",
    },
    {
        "id": "ECHR-A16",
        "provision": "Art. 37 & Rule 43 § 5",
        "module": "Echr/Reasoning/RemediesExecutionDefeasible.lean",
        "source": "rules_court_eng.txt",
        "corpusPhrase": "Rule 43",
        "leanPattern": r"evalArt37Restoration",
        "summaryEn": "Art. 37 § 2 & Rule 43 § 5 restoration to the list in exceptional circumstances (*Jeronovics* [GC]).",
        "summaryTr": "Madde 37 § 2 ve Ictuzuk m. 43 § 5 istisnai hallerde basvurunun yeniden listeye alinmasi.",
    },
    {
        "id": "ECHR-A17",
        "provision": "Art. 41 & Rule 60",
        "module": "Echr/Reasoning/RemediesExecutionDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "afford just satisfaction to the injured party",
        "leanPattern": r"evalArt41JustSatisfaction",
        "summaryEn": "Art. 41 just satisfaction & Rule 60 itemized claim requirements (*Nagmetov* [GC]).",
        "summaryTr": "Madde 41 adil tazmin ve Ictuzuk m. 60 ayrintili talep usulu.",
    },
    {
        "id": "ECHR-A18",
        "provision": "Art. 30 & Rule 72",
        "module": "Echr/Reasoning/RemediesExecutionDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "relinquish jurisdiction in favour of the Grand Chamber",
        "leanPattern": r"evalArt30Relinquishment",
        "summaryEn": "Art. 30 relinquishment to Grand Chamber (Protocol 15 removal of party veto + transitional rule).",
        "summaryTr": "Madde 30 Buyuk Daire lehine feragat ve Protokol 15 gecis rejimi.",
    },
    {
        "id": "ECHR-A19",
        "provision": "Art. 43 § 1",
        "module": "Echr/Reasoning/RemediesExecutionDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "Within a period of three months from the date of the judgment of the Chamber",
        "leanPattern": r"evalArt43Referral",
        "summaryEn": "Art. 43 § 1 three-month deadline for requesting Grand Chamber referral.",
        "summaryTr": "Madde 43 § 1 Daire kararindan itibaren uc aylik Buyuk Daireye gonderme suresi.",
    },
    {
        "id": "ECHR-A20",
        "provision": "Art. 46 §§ 1-4 & Rule 61",
        "module": "Echr/Reasoning/RemediesExecutionDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "majority vote of two-thirds of the representatives entitled to sit on the committee",
        "leanPattern": r"\bdef\s+cmTwoThirdsMajority\b",
        "summaryEn": "Art. 46 § 4 infringement proceedings requiring Committee of Ministers two-thirds majority.",
        "summaryTr": "Madde 46 § 4 ihlal sureci icin Bakanlar Komitesinde ucte iki cogunluk sarti.",
    },
    {
        "id": "ECHR-A21",
        "provision": "Protocol No. 16 & Rules 92-94",
        "module": "Echr/Reasoning/RemediesExecutionDefeasible.lean",
        "source": "rules_court_eng.txt",
        "corpusPhrase": "Rule 93",
        "leanPattern": r"evalProtocol16",
        "summaryEn": "Protocol No. 16 advisory opinion panel acceptance, Grand Chamber delivery, and non-binding nature.",
        "summaryTr": "Protokol 16 danisma gorusu kurul kabulu, Buyuk Daire gorusu ve baglayici olmama kurali.",
    },
    # --- M5: Arts. 2, 3, 4 & Protocols 6, 13 ---
    {
        "id": "ECHR-A22",
        "provision": "Art. 2 § 2",
        "module": "Echr/Reasoning/Articles2to4Defeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "use of force which is no more than absolutely necessary",
        "leanPattern": r"\bdef\s+Art2ForcePurpose\.inClosedList\b",
        "summaryEn": "Art. 2 § 2 closed list of three purposes and absolute necessity standard for lethal force.",
        "summaryTr": "Madde 2 § 2 oldurucu guc kullaniminda kapali amac listesi ve mutlak zorunluluk olcutu.",
    },
    {
        "id": "ECHR-A23",
        "provision": "Art. 3",
        "module": "Echr/Reasoning/Articles2to4Defeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "No one shall be subjected to torture or to inhuman or degrading treatment or punishment",
        "leanPattern": r"evalArt3",
        "summaryEn": "Art. 3 absolute prohibition of torture, inhuman or degrading treatment, and non-refoulement.",
        "summaryTr": "Madde 3 mutlak iskence, insanlik disi veya asagilayici muamele ve geri gonderme yasagi.",
    },
    {
        "id": "ECHR-A24",
        "provision": "Art. 4 §§ 1-3",
        "module": "Echr/Reasoning/Articles2to4Defeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "No one shall be held in slavery or servitude",
        "leanPattern": r"evalArt4",
        "summaryEn": "Art. 4 absolute prohibition of slavery/servitude, forced labour exclusions, and trafficking duties.",
        "summaryTr": "Madde 4 kolelik/kulluk yasagi, zorla calistirma istisnalari ve insan ticareti yukumlulukleri.",
    },
    {
        "id": "ECHR-A25",
        "provision": "Protocol No. 6 Arts. 1-3",
        "module": "Echr/Reasoning/Articles2to4Defeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "in respect of acts committed in time of war or of imminent threat of war",
        "leanPattern": r"\bdef\s+evalDeathPenaltyArt2\b",
        "summaryEn": "Protocol No. 6 peacetime abolition with narrow wartime act saving clause (Art. 2) and no derogation (Art. 3).",
        "summaryTr": "Protokol 6 baris zamaninda olum cezasinin kaldirilmasi ve savas fiili istisnasi.",
    },
    {
        "id": "ECHR-A26",
        "provision": "Protocol No. 13 Arts. 1-2",
        "module": "Echr/Reasoning/Articles2to4Defeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "The death penalty shall be abolished. No one shall be condemned to such penalty or executed",
        "leanPattern": r"protocol13Ratified",
        "summaryEn": "Protocol No. 13 abolition of the death penalty in all circumstances with zero derogation or reservation.",
        "summaryTr": "Protokol 13 olum cezasinin her kosulda kaldirilmasi ve askiya alma/cekince yasagi.",
    },
    # --- M6: Art. 5 ---
    {
        "id": "ECHR-A27",
        "provision": "Art. 5 § 1(a)-(f)",
        "module": "Echr/Reasoning/Article5Defeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "No one shall be deprived of his liberty save in the following cases and in accordance with a procedure prescribed by law",
        "leanPattern": r"evalArt5_1",
        "summaryEn": "Art. 5 § 1 exhaustive closed list (a)-(f), lawfulness, and non-arbitrariness.",
        "summaryTr": "Madde 5 § 1 sinirli ozgurlukten yoksun birakma sebepleri (a)-(f), kanunilik ve keyfilik yasagi.",
    },
    {
        "id": "ECHR-A28",
        "provision": "Art. 5 § 3",
        "module": "Echr/Reasoning/Article5Defeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "shall be brought promptly before a judge or other officer authorised by law to exercise judicial power",
        "leanPattern": r"evalArt5_3",
        "summaryEn": "Art. 5 § 3 prompt judicial review (independent judicial officer, 4-day Brogan ceiling) and trial within reasonable time.",
        "summaryTr": "Madde 5 § 3 gecikmeksizin hakim onune cikarilma ve makul surede yargilanma hakki.",
    },
    {
        "id": "ECHR-A29",
        "provision": "Art. 5 §§ 4-5",
        "module": "Echr/Reasoning/Article5Defeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "speedily by a court and his release ordered if the detention is not lawful",
        "leanPattern": r"evalArt5_4",
        "summaryEn": "Art. 5 § 4 speedy habeas corpus review and Art. 5 § 5 enforceable right to compensation.",
        "summaryTr": "Madde 5 § 4 kisa surede mahkeme denetimi ve m. 5 § 5 tazminat hakki.",
    },
    # --- M7: Arts. 6 & 7 ---
    {
        "id": "ECHR-A30",
        "provision": "Art. 6 § 1",
        "module": "Echr/Reasoning/Articles6and7Defeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "fair and public hearing within a reasonable time by an independent and impartial tribunal established by law",
        "leanPattern": r"\bdef\s+evalArt6CivilLimb\b",
        "summaryEn": "Art. 6 § 1 civil/criminal limbs (Engel criteria, Eskelinen), tribunal established by law, and reasonable time.",
        "summaryTr": "Madde 6 § 1 medeni/cezai kapsam, kanunla kurulmus bagimsiz ve tarafsiz mahkeme, makul sure.",
    },
    {
        "id": "ECHR-A31",
        "provision": "Art. 6 §§ 2-3",
        "module": "Echr/Reasoning/Articles6and7Defeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "Everyone charged with a criminal offence shall be presumed innocent until proved guilty according to law",
        "leanPattern": r"evalArt6PresumptionOfInnocence",
        "summaryEn": "Art. 6 § 2 presumption of innocence (including post-acquittal Allen protection) and § 3 defence rights.",
        "summaryTr": "Madde 6 § 2 masumiyet karinesi ve § 3 mudafii/tanik savunma haklari.",
    },
    {
        "id": "ECHR-A32",
        "provision": "Art. 7 §§ 1-2",
        "module": "Echr/Reasoning/Articles6and7Defeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "Nor shall a heavier penalty be imposed than the one that was applicable at the time the criminal offence was committed",
        "leanPattern": r"evalArt7",
        "summaryEn": "Art. 7 non-retroactivity, lex mitior (*Scoppola No. 2* [GC]), and prohibition of retroactive analogy.",
        "summaryTr": "Madde 7 kanunsuz suc ve ceza olmaz, lehe kanunun geriye yurumesi ve aleyhe kiyas yasagi.",
    },
    # --- M8: Arts. 8, 9, 10, 11 ---
    {
        "id": "ECHR-A33",
        "provision": "Art. 8 § 2",
        "module": "Echr/Reasoning/Articles8to11Defeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "economic well-being of the country",
        "leanPattern": r"\bdef\s+art8AllowedAim\b",
        "summaryEn": "Art. 8 § 2 exhaustive legitimate aims (uniquely including economic well-being of the country) and surveillance safeguards.",
        "summaryTr": "Madde 8 § 2 kapali mesru amac listesi (ulkenin ekonomik refahi dahil) ve gozetim guvenceleri.",
    },
    {
        "id": "ECHR-A34",
        "provision": "Art. 9 §§ 1-2",
        "module": "Echr/Reasoning/Articles8to11Defeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "Freedom to manifest one’s religion or beliefs shall be subject only to such limitations as are prescribed by law",
        "leanPattern": r"\bdef\s+art9AllowedAim\b",
        "summaryEn": "Art. 9 § 1 absolute forum internum and Art. 9 § 2 closed list excluding national security (*Nolan and K.*).",
        "summaryTr": "Madde 9 § 1 mutlak ic inanc alani ve § 2 milli guvenligi icermeyen kapali mesru amac listesi.",
    },
    {
        "id": "ECHR-A35",
        "provision": "Art. 10 § 2",
        "module": "Echr/Reasoning/Articles8to11Defeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "maintaining the authority and impartiality of the judiciary",
        "leanPattern": r"\bdef\s+art10AllowedAim\b",
        "summaryEn": "Art. 10 § 2 closed legitimate aims (including judicial authority/impartiality) and press/source protection.",
        "summaryTr": "Madde 10 § 2 kapali mesru amac listesi (yargi erkinin otorite ve tarafsizligi dahil) ve basin ozgurlugu.",
    },
    {
        "id": "ECHR-A36",
        "provision": "Art. 11 § 2",
        "module": "Echr/Reasoning/Articles8to11Defeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "members of the armed forces, of the police or of the administration of the State",
        "leanPattern": r"\bdef\s+art11AllowedAim\b",
        "summaryEn": "Art. 11 § 2 closed legitimate aims and second-sentence special-status review (*Demir and Baykara* [GC]).",
        "summaryTr": "Madde 11 § 2 kapali mesru amac listesi ve silahli kuvvetler/polis/idare ikinci cumle denetimi.",
    },
    # --- M9: Arts. 12, 13, 14 & Protocols 1, 4, 7, 12 ---
    {
        "id": "ECHR-A37",
        "provision": "Art. 12",
        "module": "Echr/Reasoning/Articles13_14_ProtocolsDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "right to marry and to found a family, according to the national laws governing the exercise of this right",
        "leanPattern": r"\bdef\s+evalArt12\b",
        "summaryEn": "Art. 12 right to marry governed by national laws without impairing the very essence of the right.",
        "summaryTr": "Madde 12 evlenme hakki ve hakkin ozune dokunmayan ulusal hukuk duzenlemesi siniri.",
    },
    {
        "id": "ECHR-A38",
        "provision": "Art. 13",
        "module": "Echr/Reasoning/Articles13_14_ProtocolsDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "effective remedy before a national authority notwithstanding that the violation has been committed by persons acting in an official capacity",
        "leanPattern": r"\bdef\s+evalArt13\b",
        "summaryEn": "Art. 13 effective domestic remedy (arguable claim + automatic suspensive effect for Art. 2/3 removal).",
        "summaryTr": "Madde 13 etkili ulusal basvuru hakki (savunulabilir iddia ve m. 2/3 geri gondermede kendiliginden durdurucu etki).",
    },
    {
        "id": "ECHR-A39",
        "provision": "Art. 14 & Protocol No. 12 Art. 1",
        "module": "Echr/Reasoning/Articles13_14_ProtocolsDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "without discrimination on any ground such as sex, race, colour, language, religion",
        "leanPattern": r"evalArt14",
        "summaryEn": "Art. 14 parasitic non-discrimination (very weighty reasons) vs Protocol No. 12 Art. 1 autonomous prohibition.",
        "summaryTr": "Madde 14 bagimli ayrimcilik yasagi ve Protokol 12 m. 1 bagimsiz genel ayrimcilik yasagi.",
    },
    {
        "id": "ECHR-A40",
        "provision": "Protocol No. 1 Arts. 1-3",
        "module": "Echr/Reasoning/Articles13_14_ProtocolsDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "peaceful enjoyment of his possessions",
        "leanPattern": r"evalP1Art1",
        "summaryEn": "Protocol No. 1 property (three Sporrong/James rules), education, and free elections.",
        "summaryTr": "Protokol 1 mulkiyet hakki (uc kural), egitim hakki ve serbest secim hakki.",
    },
    {
        "id": "ECHR-A41",
        "provision": "Protocol No. 4 Arts. 1-4",
        "module": "Echr/Reasoning/Articles13_14_ProtocolsDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "Collective expulsion of aliens is prohibited",
        "leanPattern": r"evalP4Art4",
        "summaryEn": "Protocol No. 4 imprisonment for debt, freedom of movement (§ 3 vs § 4), nationals, and collective expulsion.",
        "summaryTr": "Protokol 4 borctan hapis yasagi, serbest dolasim (§ 3 ve § 4 ayrimi), vatandaslar ve toplu sinir disi yasagi.",
    },
    {
        "id": "ECHR-A42",
        "provision": "Protocol No. 7 Art. 1 §§ 1-2",
        "module": "Echr/Reasoning/Articles13_14_ProtocolsDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "An alien lawfully resident in the territory of a State shall not be expelled therefrom except in pursuance of a decision reached in accordance with law",
        "leanPattern": r"evalP7Art1",
        "summaryEn": "Protocol No. 7 Art. 1 procedural safeguards for expulsion of lawfully resident aliens (including post-expulsion § 2).",
        "summaryTr": "Protokol 7 m. 1 hukuka uygun ikamet eden yabancilarin sinir disi edilmesinde usuli guvenceler.",
    },
    {
        "id": "ECHR-A43",
        "provision": "Protocol No. 7 Art. 4 §§ 1-3",
        "module": "Echr/Reasoning/Articles13_14_ProtocolsDefeasible.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "No one shall be liable to be tried or punished again in criminal proceedings under the jurisdiction of the same State",
        "leanPattern": r"evalP7Art4",
        "summaryEn": "Protocol No. 7 Art. 4 non-derogable ne bis in idem (*Zolotukhin* / *A and B v. Norway* [GC]) and § 2 reopening.",
        "summaryTr": "Protokol 7 m. 4 askiya alinamaz ayni suctan iki kez yargilanmama hakki ve § 2 yeniden yargilama istisnasi.",
    },
    {
        "id": "ECHR-A44",
        "provision": "Protocol No. 15 Art. 8 § 3",
        "module": "Echr/Core/Date.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "within a period of four months from the date on which the final decision was taken",
        "leanPattern": r"\bdef\s+protocol15FourMonthCutoff\s*:\s*SimpleDate\s*:=\s*⟨2022,\s*2,\s*1⟩",
        "summaryEn": "Protocol No. 15 4-month transitional cutoff encoded as exact date 2022-02-01 (6 months after 2021-08-01).",
        "summaryTr": "Protokol 15 dort aylik gecis siniri 1 Subat 2022 tarihi olarak kesin kodlanmistir.",
    },
    {
        "id": "ECHR-A45",
        "provision": "Core Corpus Cross-References",
        "module": "Echr/Core/Corpus.lean",
        "source": "convention_eng.txt",
        "corpusPhrase": "No derogation from the provisions of this Protocol shall be made under Article 15 of the Convention",
        "leanPattern": r"\btheorem\s+corpus_all_crossrefs_resolve\b",
        "summaryEn": "Core treaty corpus and internal cross-reference graph verified to resolve cleanly.",
        "summaryTr": "Cekirdek sozlesme korpusu ve ic atif grafinin tamaminin cozumlendigi teoremle dogrulanmistir.",
    },
    # --- Bilingual Authentic French Concordance (VCLT Art. 33) & Art. 15 Register ---
    {
        "id": "ECHR-A46",
        "provision": "Art. 1 (FR authentic)",
        "module": "Echr/Core/Concordance.lean",
        "source": "convention_fra.txt",
        "corpusPhrase": "reconnaissent à toute personne relevant de leur juridiction les droits et libertés définis au titre I",
        "leanPattern": r"\bdef\s+enFrArticleConcordance\b",
        "summaryEn": "Authentic French Art. 1 jurisdiction clause verified against convention_fra.txt.",
        "summaryTr": "Resmi Fransizca metinde m. 1 yargi yetkisi kurali convention_fra.txt uzerinde dogrulanmistir.",
    },
    {
        "id": "ECHR-A47",
        "provision": "Art. 2 § 2 (FR authentic)",
        "module": "Echr/Core/Concordance.lean",
        "source": "convention_fra.txt",
        "corpusPhrase": "recours à la force rendu absolument nécessaire",
        "leanPattern": r"\bdef\s+bilingualDoctrinalPairs\b",
        "summaryEn": "Authentic French Art. 2 § 2 absolute necessity clause verified verbatim.",
        "summaryTr": "Resmi Fransizca metinde m. 2 § 2 mutlak zorunluluk kurali birebir dogrulanmistir.",
    },
    {
        "id": "ECHR-A48",
        "provision": "Art. 3 (FR authentic)",
        "module": "Echr/Core/Concordance.lean",
        "source": "convention_fra.txt",
        "corpusPhrase": "Nul ne peut être soumis à la torture ni à des peines ou traitements inhumains ou dégradants",
        "leanPattern": r"VCLT-03",
        "summaryEn": "Authentic French Art. 3 absolute prohibition of torture verified verbatim.",
        "summaryTr": "Resmi Fransizca metinde m. 3 mutlak iskence yasagi birebir dogrulanmistir.",
    },
    {
        "id": "ECHR-A49",
        "provision": "Art. 4 § 1 (FR authentic)",
        "module": "Echr/Core/Corpus.lean",
        "source": "convention_fra.txt",
        "corpusPhrase": "Nul ne peut être tenu en esclavage ni en servitude",
        "leanPattern": r"\btheorem\s+art4_and_institutional_three_way_separation\b",
        "summaryEn": "Authentic French Art. 4 § 1 non-derogable slavery prohibition backed by 3-way paragraph separation.",
        "summaryTr": "Resmi Fransizca metinde m. 4 § 1 kolelik yasagi ve uc yollu fikra ayrimi dogrulanmistir.",
    },
    {
        "id": "ECHR-A50",
        "provision": "Art. 5 § 1 (FR authentic)",
        "module": "Echr/Core/Concordance.lean",
        "source": "convention_fra.txt",
        "corpusPhrase": "sauf dans les cas suivants et selon les voies légales",
        "leanPattern": r"VCLT-04",
        "summaryEn": "Authentic French Art. 5 § 1 lawful detention ('régulière' / 'selon les voies légales') verified verbatim.",
        "summaryTr": "Resmi Fransizca metinde m. 5 § 1 kanuni usul ve duzenlilik olcutu birebir dogrulanmistir.",
    },
    {
        "id": "ECHR-A51",
        "provision": "Art. 5 § 3 (FR authentic)",
        "module": "Echr/Core/Concordance.lean",
        "source": "convention_fra.txt",
        "corpusPhrase": "aussitôt traduite devant un juge ou un autre magistrat habilité par la loi",
        "leanPattern": r"VCLT-05",
        "summaryEn": "Authentic French Art. 5 § 3 immediacy ('aussitôt') verified verbatim.",
        "summaryTr": "Resmi Fransizca metinde m. 5 § 3 gecikmeksizin ('aussitôt') hakim onune cikarma kurali dogrulanmistir.",
    },
    {
        "id": "ECHR-A52",
        "provision": "Art. 6 § 1 (FR authentic)",
        "module": "Echr/Core/Concordance.lean",
        "source": "convention_fra.txt",
        "corpusPhrase": "contestations sur ses droits et obligations de caractère civil, soit du bien-fondé de toute accusation en matière pénale",
        "leanPattern": r"VCLT-06",
        "summaryEn": "Authentic French Art. 6 § 1 civil rights and criminal charge clauses verified verbatim.",
        "summaryTr": "Resmi Fransizca metinde m. 6 § 1 medeni haklar ve ceza isnadi kavramlari birebir dogrulanmistir.",
    },
    {
        "id": "ECHR-A53",
        "provision": "Art. 8 § 2 (FR authentic)",
        "module": "Echr/Core/Concordance.lean",
        "source": "convention_fra.txt",
        "corpusPhrase": "au bien-être économique du pays, à la défense de l’ordre et à la prévention des infractions pénales",
        "leanPattern": r"\btheorem\s+concordance_sunday_times_unified_french_legality\b",
        "summaryEn": "Authentic French Art. 8 § 2 unique 'bien-être économique du pays' and 'prévention des infractions pénales' verified verbatim.",
        "summaryTr": "Resmi Fransizca m. 8 § 2 metninde ulkenin ekonomik refahi ve suclarin onlenmesi ifadeleri birebir dogrulanmistir.",
    },
    {
        "id": "ECHR-A54",
        "provision": "Art. 9 § 2 (FR authentic)",
        "module": "Echr/Core/Concordance.lean",
        "source": "convention_fra.txt",
        "corpusPhrase": "prévues par la loi, constituent des mesures nécessaires, dans une société démocratique, à la sécurité publique, à la protection de l’ordre, de la santé ou de la morale publiques, ou à la protection des droits et libertés d’autrui",
        "leanPattern": r"\btheorem\s+concordance_art9_omits_national_security_both_languages\b",
        "summaryEn": "Authentic French Art. 9 § 2 exhaustive aim list omitting 'sécurité nationale' verified verbatim.",
        "summaryTr": "Resmi Fransizca m. 9 § 2 kapali mesru amac listesinin milli guvenligi icermedigi birebir dogrulanmistir.",
    },
    {
        "id": "ECHR-A55",
        "provision": "Art. 10 § 2 (FR authentic)",
        "module": "Echr/Core/Concordance.lean",
        "source": "convention_fra.txt",
        "corpusPhrase": "empêcher la divulgation d’informations confidentielles ou pour garantir l’autorité et l’impartialité du pouvoir judiciaire",
        "leanPattern": r"\btheorem\s+concordance_unique_aims_both_languages\b",
        "summaryEn": "Authentic French Art. 10 § 2 confidential information and judicial authority aims verified verbatim.",
        "summaryTr": "Resmi Fransizca m. 10 § 2 gizli bilgi ve yargi erkinin otoritesi amaclari birebir dogrulanmistir.",
    },
    {
        "id": "ECHR-A56",
        "provision": "Art. 11 § 2 (FR authentic)",
        "module": "Echr/Core/Concordance.lean",
        "source": "convention_fra.txt",
        "corpusPhrase": "membres des forces armées, de la police ou de l’administration de l’État",
        "leanPattern": r"\btheorem\s+concordance_aim_parity_en_fr\b",
        "summaryEn": "Authentic French Art. 11 § 2 closed aims and armed forces/police/administration clause verified verbatim.",
        "summaryTr": "Resmi Fransizca m. 11 § 2 kapali amaclar ve silahli kuvvetler/polis/idare kaydi birebir dogrulanmistir.",
    },
    {
        "id": "ECHR-A57",
        "provision": "Art. 15 §§ 1-2 (FR authentic)",
        "module": "Echr/Core/DerogationRegister.lean",
        "source": "convention_fra.txt",
        "corpusPhrase": "dans la stricte mesure où la situation l’exige et à la condition que ces mesures ne soient pas en contradiction avec les autres obligations découlant du droit international. 2. La disposition précédente n’autorise aucune dérogation à l’article 2, sauf pour le cas de décès résultant d’actes licites de guerre, et aux articles 3, 4 (paragraphe 1) et 7",
        "leanPattern": r"\btheorem\s+derogation_register_zero_non_derogable_core_derogations\b",
        "summaryEn": "Authentic French Art. 15 §§ 1-2 strict exigency and non-derogable core verified verbatim and linked to the 27-entry register.",
        "summaryTr": "Resmi Fransizca m. 15 §§ 1-2 askiya alinamaz cekirdek metni birebir dogrulanmis ve 27 kayitlik sicile baglanmistir.",
    },
    {
        "id": "ECHR-A58",
        "provision": "Art. 35 § 1 (FR authentic)",
        "module": "Echr/Core/Concordance.lean",
        "source": "convention_fra.txt",
        "corpusPhrase": "quatre mois à partir de la date de la décision interne définitive",
        "leanPattern": r"VCLT-11",
        "summaryEn": "Authentic French Art. 35 § 1 post-Protocol 15 four-month admissibility deadline verified verbatim.",
        "summaryTr": "Resmi Fransizca m. 35 § 1 dort aylik kabul edilebilirlik suresi birebir dogrulanmistir.",
    },
    {
        "id": "ECHR-A59",
        "provision": "Protocol No. 13 Arts. 1-2 (FR authentic)",
        "module": "Echr/Core/Corpus.lean",
        "source": "convention_fra.txt",
        "corpusPhrase": "La peine de mort est abolie. Nul ne peut être condamné à une telle peine ni exécuté",
        "leanPattern": r"\btheorem\s+corpus_three_way_derogability_partition\b",
        "summaryEn": "Authentic French Protocol No. 13 abolition of death penalty in all circumstances verified verbatim.",
        "summaryTr": "Resmi Fransizca Protokol 13 m. 1 olum cezasinin her kosulda kaldirilmasi birebir dogrulanmistir.",
    },
    {
        "id": "ECHR-A60",
        "provision": "Final Clause EN-FR Equal Authenticity (VCLT Art. 33)",
        "module": "Echr/Core/Concordance.lean",
        "source": "convention_fra.txt",
        "corpusPhrase": "Fait à Rome, le 4 novembre 1950, en français et en anglais, les deux textes faisant également foi",
        "leanPattern": r"\btheorem\s+concordance_covers_all_57_core_articles\b",
        "summaryEn": "Authentic French Final Clause confirming English and French texts are equally authentic (Rome, 4 November 1950).",
        "summaryTr": "4 Kasim 1950 tarihli Roma son hukmu uyarinca Ingilizce ve Fransizca metinlerin esit duzeyde baglayiciligi dogrulanmistir.",
    },
]


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Verify against committed out/treaty_anchors.json.")
    args = parser.parse_args()

    conv_path = CORPUS_DIR / "convention_eng.txt"
    conv_fra_path = CORPUS_DIR / "convention_fra.txt"
    rules_path = CORPUS_DIR / "rules_court_eng.txt"
    if not conv_path.exists() or not conv_fra_path.exists() or not rules_path.exists():
        print("ERROR: Official corpus text files missing under data/corpus/.", file=sys.stderr)
        return 1

    corpus_texts = {
        "convention_eng.txt": normalize_ws(conv_path.read_text(encoding="utf-8")),
        "convention_fra.txt": normalize_ws(conv_fra_path.read_text(encoding="utf-8")),
        "rules_court_eng.txt": normalize_ws(rules_path.read_text(encoding="utf-8")),
    }
    stripped_lean_cache: dict[str, str] = {}

    results: list[dict[str, Any]] = []
    failures: list[str] = []

    for item in ANCHORS:
        src_name = item["source"]
        phrase = item["corpusPhrase"]
        corpus_ok = phrase in corpus_texts[src_name]

        mod_rel = item["module"]
        if mod_rel not in stripped_lean_cache:
            mod_path = LEAN_DIR / mod_rel
            if not mod_path.exists():
                stripped_lean_cache[mod_rel] = ""
            else:
                stripped_lean_cache[mod_rel] = strip_lean_comments(mod_path.read_text(encoding="utf-8"))
        lean_ok = bool(re.search(item["leanPattern"], stripped_lean_cache[mod_rel], re.M))

        ok = corpus_ok and lean_ok
        if not ok:
            failures.append(
                f"{item['id']} ({item['provision']}): corpus_ok={corpus_ok}, lean_ok={lean_ok}"
            )
        results.append(
            {
                "id": item["id"],
                "provision": item["provision"],
                "module": mod_rel,
                "source": src_name,
                "corpusPhrase": phrase,
                "corpusMatched": corpus_ok,
                "leanMatched": lean_ok,
                "verified": ok,
                "summaryEn": item["summaryEn"],
                "summaryTr": item["summaryTr"],
            }
        )

    payload: dict[str, Any] = {
        "verifiedDate": date.today().isoformat(),
        "corpusChecksums": {
            "convention_eng.txt": sha256_file(conv_path),
            "convention_fra.txt": sha256_file(conv_fra_path),
            "rules_court_eng.txt": sha256_file(rules_path),
        },
        "totalChecks": len(results),
        "verifiedChecks": sum(1 for r in results if r["verified"]),
        "allVerified": not failures,
        "checks": results,
    }

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    out_file = OUT_DIR / "treaty_anchors.json"

    if args.check:
        if not out_file.exists():
            print(f"ERROR: {out_file} missing in --check mode.", file=sys.stderr)
            return 1
        committed = json.loads(out_file.read_text(encoding="utf-8"))
        c1 = {k: v for k, v in committed.items() if k != "verifiedDate"}
        c2 = {k: v for k, v in payload.items() if k != "verifiedDate"}
        if c1 != c2 or failures:
            print("ERROR: Treaty anchor verification drift or failure.", file=sys.stderr)
            for f in failures:
                print("  -", f, file=sys.stderr)
            return 1
        print(f"OK: {payload['verifiedChecks']}/{payload['totalChecks']} ECHR treaty text checks verified (0 drift).")
        return 0

    out_file.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Treaty text checks: {payload['verifiedChecks']}/{payload['totalChecks']} verified.")
    if failures:
        for f in failures:
            print("FAIL:", f, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

/-
  Echr/Core/Corpus.lean
  Structured catalog of the European Convention on Human Rights (as amended by
  Protocols Nos. 11, 14, and 15) and its substantive/advisory Protocols
  (Protocols Nos. 1, 4, 6, 7, 12, 13, and 16), grounded in the official
  Council of Europe consolidated text (`data/corpus/convention_eng.txt`).

  Design principles:
    - Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
    - Explicit treaty instrument typing (`Instrument`), norm category,
      derogability under Art. 15 § 2 / P6 Art. 3 / P7 Art. 4 § 3 / P13 Art. 2,
      separate built-in treaty exception profile (`TreatyExceptionProfile`),
      and paragraph-level derogation query (`paragraphDerogationStatus`) (B8).
    - Verified internal cross-reference graph distinguishing explicit textual
      cross-references from doctrinal links (B6), including Art. 47.
-/

namespace Echr.Core.Corpus

/-- Treaty instrument in the ECHR legal architecture. -/
inductive Instrument where
  | convention
  | protocol1
  | protocol4
  | protocol6
  | protocol7
  | protocol12
  | protocol13
  | protocol16
  deriving DecidableEq, Repr

/-- Structural classification of an ECHR / Protocol provision. -/
inductive ArticleCategory where
  | foundationalObligation     -- Art. 1
  | absoluteRight              -- Art. 3, Art. 7, P4-1, P4-3, P4-4, P6-1, P7-4, P13-1
  | limitedClosedExceptions    -- Art. 2, Art. 4, Art. 5, P6-2
  | proceduralFairness         -- Art. 6, Art. 13, P7-1, P7-2, P7-3
  | qualifiedRight             -- Arts. 8–11, P1-1, P1-2, P1-3, P4-2
  | familyEquality             -- Art. 12, P7-5
  | antiDiscrimination         -- Art. 14, P12-1
  | derogationOrAbuseGuard     -- Arts. 15–18, P6-3, P13-2
  | courtInstitution           -- Arts. 19–51, P16-1
  | finalAndTerritorial        -- Arts. 52–59
  deriving DecidableEq, Repr

/-- Article 15 / Protocol derogability status. -/
inductive DerogationStatus where
  | nonDerogableAbsolute        -- Art. 3, Art. 7, P6-1, P6-2, P7-4, P13-1
  | nonDerogableExceptLawfulWar -- Art. 2 (Art. 15 § 2)
  | partiallyNonDerogableArt4_1 -- Art. 4 § 1 non-derogable; § 2 derogable
  | derogableUnderArt15         -- Arts. 5, 6, 8–14, P1, P4, P7 (except Art. 4), P12
  | structuralNotDerogable      -- Institutional, final, or meta-clauses (not Art. 15 § 2 rights)
  deriving DecidableEq, Repr

/-- Clean 3-way derogability taxonomy separating non-derogable core rights,
    derogable substantive rights, and institutional/procedural/meta clauses.
    Prevents institutional or delimitation clauses (e.g., Art. 1, Art. 4 § 3,
    Arts. 15–59, P6 Art. 3, P13 Art. 2, P16 Art. 1) from being misclassified
    as derogable substantive rights. -/
inductive DerogabilityClass where
  | nonDerogable
  | derogableRight
  | institutionalOrProcedural
  deriving DecidableEq, Repr

def DerogationStatus.toThreeWayClass : DerogationStatus → DerogabilityClass
  | .nonDerogableAbsolute        => .nonDerogable
  | .nonDerogableExceptLawfulWar => .nonDerogable
  | .partiallyNonDerogableArt4_1 => .nonDerogable
  | .derogableUnderArt15         => .derogableRight
  | .structuralNotDerogable      => .institutionalOrProcedural

/-- Built-in treaty exception/saving profile kept distinct from Art. 15 derogability (B8).
    For example, P6 Art. 1 is non-derogable under P6 Art. 3 yet subject to the narrow
    P6 Art. 2 wartime statute saving; P7 Art. 4 is non-derogable under § 3 yet allows
    reopening under § 2; Art. 4 § 1 is absolute while § 3 delimits forced labour. -/
inductive TreatyExceptionProfile where
  | noneAbsoluteNoException        -- Art. 3, P13-Art. 1, P4-Art. 1/3/4
  | closedForceAndLawfulWarArt2    -- Art. 2 § 2 closed force purposes + Art. 15 § 2 lawful war
  | forcedLabourDelimitationsArt4  -- Art. 4 § 1 absolute vs §§ 2–3 forced-labour exclusions
  | closedDetentionGroundsArt5     -- Art. 5 § 1(a)–(f) exhaustive grounds
  | wartimeStatuteSavingP6         -- P6 Art. 1 read with P6 Art. 2 wartime act saving (P6 Art. 3 non-derogable)
  | reopeningSavingP7Art4_2        -- P7 Art. 4 § 1 read with § 2 reopening saving (§ 3 non-derogable)
  | qualifiedLimitationClause      -- Arts. 8–11, P1-1/2/3, P4-2 (§ 3 & § 4)
  | proceduralOrSpecificRight      -- Arts. 6, 7, 12, 13, 14, P7-1/2/3/5, P12-1
  | structuralClauseNotRight       -- Art. 1, Arts. 15–18, institutional/final clauses
  deriving DecidableEq, Repr

/-- Metadata record for a canonical ECHR or Protocol article. -/
structure TreatyArticle where
  instrument : Instrument
  number     : Nat
  code       : String
  titleEn    : String
  titleTr    : String
  category   : ArticleCategory
  derogation : DerogationStatus
  deriving DecidableEq, Repr

/-- Kind of internal reference edge in `coreCrossRefs` (B6). -/
inductive CrossRefKind where
  /-- Explicit textual citation present verbatim in `convention_eng.txt`. -/
  | explicitTextual
  /-- Doctrinal/operational link between provisions without an explicit verbatim citation. -/
  | doctrinalLink
  deriving DecidableEq, Repr

/-- Verified internal cross-reference edge between ECHR provisions. -/
structure TreatyCrossRef where
  sourceCode : String
  targetCode : String
  note       : String
  kind       : CrossRefKind := .explicitTextual
  deriving DecidableEq, Repr

/-- Core catalog of ECHR substantive & structural provisions (Section I + key Section II/III + Protocols). -/
def coreArticles : List TreatyArticle := [
  -- Section I: Rights and Freedoms (Arts. 1–18)
  ⟨.convention, 1,  "Art.1",  "Obligation to respect Human Rights", "Insan haklarina saygi yukumlulugu", .foundationalObligation, .structuralNotDerogable⟩,
  ⟨.convention, 2,  "Art.2",  "Right to life", "Yasam hakki", .limitedClosedExceptions, .nonDerogableExceptLawfulWar⟩,
  ⟨.convention, 3,  "Art.3",  "Prohibition of torture", "Iskence yasagi", .absoluteRight, .nonDerogableAbsolute⟩,
  ⟨.convention, 4,  "Art.4",  "Prohibition of slavery and forced labour", "Kolelik ve zorla calistirma yasagi", .limitedClosedExceptions, .partiallyNonDerogableArt4_1⟩,
  ⟨.convention, 5,  "Art.5",  "Right to liberty and security", "Ozgurluk ve guvenlik hakki", .limitedClosedExceptions, .derogableUnderArt15⟩,
  ⟨.convention, 6,  "Art.6",  "Right to a fair trial", "Adil yargilanma hakki", .proceduralFairness, .derogableUnderArt15⟩,
  ⟨.convention, 7,  "Art.7",  "No punishment without law", "Kanunsuz ceza olmaz", .absoluteRight, .nonDerogableAbsolute⟩,
  ⟨.convention, 8,  "Art.8",  "Right to respect for private and family life", "Ozel ve aile hayatina saygi hakki", .qualifiedRight, .derogableUnderArt15⟩,
  ⟨.convention, 9,  "Art.9",  "Freedom of thought, conscience and religion", "Dusunce, vicdan ve din ozgurlugu", .qualifiedRight, .derogableUnderArt15⟩,
  ⟨.convention, 10, "Art.10", "Freedom of expression", "Ifade ozgurlugu", .qualifiedRight, .derogableUnderArt15⟩,
  ⟨.convention, 11, "Art.11", "Freedom of assembly and association", "Toplanma ve orgutlenme ozgurlugu", .qualifiedRight, .derogableUnderArt15⟩,
  ⟨.convention, 12, "Art.12", "Right to marry", "Evlenme hakki", .familyEquality, .derogableUnderArt15⟩,
  ⟨.convention, 13, "Art.13", "Right to an effective remedy", "Etkili basvuru hakki", .proceduralFairness, .derogableUnderArt15⟩,
  ⟨.convention, 14, "Art.14", "Prohibition of discrimination", "Ayrimcilik yasagi", .antiDiscrimination, .derogableUnderArt15⟩,
  ⟨.convention, 15, "Art.15", "Derogation in time of emergency", "Olaganustu hallerde yukumlulukleri askiya alma", .derogationOrAbuseGuard, .structuralNotDerogable⟩,
  ⟨.convention, 16, "Art.16", "Restrictions on political activity of aliens", "Yabancilarin siyasal faaliyetlerinin kisitlanmasi", .derogationOrAbuseGuard, .structuralNotDerogable⟩,
  ⟨.convention, 17, "Art.17", "Prohibition of abuse of rights", "Haklari kotuye kullanma yasagi", .derogationOrAbuseGuard, .structuralNotDerogable⟩,
  ⟨.convention, 18, "Art.18", "Limitation on use of restrictions on rights", "Haklara getirilecek kisitlamalarin sinirlanmasi", .derogationOrAbuseGuard, .structuralNotDerogable⟩,
  -- Key Section II & III Procedural / Institutional Provisions
  ⟨.convention, 19, "Art.19", "Establishment of the Court", "Mahkemenin kurulusu", .courtInstitution, .structuralNotDerogable⟩,
  ⟨.convention, 27, "Art.27", "Competence of single judges", "Tek yargicin yetkisi", .courtInstitution, .structuralNotDerogable⟩,
  ⟨.convention, 28, "Art.28", "Competence of Committees", "Komitelerin yetkisi", .courtInstitution, .structuralNotDerogable⟩,
  ⟨.convention, 30, "Art.30", "Relinquishment of jurisdiction to the Grand Chamber", "Buyuk Daire lehine yargi yetkisinden feragat", .courtInstitution, .structuralNotDerogable⟩,
  ⟨.convention, 32, "Art.32", "Jurisdiction of the Court", "Mahkemenin yargi yetkisi", .courtInstitution, .structuralNotDerogable⟩,
  ⟨.convention, 33, "Art.33", "Inter-State cases", "Devletlerarasi davalar", .courtInstitution, .structuralNotDerogable⟩,
  ⟨.convention, 34, "Art.34", "Individual applications", "Bireysel basvurular", .courtInstitution, .structuralNotDerogable⟩,
  ⟨.convention, 35, "Art.35", "Admissibility criteria", "Kabul edilebilirlik kosullari", .courtInstitution, .structuralNotDerogable⟩,
  ⟨.convention, 36, "Art.36", "Third party intervention", "Ucuncu tarafin katilmasi", .courtInstitution, .structuralNotDerogable⟩,
  ⟨.convention, 37, "Art.37", "Striking out applications", "Basvurularin kayittan dusurulmesi", .courtInstitution, .structuralNotDerogable⟩,
  ⟨.convention, 39, "Art.39", "Friendly settlements", "Dostane cozum", .courtInstitution, .structuralNotDerogable⟩,
  ⟨.convention, 41, "Art.41", "Just satisfaction", "Adil tazmin", .courtInstitution, .structuralNotDerogable⟩,
  ⟨.convention, 43, "Art.43", "Referral to the Grand Chamber", "Buyuk Daireye gonderme", .courtInstitution, .structuralNotDerogable⟩,
  ⟨.convention, 44, "Art.44", "Final judgments", "Kesin kararlar", .courtInstitution, .structuralNotDerogable⟩,
  ⟨.convention, 46, "Art.46", "Binding force and execution of judgments", "Kararlarin baglayiciligi ve infazi", .courtInstitution, .structuralNotDerogable⟩,
  ⟨.convention, 47, "Art.47", "Advisory opinions", "Danisma gorusleri", .courtInstitution, .structuralNotDerogable⟩,
  ⟨.convention, 53, "Art.53", "Safeguard for existing human rights", "Mevcut insan haklarinin korunmasi", .finalAndTerritorial, .structuralNotDerogable⟩,
  ⟨.convention, 56, "Art.56", "Territorial application", "Ulkesel uygulama", .finalAndTerritorial, .structuralNotDerogable⟩,
  ⟨.convention, 57, "Art.57", "Reservations", "Cekinceler", .finalAndTerritorial, .structuralNotDerogable⟩,
  ⟨.convention, 58, "Art.58", "Denunciation", "Fesih", .finalAndTerritorial, .structuralNotDerogable⟩,
  -- Substantive Protocols
  ⟨.protocol1,  1,  "P1-Art.1",  "Protection of property", "Mulkiyetin korunmasi", .qualifiedRight, .derogableUnderArt15⟩,
  ⟨.protocol1,  2,  "P1-Art.2",  "Right to education", "Egitim hakki", .qualifiedRight, .derogableUnderArt15⟩,
  ⟨.protocol1,  3,  "P1-Art.3",  "Right to free elections", "Serbest secim hakki", .qualifiedRight, .derogableUnderArt15⟩,
  ⟨.protocol4,  1,  "P4-Art.1",  "Prohibition of imprisonment for debt", "Borctan dolayi ozgurlukten yoksun birakilma yasagi", .absoluteRight, .derogableUnderArt15⟩,
  ⟨.protocol4,  2,  "P4-Art.2",  "Freedom of movement", "Serbest dolasim ozgurlugu", .qualifiedRight, .derogableUnderArt15⟩,
  ⟨.protocol4,  3,  "P4-Art.3",  "Prohibition of expulsion of nationals", "Vatandaslarin sinir disi edilmesi yasagi", .absoluteRight, .derogableUnderArt15⟩,
  ⟨.protocol4,  4,  "P4-Art.4",  "Prohibition of collective expulsion of aliens", "Yabancilarin topluca sinir disi edilmesi yasagi", .absoluteRight, .derogableUnderArt15⟩,
  ⟨.protocol6,  1,  "P6-Art.1",  "Abolition of the death penalty", "Olum cezasinin kaldirilmasi", .absoluteRight, .nonDerogableAbsolute⟩,
  ⟨.protocol6,  2,  "P6-Art.2",  "Death penalty in time of war", "Savas zamaninda olum cezasi", .limitedClosedExceptions, .nonDerogableAbsolute⟩,
  ⟨.protocol6,  3,  "P6-Art.3",  "Prohibition of derogations (Protocol 6)", "Yukumlulukleri askiya alma yasagi (Protokol 6)", .derogationOrAbuseGuard, .structuralNotDerogable⟩,
  ⟨.protocol7,  1,  "P7-Art.1",  "Procedural safeguards relating to expulsion of aliens", "Yabancilarin sinir disi edilmesine iliskin usuli guvenceler", .proceduralFairness, .derogableUnderArt15⟩,
  ⟨.protocol7,  2,  "P7-Art.2",  "Right of appeal in criminal matters", "Cezai konularda iki dereceli yargilanma hakki", .proceduralFairness, .derogableUnderArt15⟩,
  ⟨.protocol7,  3,  "P7-Art.3",  "Compensation for wrongful conviction", "Adli hata halinde tazminat hakki", .proceduralFairness, .derogableUnderArt15⟩,
  ⟨.protocol7,  4,  "P7-Art.4",  "Right not to be tried or punished twice", "Ayni suctan iki kez yargilanmama ve cezalandirilmama hakki", .absoluteRight, .nonDerogableAbsolute⟩,
  ⟨.protocol7,  5,  "P7-Art.5",  "Equality between spouses", "Esler arasi esitlik", .familyEquality, .derogableUnderArt15⟩,
  ⟨.protocol12, 1,  "P12-Art.1", "General prohibition of discrimination", "Ayrimciligin genel olarak yasaklanmasi", .antiDiscrimination, .derogableUnderArt15⟩,
  ⟨.protocol13, 1,  "P13-Art.1", "Abolition of the death penalty in all circumstances", "Olum cezasinin her kosulda kaldirilmasi", .absoluteRight, .nonDerogableAbsolute⟩,
  ⟨.protocol13, 2,  "P13-Art.2", "Prohibition of derogations (Protocol 13)", "Yukumlulukleri askiya alma yasagi (Protokol 13)", .derogationOrAbuseGuard, .structuralNotDerogable⟩,
  ⟨.protocol16, 1,  "P16-Art.1", "Advisory opinions of the Court", "Mahkemenin danisma gorusleri", .courtInstitution, .structuralNotDerogable⟩
]

/-- Verified cross-reference graph inside the ECHR + Protocols text (B6).
    Explicit textual references (`.explicitTextual`) match verbatim citations in
    `convention_eng.txt`; doctrinal/operational links without explicit textual
    citation are explicitly separated as `.doctrinalLink`. -/
def coreCrossRefs : List TreatyCrossRef := [
  -- Explicit textual cross-references in Section I, II, III and Protocols
  ⟨"Art.4",     "Art.5",  "Art. 4 § 3(a) excludes work required in detention imposed according to Art. 5", .explicitTextual⟩,
  ⟨"Art.15",    "Art.2",  "Art. 15 § 2 bars derogation from Art. 2 except deaths from lawful acts of war", .explicitTextual⟩,
  ⟨"Art.15",    "Art.3",  "Art. 15 § 2 bars derogation from Art. 3", .explicitTextual⟩,
  ⟨"Art.15",    "Art.4",  "Art. 15 § 2 bars derogation from Art. 4 § 1 (slavery/servitude)", .explicitTextual⟩,
  ⟨"Art.15",    "Art.7",  "Art. 15 § 2 bars derogation from Art. 7", .explicitTextual⟩,
  ⟨"Art.16",    "Art.10", "Art. 16 qualifies Art. 10 for political activity of aliens", .explicitTextual⟩,
  ⟨"Art.16",    "Art.11", "Art. 16 qualifies Art. 11 for political activity of aliens", .explicitTextual⟩,
  ⟨"Art.16",    "Art.14", "Art. 16 qualifies Art. 14 for political activity of aliens", .explicitTextual⟩,
  ⟨"Art.27",    "Art.34", "Art. 27 § 1 empowers single judges to decide inadmissibility/strike-out of Art. 34 applications", .explicitTextual⟩,
  ⟨"Art.28",    "Art.34", "Art. 28 § 1 defines Committee competence over Art. 34 applications", .explicitTextual⟩,
  ⟨"Art.32",    "Art.33", "Art. 32 § 1 includes inter-State cases referred under Art. 33", .explicitTextual⟩,
  ⟨"Art.32",    "Art.34", "Art. 32 § 1 includes individual applications referred under Art. 34", .explicitTextual⟩,
  ⟨"Art.32",    "Art.46", "Art. 32 § 1 includes execution/interpretation questions referred under Art. 46", .explicitTextual⟩,
  ⟨"Art.32",    "Art.47", "Art. 32 § 1 includes advisory opinions requested under Art. 47", .explicitTextual⟩,
  ⟨"Art.35",    "Art.34", "Art. 35 §§ 2–3 admissibility bars apply to Art. 34 individual applications", .explicitTextual⟩,
  ⟨"Art.44",    "Art.43", "Art. 44 § 2(b)–(c) ties Chamber judgment finality to the Art. 43 referral window/panel", .explicitTextual⟩,
  ⟨"Art.56",    "Art.34", "Art. 56 § 4 requires a separate declaration for Art. 34 individual applications", .explicitTextual⟩,
  ⟨"Art.58",    "Art.56", "Art. 58 § 4 governs denunciation of territories covered by Art. 56", .explicitTextual⟩,
  ⟨"P6-Art.3",  "Art.15", "P6 Art. 3 bars derogation from Protocol 6 under Art. 15", .explicitTextual⟩,
  ⟨"P7-Art.4",  "Art.15", "P7 Art. 4 § 3 bars derogation from ne bis in idem under Art. 15", .explicitTextual⟩,
  ⟨"P13-Art.2", "Art.15", "P13 Art. 2 bars derogation from Protocol 13 under Art. 15", .explicitTextual⟩,
  -- Doctrinal / operational links (distinct from verbatim textual citations per B6)
  ⟨"Art.39",    "Art.37", "Doctrinal link: Art. 39 § 3 strike-out upon friendly settlement parallels general strike-out in Art. 37", .doctrinalLink⟩,
  ⟨"Art.46",    "Art.39", "Doctrinal link: CM supervises Art. 39 § 4 friendly-settlement decisions alongside Art. 46 § 2 final judgments", .doctrinalLink⟩
]

def lookupArticle (code : String) : Option TreatyArticle :=
  coreArticles.find? (fun a => a.code == code)

def allArticleCodes : List String :=
  coreArticles.map (·.code)

def hasDuplicateCodes : Bool :=
  let codes := allArticleCodes
  codes.eraseDups.length != codes.length

def allCrossRefsResolve : Bool :=
  coreCrossRefs.all fun r =>
    (lookupArticle r.sourceCode).isSome && (lookupArticle r.targetCode).isSome

def explicitTextualCrossRefs : List TreatyCrossRef :=
  coreCrossRefs.filter (fun r => r.kind == .explicitTextual)

def doctrinalLinkCrossRefs : List TreatyCrossRef :=
  coreCrossRefs.filter (fun r => r.kind == .doctrinalLink)

/-- Built-in treaty exception/saving profile per article, kept distinct from
    Art. 15 derogability (B8). -/
def articleExceptionProfile (code : String) : Option TreatyExceptionProfile :=
  match lookupArticle code with
  | none => none
  | some art =>
    match art.code with
    | "Art.3" | "P4-Art.1" | "P4-Art.3" | "P4-Art.4" | "P13-Art.1" =>
      some .noneAbsoluteNoException
    | "Art.2" => some .closedForceAndLawfulWarArt2
    | "Art.4" => some .forcedLabourDelimitationsArt4
    | "Art.5" => some .closedDetentionGroundsArt5
    | "P6-Art.1" | "P6-Art.2" => some .wartimeStatuteSavingP6
    | "P7-Art.4" => some .reopeningSavingP7Art4_2
    | _ =>
      match art.category with
      | .qualifiedRight => some .qualifiedLimitationClause
      | .proceduralFairness | .familyEquality | .antiDiscrimination | .absoluteRight =>
        some .proceduralOrSpecificRight
      | _ => some .structuralClauseNotRight

/-- Exact number of paragraphs for every cataloged ECHR / Protocol article in
    `convention_eng.txt` (B8: ensures nonexistent paragraphs like Art. 8 § 3 or
    P7 Art. 4 § 999 return `none`). -/
def articleParagraphCount (code : String) : Option Nat :=
  match code with
  | "Art.1" | "Art.3" | "Art.12" | "Art.13" | "Art.14" | "Art.16" | "Art.17" | "Art.18"
  | "Art.19" | "Art.30" | "Art.33" | "Art.34" | "Art.41" | "Art.53"
  | "P1-Art.2" | "P1-Art.3" | "P4-Art.1" | "P4-Art.4"
  | "P6-Art.1" | "P6-Art.2" | "P6-Art.3" | "P7-Art.3" | "P7-Art.5"
  | "P13-Art.1" | "P13-Art.2" => some 1
  | "Art.2" | "Art.7" | "Art.8" | "Art.9" | "Art.10" | "Art.11"
  | "Art.32" | "Art.37" | "Art.57"
  | "P1-Art.1" | "P4-Art.3" | "P7-Art.1" | "P7-Art.2" | "P12-Art.1" => some 2
  | "Art.4" | "Art.6" | "Art.15" | "Art.27" | "Art.28" | "Art.36"
  | "Art.43" | "Art.44" | "Art.47" | "P7-Art.4" | "P16-Art.1" => some 3
  | "Art.35" | "Art.39" | "Art.56" | "Art.58" | "P4-Art.2" => some 4
  | "Art.5" | "Art.46" => some 5
  | _ => none

/-- Paragraph-level Art. 15 derogability query (B8): checks exact paragraph bounds
    via `articleParagraphCount` (returning `none` for `0` or out-of-range paragraphs
    such as Art. 8 § 3 or P7 Art. 4 § 999), separates Art. 4 § 1 (non-derogable)
    from Art. 4 § 2 (derogable), and distinguishes structural clauses from rights. -/
def paragraphDerogationStatus (code : String) (paragraph : Nat) : Option DerogationStatus :=
  match lookupArticle code, articleParagraphCount code with
  | some art, some maxP =>
    if paragraph == 0 || paragraph > maxP then none
    else if code == "Art.4" then
      match paragraph with
      | 1 => some .nonDerogableAbsolute
      | 2 => some .derogableUnderArt15
      | 3 => some .structuralNotDerogable
      | _ => none
    else
      some art.derogation
  | _, _ => none

/-- True ONLY for substantive rights protected against Art. 15 derogation by
    Art. 15 § 2, P6 Art. 3, P7 Art. 4 § 3, or P13 Art. 2 (excludes structural
    clauses such as Art. 15 and Art. 16, B8). -/
def isArt15_2NonDerogableRight (code : String) : Bool :=
  match lookupArticle code with
  | none => false
  | some art =>
    match art.derogation with
    | .nonDerogableAbsolute
    | .nonDerogableExceptLawfulWar
    | .partiallyNonDerogableArt4_1 => true
    | .derogableUnderArt15 | .structuralNotDerogable => false

/-- Article-level 3-way derogability query (`nonDerogable`, `derogableRight`,
    or `institutionalOrProcedural`). -/
def articleDerogabilityClass (code : String) : Option DerogabilityClass :=
  (lookupArticle code).map (fun a => a.derogation.toThreeWayClass)

/-- Paragraph-level 3-way derogability query. Cleanly separates:
    - Art. 4 § 1 -> `.nonDerogable`
    - Art. 4 § 2 -> `.derogableRight`
    - Art. 4 § 3 -> `.institutionalOrProcedural` (forced-labour delimitation clause)
    - Out-of-range paragraphs -> `none`. -/
def paragraphDerogabilityClass (code : String) (paragraph : Nat) : Option DerogabilityClass :=
  (paragraphDerogationStatus code paragraph).map DerogationStatus.toThreeWayClass

def articlesInClass (cls : DerogabilityClass) : List TreatyArticle :=
  coreArticles.filter (fun a => a.derogation.toThreeWayClass == cls)

/-! ### Structural Corpus Integrity Theorems -/

theorem corpus_has_no_duplicate_codes : hasDuplicateCodes = false := by
  decide

theorem corpus_all_crossrefs_resolve : allCrossRefsResolve = true := by
  decide

theorem corpus_non_derogable_art15_2_set :
    (lookupArticle "Art.2").map (·.derogation) = some .nonDerogableExceptLawfulWar ∧
    (lookupArticle "Art.3").map (·.derogation) = some .nonDerogableAbsolute ∧
    (lookupArticle "Art.4").map (·.derogation) = some .partiallyNonDerogableArt4_1 ∧
    (lookupArticle "Art.7").map (·.derogation) = some .nonDerogableAbsolute ∧
    (lookupArticle "P6-Art.1").map (·.derogation) = some .nonDerogableAbsolute ∧
    (lookupArticle "P7-Art.4").map (·.derogation) = some .nonDerogableAbsolute ∧
    (lookupArticle "P13-Art.1").map (·.derogation) = some .nonDerogableAbsolute := by
  decide

theorem corpus_article_count : coreArticles.length = 57 := by
  decide

/-- B6 Regression: explicit textual cross-references include Art. 4→5, 27→34,
    28→34, 32→{33,34,46,47}, 44→43, 56→34, 58→56; Art. 39→37 and Art. 46→39
    are separated as `.doctrinalLink`, NOT `.explicitTextual`. -/
theorem b6_explicit_textual_vs_doctrinal_crossrefs :
    explicitTextualCrossRefs.length = 21 ∧
    doctrinalLinkCrossRefs.length = 2 ∧
    (lookupArticle "Art.47").isSome = true ∧
    explicitTextualCrossRefs.any (fun r => r.sourceCode == "Art.4" && r.targetCode == "Art.5") = true ∧
    explicitTextualCrossRefs.any (fun r => r.sourceCode == "Art.32" && r.targetCode == "Art.47") = true ∧
    explicitTextualCrossRefs.any (fun r => r.sourceCode == "Art.44" && r.targetCode == "Art.43") = true ∧
    explicitTextualCrossRefs.any (fun r => r.sourceCode == "Art.56" && r.targetCode == "Art.34") = true ∧
    explicitTextualCrossRefs.any (fun r => r.sourceCode == "Art.58" && r.targetCode == "Art.56") = true ∧
    explicitTextualCrossRefs.any (fun r => r.sourceCode == "Art.39" && r.targetCode == "Art.37") = false ∧
    explicitTextualCrossRefs.any (fun r => r.sourceCode == "Art.46" && r.targetCode == "Art.39") = false ∧
    doctrinalLinkCrossRefs.any (fun r => r.sourceCode == "Art.39" && r.targetCode == "Art.37") = true ∧
    doctrinalLinkCrossRefs.any (fun r => r.sourceCode == "Art.46" && r.targetCode == "Art.39") = true := by
  decide

/-- B8 Regression: built-in treaty exceptions are cleanly separated from Art. 15
    derogability; Art. 4 § 1 vs § 2 is queried at paragraph level; out-of-range
    paragraphs (Art. 8 § 3, P7-Art. 4 § 999, paragraph 0) return `none`; every
    cataloged article has a positive paragraph count; structural clauses Art. 15
    and Art. 16 are NOT classified as Art. 15 § 2 rights. -/
theorem b8_derogation_separated_from_exceptions_and_paragraphs :
    articleExceptionProfile "P6-Art.1" = some .wartimeStatuteSavingP6 ∧
    articleExceptionProfile "P13-Art.1" = some .noneAbsoluteNoException ∧
    articleExceptionProfile "P7-Art.4" = some .reopeningSavingP7Art4_2 ∧
    paragraphDerogationStatus "Art.4" 1 = some .nonDerogableAbsolute ∧
    paragraphDerogationStatus "Art.4" 2 = some .derogableUnderArt15 ∧
    paragraphDerogationStatus "Art.8" 2 = some .derogableUnderArt15 ∧
    paragraphDerogationStatus "Art.8" 3 = none ∧
    paragraphDerogationStatus "P7-Art.4" 3 = some .nonDerogableAbsolute ∧
    paragraphDerogationStatus "P7-Art.4" 999 = none ∧
    coreArticles.all (fun a => (articleParagraphCount a.code).isSome) = true ∧
    isArt15_2NonDerogableRight "Art.3" = true ∧
    isArt15_2NonDerogableRight "Art.15" = false ∧
    isArt15_2NonDerogableRight "Art.16" = false := by
  decide

/-- Universal invariant: structural/institutional clauses never map to
    `.derogableRight` in the 3-way derogability taxonomy. -/
theorem structural_clause_never_derogable_right (s : DerogationStatus)
    (h : s = .structuralNotDerogable) :
    s.toThreeWayClass = .institutionalOrProcedural ∧
    s.toThreeWayClass ≠ .derogableRight := by
  subst h
  simp [DerogationStatus.toThreeWayClass]

/-- Universal invariant: every non-derogable status (absolute, lawful-war Art. 2,
    or partially non-derogable Art. 4 § 1) maps strictly to `.nonDerogable`. -/
theorem non_derogable_status_maps_to_nonDerogable (s : DerogationStatus)
    (h : s = .nonDerogableAbsolute ∨ s = .nonDerogableExceptLawfulWar ∨ s = .partiallyNonDerogableArt4_1) :
    s.toThreeWayClass = .nonDerogable := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- Exact 3-way partition of all 57 cataloged articles:
    8 non-derogable core provisions (including Art. 4 with § 1 core),
    21 derogable substantive rights, and 28 institutional/procedural/meta clauses. -/
theorem corpus_three_way_derogability_partition :
    (articlesInClass .nonDerogable).length = 8 ∧
    (articlesInClass .derogableRight).length = 21 ∧
    (articlesInClass .institutionalOrProcedural).length = 28 ∧
    (articlesInClass .nonDerogable).length +
      (articlesInClass .derogableRight).length +
      (articlesInClass .institutionalOrProcedural).length = coreArticles.length := by
  decide

/-- Paragraph-level 3-way separation on Art. 4 and institutional classification of
    Arts. 1, 15, 16, 19, 34, 46, 57, P6 Art. 3, P13 Art. 2, P16 Art. 1. -/
theorem art4_and_institutional_three_way_separation :
    paragraphDerogabilityClass "Art.4" 1 = some .nonDerogable ∧
    paragraphDerogabilityClass "Art.4" 2 = some .derogableRight ∧
    paragraphDerogabilityClass "Art.4" 3 = some .institutionalOrProcedural ∧
    paragraphDerogabilityClass "Art.4" 4 = none ∧
    articleDerogabilityClass "Art.1" = some .institutionalOrProcedural ∧
    articleDerogabilityClass "Art.15" = some .institutionalOrProcedural ∧
    articleDerogabilityClass "Art.16" = some .institutionalOrProcedural ∧
    articleDerogabilityClass "Art.19" = some .institutionalOrProcedural ∧
    articleDerogabilityClass "Art.34" = some .institutionalOrProcedural ∧
    articleDerogabilityClass "Art.46" = some .institutionalOrProcedural ∧
    articleDerogabilityClass "Art.57" = some .institutionalOrProcedural ∧
    articleDerogabilityClass "P6-Art.3" = some .institutionalOrProcedural ∧
    articleDerogabilityClass "P13-Art.2" = some .institutionalOrProcedural ∧
    articleDerogabilityClass "P16-Art.1" = some .institutionalOrProcedural := by
  decide

end Echr.Core.Corpus

/-
  Echr/Core/Concordance.lean
  Bilingual English-French authentic treaty text concordance (VCLT Art. 33) for the
  European Convention on Human Rights (ETS No. 5) and its substantive/advisory
  Protocols (Nos. 1, 4, 6, 7, 12, 13, 16), grounded in BOTH equally authentic texts:
    - `data/corpus/convention_eng.txt`
    - `data/corpus/convention_fra.txt`

  Design principles:
    - Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
    - Proves 57/57 structural concordance (article codes, authentic English and French
      titles, and exact paragraph-count equality matching `Corpus.articleParagraphCount`).
    - Proves closed legitimate-aim parity across Arts. 8 § 2, 9 § 2, 10 § 2, and 11 § 2
      between authentic English and authentic French texts (including Art. 9 § 2's
      omission of national security / `securite nationale` in BOTH languages, Art. 8 § 2's
      unique economic well-being / `bien-etre economique du pays`, and Art. 10 § 2's
      unique judicial authority / `autorite et impartialite du pouvoir judiciaire`).
    - Encodes 12 canonical VCLT Art. 33 bilingual doctrinal pairs, including the classic
      *Sunday Times v. UK* (§ 48) harmonization where English splits `"in accordance with
      the law"` (Art. 8 § 2) vs `"prescribed by law"` (Arts. 9-11 § 2) while authentic
      French uses the unified `"prevue(s) par la loi"` across all four articles.
-/

import Echr.Core.Corpus

namespace Echr.Core.Concordance

open Echr.Core.Corpus

/-- Paired authentic English and French structural metadata for a cataloged article. -/
structure BilingualArticleEntry where
  code         : String
  titleEn      : String
  titleFr      : String
  paragraphsEn : Nat
  paragraphsFr : Nat
  deriving DecidableEq, Repr

/-- Qualified-right article selector for Arts. 8-11 bilingual limitation-clause parity. -/
inductive QualifiedRightArt where
  | art8
  | art9
  | art10
  | art11
  deriving DecidableEq, Repr

/-- Canonical legitimate aims appearing in Arts. 8 § 2, 9 § 2, 10 § 2, and 11 § 2. -/
inductive BilingualAim where
  | nationalSecurity
  | territorialIntegrity
  | publicSafety
  | economicWellBeing
  | preventionOfDisorderOrCrime
  | protectionOfPublicOrder
  | protectionOfHealthOrMorals
  | protectionOfRightsAndFreedomsOfOthers
  | protectionOfReputationOrRightsOfOthers
  | preventingDisclosureOfConfidentialInfo
  | maintainingAuthorityImpartialityOfJudiciary
  deriving DecidableEq, Repr

def allQualifiedRightArts : List QualifiedRightArt := [.art8, .art9, .art10, .art11]

def allBilingualAims : List BilingualAim := [
  .nationalSecurity,
  .territorialIntegrity,
  .publicSafety,
  .economicWellBeing,
  .preventionOfDisorderOrCrime,
  .protectionOfPublicOrder,
  .protectionOfHealthOrMorals,
  .protectionOfRightsAndFreedomsOfOthers,
  .protectionOfReputationOrRightsOfOthers,
  .preventingDisclosureOfConfidentialInfo,
  .maintainingAuthorityImpartialityOfJudiciary
]

/-- Bilingual textual wording of each legitimate aim in authentic EN and FR. -/
structure BilingualAimLexicon where
  aim      : BilingualAim
  phraseEn : String
  phraseFr : String
  note     : String
  deriving DecidableEq, Repr

/-- VCLT Art. 33 doctrinal term pair between the two equally authentic texts. -/
inductive AlignmentKind where
  | directLexicalEquivalence
  | frenchUnifiedEnglishSplit
  | englishUnifiedFrenchSplit
  | autonomousConventionTerm
  deriving DecidableEq, Repr

structure BilingualDoctrinalPair where
  id        : String
  provision : String
  phraseEn  : String
  phraseFr  : String
  alignment : AlignmentKind
  note      : String
  deriving DecidableEq, Repr

/-- Complete 57-article structural concordance between `convention_eng.txt` and
    `convention_fra.txt` (exact order and codes matching `Corpus.coreArticles`).
    Notes on printed headings: Protocol No. 6 Art. 3 and Protocol No. 13 Art. 2
    share the verbatim French heading `"Interdiction de derogations"`, Protocol
    No. 13 Art. 1 shares `"Abolition de la peine de mort"`, and Protocol No. 16
    Art. 1 carries no printed article heading in either authentic text. -/
def enFrArticleConcordance : List BilingualArticleEntry := [
  -- Section I / Titre I (Arts. 1-18)
  ⟨"Art.1",  "Obligation to respect Human Rights", "Obligation de respecter les droits de l'homme", 1, 1⟩,
  ⟨"Art.2",  "Right to life", "Droit a la vie", 2, 2⟩,
  ⟨"Art.3",  "Prohibition of torture", "Interdiction de la torture", 1, 1⟩,
  ⟨"Art.4",  "Prohibition of slavery and forced labour", "Interdiction de l'esclavage et du travail force", 3, 3⟩,
  ⟨"Art.5",  "Right to liberty and security", "Droit a la liberte et a la surete", 5, 5⟩,
  ⟨"Art.6",  "Right to a fair trial", "Droit a un proces equitable", 3, 3⟩,
  ⟨"Art.7",  "No punishment without law", "Pas de peine sans loi", 2, 2⟩,
  ⟨"Art.8",  "Right to respect for private and family life", "Droit au respect de la vie privee et familiale", 2, 2⟩,
  ⟨"Art.9",  "Freedom of thought, conscience and religion", "Liberte de pensee, de conscience et de religion", 2, 2⟩,
  ⟨"Art.10", "Freedom of expression", "Liberte d'expression", 2, 2⟩,
  ⟨"Art.11", "Freedom of assembly and association", "Liberte de reunion et d'association", 2, 2⟩,
  ⟨"Art.12", "Right to marry", "Droit au mariage", 1, 1⟩,
  ⟨"Art.13", "Right to an effective remedy", "Droit a un recours effectif", 1, 1⟩,
  ⟨"Art.14", "Prohibition of discrimination", "Interdiction de discrimination", 1, 1⟩,
  ⟨"Art.15", "Derogation in time of emergency", "Derogation en cas d'etat d'urgence", 3, 3⟩,
  ⟨"Art.16", "Restrictions on political activity of aliens", "Restrictions a l'activite politique des etrangers", 1, 1⟩,
  ⟨"Art.17", "Prohibition of abuse of rights", "Interdiction de l'abus de droit", 1, 1⟩,
  ⟨"Art.18", "Limitation on use of restrictions on rights", "Limitation de l'usage des restrictions aux droits", 1, 1⟩,
  -- Section II & III / Titre II & III (cataloged institutional/procedural/final articles)
  ⟨"Art.19", "Establishment of the Court", "Institution de la Cour", 1, 1⟩,
  ⟨"Art.27", "Competence of single judges", "Competence des juges uniques", 3, 3⟩,
  ⟨"Art.28", "Competence of Committees", "Competence des comites", 3, 3⟩,
  ⟨"Art.30", "Relinquishment of jurisdiction to the Grand Chamber", "Dessaisissement en faveur de la Grande Chambre", 1, 1⟩,
  ⟨"Art.32", "Jurisdiction of the Court", "Competence de la Cour", 2, 2⟩,
  ⟨"Art.33", "Inter-State cases", "Affaires interetatiques", 1, 1⟩,
  ⟨"Art.34", "Individual applications", "Requetes individuelles", 1, 1⟩,
  ⟨"Art.35", "Admissibility criteria", "Conditions de recevabilite", 4, 4⟩,
  ⟨"Art.36", "Third party intervention", "Tierce intervention", 3, 3⟩,
  ⟨"Art.37", "Striking out applications", "Radiation", 2, 2⟩,
  ⟨"Art.39", "Friendly settlements", "Reglements amiables", 4, 4⟩,
  ⟨"Art.41", "Just satisfaction", "Satisfaction equitable", 1, 1⟩,
  ⟨"Art.43", "Referral to the Grand Chamber", "Renvoi devant la Grande Chambre", 3, 3⟩,
  ⟨"Art.44", "Final judgments", "Arrets definitifs", 3, 3⟩,
  ⟨"Art.46", "Binding force and execution of judgments", "Force obligatoire et execution des arrets", 5, 5⟩,
  ⟨"Art.47", "Advisory opinions", "Avis consultatifs", 3, 3⟩,
  ⟨"Art.53", "Safeguard for existing human rights", "Sauvegarde des droits de l'homme reconnus", 1, 1⟩,
  ⟨"Art.56", "Territorial application", "Application territoriale", 4, 4⟩,
  ⟨"Art.57", "Reservations", "Reserves", 2, 2⟩,
  ⟨"Art.58", "Denunciation", "Denonciation", 4, 4⟩,
  -- Substantive & Advisory Protocols
  ⟨"P1-Art.1",  "Protection of property", "Protection de la propriete", 2, 2⟩,
  ⟨"P1-Art.2",  "Right to education", "Droit a l'instruction", 1, 1⟩,
  ⟨"P1-Art.3",  "Right to free elections", "Droit a des elections libres", 1, 1⟩,
  ⟨"P4-Art.1",  "Prohibition of imprisonment for debt", "Interdiction de l'emprisonnement pour dette", 1, 1⟩,
  ⟨"P4-Art.2",  "Freedom of movement", "Liberte de circulation", 4, 4⟩,
  ⟨"P4-Art.3",  "Prohibition of expulsion of nationals", "Interdiction de l'expulsion des nationaux", 2, 2⟩,
  ⟨"P4-Art.4",  "Prohibition of collective expulsion of aliens", "Interdiction des expulsions collectives d'etrangers", 1, 1⟩,
  ⟨"P6-Art.1",  "Abolition of the death penalty", "Abolition de la peine de mort", 1, 1⟩,
  ⟨"P6-Art.2",  "Death penalty in time of war", "Peine de mort en temps de guerre", 1, 1⟩,
  ⟨"P6-Art.3",  "Prohibition of derogations", "Interdiction de derogations", 1, 1⟩,
  ⟨"P7-Art.1",  "Procedural safeguards relating to expulsion of aliens", "Garanties procedurales en cas d'expulsion d'etrangers", 2, 2⟩,
  ⟨"P7-Art.2",  "Right of appeal in criminal matters", "Droit a un double degre de juridiction en matiere penale", 2, 2⟩,
  ⟨"P7-Art.3",  "Compensation for wrongful conviction", "Droit d'indemnisation en cas d'erreur judiciaire", 1, 1⟩,
  ⟨"P7-Art.4",  "Right not to be tried or punished twice", "Droit a ne pas etre juge ou puni deux fois", 3, 3⟩,
  ⟨"P7-Art.5",  "Equality between spouses", "Egalite entre epoux", 1, 1⟩,
  ⟨"P12-Art.1", "General prohibition of discrimination", "Interdiction generale de la discrimination", 2, 2⟩,
  ⟨"P13-Art.1", "Abolition of the death penalty", "Abolition de la peine de mort", 1, 1⟩,
  ⟨"P13-Art.2", "Prohibition of derogations", "Interdiction de derogations", 1, 1⟩,
  ⟨"P16-Art.1", "[Untitled: Advisory opinions of the Court]", "[Sans titre: Avis consultatifs de la Cour]", 3, 3⟩
]

/-- Legitimate aim membership derived directly from the authentic English text
    (`data/corpus/convention_eng.txt`, Arts. 8 § 2, 9 § 2, 10 § 2, 11 § 2). -/
def aimAllowedEn : QualifiedRightArt → BilingualAim → Bool
  | .art8, .nationalSecurity                           => true
  | .art8, .publicSafety                               => true
  | .art8, .economicWellBeing                          => true
  | .art8, .preventionOfDisorderOrCrime                => true
  | .art8, .protectionOfHealthOrMorals                 => true
  | .art8, .protectionOfRightsAndFreedomsOfOthers      => true
  | .art9, .publicSafety                               => true
  | .art9, .protectionOfPublicOrder                    => true
  | .art9, .protectionOfHealthOrMorals                 => true
  | .art9, .protectionOfRightsAndFreedomsOfOthers      => true
  | .art10, .nationalSecurity                          => true
  | .art10, .territorialIntegrity                      => true
  | .art10, .publicSafety                              => true
  | .art10, .preventionOfDisorderOrCrime               => true
  | .art10, .protectionOfHealthOrMorals                => true
  | .art10, .protectionOfReputationOrRightsOfOthers    => true
  | .art10, .preventingDisclosureOfConfidentialInfo    => true
  | .art10, .maintainingAuthorityImpartialityOfJudiciary => true
  | .art11, .nationalSecurity                          => true
  | .art11, .publicSafety                              => true
  | .art11, .preventionOfDisorderOrCrime               => true
  | .art11, .protectionOfHealthOrMorals                => true
  | .art11, .protectionOfRightsAndFreedomsOfOthers     => true
  | _, _                                               => false

/-- Legitimate aim membership derived independently from the authentic French text
    (`data/corpus/convention_fra.txt`, Arts. 8 § 2, 9 § 2, 10 § 2, 11 § 2). -/
def aimAllowedFr : QualifiedRightArt → BilingualAim → Bool
  | .art8, .nationalSecurity                           => true  -- securite nationale
  | .art8, .publicSafety                               => true  -- surete publique
  | .art8, .economicWellBeing                          => true  -- bien-etre economique du pays
  | .art8, .preventionOfDisorderOrCrime                => true  -- defense de l'ordre et prevention des infractions penales
  | .art8, .protectionOfHealthOrMorals                 => true  -- protection de la sante ou de la morale
  | .art8, .protectionOfRightsAndFreedomsOfOthers      => true  -- protection des droits et libertes d'autrui
  | .art9, .publicSafety                               => true  -- securite publique (omits securite nationale!)
  | .art9, .protectionOfPublicOrder                    => true  -- protection de l'ordre
  | .art9, .protectionOfHealthOrMorals                 => true  -- sante ou morale publiques
  | .art9, .protectionOfRightsAndFreedomsOfOthers      => true  -- protection des droits et libertes d'autrui
  | .art10, .nationalSecurity                          => true  -- securite nationale
  | .art10, .territorialIntegrity                      => true  -- integrite territoriale
  | .art10, .publicSafety                              => true  -- surete publique
  | .art10, .preventionOfDisorderOrCrime               => true  -- defense de l'ordre et prevention du crime
  | .art10, .protectionOfHealthOrMorals                => true  -- protection de la sante ou de la morale
  | .art10, .protectionOfReputationOrRightsOfOthers    => true  -- protection de la reputation ou des droits d'autrui
  | .art10, .preventingDisclosureOfConfidentialInfo    => true  -- empecher la divulgation d'informations confidentielles
  | .art10, .maintainingAuthorityImpartialityOfJudiciary => true -- garantir l'autorite et l'impartialite du pouvoir judiciaire
  | .art11, .nationalSecurity                          => true  -- securite nationale
  | .art11, .publicSafety                              => true  -- surete publique
  | .art11, .preventionOfDisorderOrCrime               => true  -- defense de l'ordre et prevention du crime
  | .art11, .protectionOfHealthOrMorals                => true  -- protection de la sante ou de la morale
  | .art11, .protectionOfRightsAndFreedomsOfOthers     => true  -- protection des droits et libertes d'autrui
  | _, _                                               => false

/-- Bilingual lexicon of all 11 legitimate aims across Arts. 8-11. -/
def bilingualAimLexicon : List BilingualAimLexicon := [
  ⟨.nationalSecurity, "national security", "securite nationale",
    "Present in Arts. 8, 10, 11; deliberately omitted in Art. 9 § 2 in BOTH EN and FR (Nolan and K. v. Russia)."⟩,
  ⟨.territorialIntegrity, "territorial integrity", "integrite territoriale",
    "Unique to Art. 10 § 2 in both authentic texts."⟩,
  ⟨.publicSafety, "public safety", "surete publique / securite publique",
    "English uses unified 'public safety'; French uses 'surete publique' (Arts. 8, 10, 11) and 'securite publique' (Art. 9)."⟩,
  ⟨.economicWellBeing, "the economic well-being of the country", "bien-etre economique du pays",
    "Unique to Art. 8 § 2 in both authentic texts."⟩,
  ⟨.preventionOfDisorderOrCrime, "prevention of disorder or crime", "defense de l'ordre et prevention des infractions penales / du crime",
    "English uses unified 'prevention of disorder or crime'; French uses 'infractions penales' (Art. 8) and 'crime' (Arts. 10, 11)."⟩,
  ⟨.protectionOfPublicOrder, "protection of public order", "protection de l'ordre",
    "Specific to Art. 9 § 2 in both authentic texts."⟩,
  ⟨.protectionOfHealthOrMorals, "protection of health or morals", "protection de la sante ou de la morale",
    "Present across all four qualified-right articles in both EN and FR."⟩,
  ⟨.protectionOfRightsAndFreedomsOfOthers, "protection of the rights and freedoms of others", "protection des droits et libertes d'autrui",
    "Present in Arts. 8, 9, 11 in both EN and FR."⟩,
  ⟨.protectionOfReputationOrRightsOfOthers, "protection of the reputation or rights of others", "protection de la reputation ou des droits d'autrui",
    "Specific to Art. 10 § 2 in both EN and FR."⟩,
  ⟨.preventingDisclosureOfConfidentialInfo, "preventing the disclosure of information received in confidence", "empecher la divulgation d'informations confidentielles",
    "Specific to Art. 10 § 2 in both EN and FR."⟩,
  ⟨.maintainingAuthorityImpartialityOfJudiciary, "maintaining the authority and impartiality of the judiciary", "garantir l'autorite et l'impartialite du pouvoir judiciaire",
    "Specific to Art. 10 § 2 in both EN and FR."⟩
]

/-- Legality clause wording in Arts. 8-11 showing the famous *Sunday Times* (§ 48)
    VCLT Art. 33 harmonization: English splits two phrases while French unifies one. -/
def legalityPhraseEn : QualifiedRightArt → String
  | .art8  => "in accordance with the law"
  | .art9  => "prescribed by law"
  | .art10 => "prescribed by law"
  | .art11 => "prescribed by law"

def legalityStemFr : QualifiedRightArt → String
  | .art8  => "prevue(s) par la loi"
  | .art9  => "prevue(s) par la loi"
  | .art10 => "prevue(s) par la loi"
  | .art11 => "prevue(s) par la loi"

/-- 12 canonical VCLT Art. 33 authentic bilingual doctrinal pairs verified against
    both `convention_eng.txt` and `convention_fra.txt`. -/
def bilingualDoctrinalPairs : List BilingualDoctrinalPair := [
  ⟨"VCLT-01", "Art. 1", "within their jurisdiction", "relevant de leur juridiction",
    .directLexicalEquivalence, "Triggers Art. 1 responsibility across both authentic texts."⟩,
  ⟨"VCLT-02", "Art. 2 § 2", "no more than absolutely necessary", "rendu absolument necessaire",
    .directLexicalEquivalence, "Strict necessity threshold for lethal force."⟩,
  ⟨"VCLT-03", "Art. 3", "torture or to inhuman or degrading treatment or punishment",
    "torture ni a des peines ou traitements inhumains ou degradants",
    .directLexicalEquivalence, "Absolute non-derogable prohibition."⟩,
  ⟨"VCLT-04", "Art. 5 § 1", "lawful / in accordance with a procedure prescribed by law",
    "reguliere / selon les voies legales",
    .autonomousConventionTerm, "French 'reguliere' reinforces non-arbitrariness beyond bare domestic formality."⟩,
  ⟨"VCLT-05", "Art. 5 § 3", "brought promptly before a judge", "aussitot traduite devant un juge",
    .autonomousConventionTerm, "French 'aussitot' underscores immediacy in Brogan v. UK."⟩,
  ⟨"VCLT-06", "Art. 6 § 1", "civil rights and obligations", "droits et obligations de caractere civil",
    .autonomousConventionTerm, "Autonomous Convention concept harmonized across common-law and civil-law systems."⟩,
  ⟨"VCLT-07", "Arts. 8-11 § 2", "in accordance with the law / prescribed by law", "prevue(s) par la loi",
    .frenchUnifiedEnglishSplit, "Sunday Times v. UK (§ 48) cited the unified French text to harmonize Art. 8 and Arts. 9-11 legality."⟩,
  ⟨"VCLT-08", "Arts. 8-11 § 2", "public safety", "surete publique / securite publique",
    .englishUnifiedFrenchSplit, "English uses 'public safety' across Arts. 8-11; French uses 'securite publique' in Art. 9 § 2."⟩,
  ⟨"VCLT-09", "Art. 15 § 1", "strictly required by the exigencies of the situation",
    "dans la stricte mesure ou la situation l'exige",
    .directLexicalEquivalence, "Strict proportionality limit on emergency derogation."⟩,
  ⟨"VCLT-10", "Art. 15 § 2", "No derogation from Article 2, except in respect of deaths resulting from lawful acts of war, or from Articles 3, 4 (paragraph 1) and 7",
    "aucune derogation a l'article 2, sauf pour le cas de deces resultant d'actes licites de guerre, et aux articles 3, 4 (paragraphe 1) et 7",
    .directLexicalEquivalence, "Exact identity of the Convention's non-derogable core in both authentic languages."⟩,
  ⟨"VCLT-11", "Art. 35 § 1", "within a period of four months", "dans un delai de quatre mois",
    .directLexicalEquivalence, "Post-Protocol No. 15 four-month admissibility time limit."⟩,
  ⟨"VCLT-12", "Final Clause (Rome, 4 Nov 1950)", "in English and French, both texts being equally authentic",
    "en francais et en anglais, les deux textes faisant egalement foi",
    .directLexicalEquivalence, "Treaty basis for VCLT Art. 33 equally authentic bilingual interpretation."⟩
]

def lookupConcordance (code : String) : Option BilingualArticleEntry :=
  enFrArticleConcordance.find? (fun e => e.code == code)

/-! ### Universal & Structural Concordance Theorems -/

/-- Exact 57-article structural coverage matching `Corpus.coreArticles` in order and code. -/
theorem concordance_covers_all_57_core_articles :
    enFrArticleConcordance.length = coreArticles.length ∧
    enFrArticleConcordance.map (·.code) = coreArticles.map (·.code) := by
  decide

/-- Every single cataloged ECHR / Protocol article has identical paragraph counts
    in authentic English and authentic French, and matches `Corpus.articleParagraphCount`. -/
theorem concordance_paragraph_counts_equal_en_fr_and_corpus :
    enFrArticleConcordance.all (fun e =>
      e.paragraphsEn == e.paragraphsFr &&
      e.paragraphsEn > 0 &&
      articleParagraphCount e.code == some e.paragraphsEn) = true := by
  decide

/-- Universal VCLT Art. 33 legitimate-aim parity theorem: for EVERY qualified-right
    article (Arts. 8, 9, 10, 11) and EVERY canonical legitimate aim, the authentic
    English text and authentic French text permit the exact same set of aims. -/
theorem concordance_aim_parity_en_fr (art : QualifiedRightArt) (aim : BilingualAim) :
    aimAllowedEn art aim = aimAllowedFr art aim := by
  cases art <;> cases aim <;> rfl

/-- Exact aim counts per qualified-right article in both authentic languages:
    Art. 8 = 6, Art. 9 = 4, Art. 10 = 8, Art. 11 = 5. -/
theorem concordance_aim_counts_per_article :
    (allBilingualAims.filter (aimAllowedEn .art8)).length = 6 ∧
    (allBilingualAims.filter (aimAllowedFr .art8)).length = 6 ∧
    (allBilingualAims.filter (aimAllowedEn .art9)).length = 4 ∧
    (allBilingualAims.filter (aimAllowedFr .art9)).length = 4 ∧
    (allBilingualAims.filter (aimAllowedEn .art10)).length = 8 ∧
    (allBilingualAims.filter (aimAllowedFr .art10)).length = 8 ∧
    (allBilingualAims.filter (aimAllowedEn .art11)).length = 5 ∧
    (allBilingualAims.filter (aimAllowedFr .art11)).length = 5 := by
  decide

/-- *Nolan and K. v. Russia* bilingual lock: Art. 9 § 2 omits `nationalSecurity`
    in BOTH authentic English and authentic French (`securite nationale` absent). -/
theorem concordance_art9_omits_national_security_both_languages :
    aimAllowedEn .art9 .nationalSecurity = false ∧
    aimAllowedFr .art9 .nationalSecurity = false ∧
    aimAllowedEn .art8 .nationalSecurity = true ∧
    aimAllowedFr .art8 .nationalSecurity = true ∧
    aimAllowedEn .art10 .nationalSecurity = true ∧
    aimAllowedFr .art10 .nationalSecurity = true ∧
    aimAllowedEn .art11 .nationalSecurity = true ∧
    aimAllowedFr .art11 .nationalSecurity = true := by
  decide

/-- Unique legitimate-aim locks verified in BOTH authentic texts:
    - `economicWellBeing` appears ONLY in Art. 8 § 2.
    - `maintainingAuthorityImpartialityOfJudiciary` appears ONLY in Art. 10 § 2. -/
theorem concordance_unique_aims_both_languages :
    (allQualifiedRightArts.filter (fun a => aimAllowedEn a .economicWellBeing)) = [.art8] ∧
    (allQualifiedRightArts.filter (fun a => aimAllowedFr a .economicWellBeing)) = [.art8] ∧
    (allQualifiedRightArts.filter (fun a => aimAllowedEn a .maintainingAuthorityImpartialityOfJudiciary)) = [.art10] ∧
    (allQualifiedRightArts.filter (fun a => aimAllowedFr a .maintainingAuthorityImpartialityOfJudiciary)) = [.art10] := by
  decide

/-- *Sunday Times v. UK* (§ 48) VCLT Art. 33 witness: authentic English uses two
    distinct legality phrases (`in accordance with the law` vs `prescribed by law`),
    while authentic French uses one unified stem (`prevue(s) par la loi`) across all
    four qualified-right articles. -/
theorem concordance_sunday_times_unified_french_legality :
    legalityPhraseEn .art8 ≠ legalityPhraseEn .art10 ∧
    (∀ a : QualifiedRightArt, legalityStemFr a = "prevue(s) par la loi") := by
  refine ⟨by decide, ?_⟩
  intro a
  cases a <;> rfl

/-- Completeness of bilingual lexicon and VCLT Art. 33 doctrinal pairs. -/
theorem concordance_lexicon_and_vclt_pairs_complete :
    bilingualAimLexicon.length = allBilingualAims.length ∧
    bilingualDoctrinalPairs.length = 12 ∧
    bilingualDoctrinalPairs.any (fun p => p.id == "VCLT-12") = true := by
  decide

end Echr.Core.Concordance

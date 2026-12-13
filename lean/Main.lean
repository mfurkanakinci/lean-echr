import Echr

open Echr.Core.Corpus
open Echr.Core.Date
open Echr.Core.Defeasible
open Echr.Core.Verdict

namespace Echr.Export

private def jsonEscape (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '\\' => acc ++ "\\\\"
    | '"'  => acc ++ "\\\""
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _    => acc.push c) ""

private def jsonStr (s : String) : String :=
  "\"" ++ jsonEscape s ++ "\""

private def jsonBool (b : Bool) : String :=
  if b then "true" else "false"

private def jsonStrList (xs : List String) : String :=
  "[" ++ String.intercalate ", " (xs.map jsonStr) ++ "]"

private def statusStr : StatusTag → String
  | .sat   => "sat"
  | .viol  => "viol"
  | .undet => "undet"
  | .conf  => "conf"

private def uncertainStr : UncertaintyItem → String
  | .missingFact k => "missingFact:" ++ k
  | .openTexture r => "openTexture:" ++ toString (repr r)

private def pad2 (n : Nat) : String :=
  if n < 10 then s!"0{n}" else toString n

private def pad4 (n : Nat) : String :=
  if n < 10 then s!"000{n}"
  else if n < 100 then s!"00{n}"
  else if n < 1000 then s!"0{n}"
  else toString n

private def isoDate (d : SimpleDate) : String :=
  s!"{pad4 d.year}-{pad2 d.month}-{pad2 d.day}"

private structure AxisMeta where
  id : String
  labelTr : String
  labelEn : String
  opt0Tr : String
  opt0En : String
  opt1Tr : String
  opt1En : String

private structure AtlasPoint where
  index : Nat
  row : Nat
  col : Nat
  bits : List Nat
  verdict : Verdict

private def axisJson (a : AxisMeta) : String :=
  "{" ++
    "\"id\": " ++ jsonStr a.id ++ ", " ++
    "\"labelTr\": " ++ jsonStr a.labelTr ++ ", " ++
    "\"labelEn\": " ++ jsonStr a.labelEn ++ ", " ++
    "\"opt0Tr\": " ++ jsonStr a.opt0Tr ++ ", " ++
    "\"opt0En\": " ++ jsonStr a.opt0En ++ ", " ++
    "\"opt1Tr\": " ++ jsonStr a.opt1Tr ++ ", " ++
    "\"opt1En\": " ++ jsonStr a.opt1En ++
  "}"

private def pointJson (p : AtlasPoint) : String :=
  let bitsStr := "[" ++ String.intercalate ", " (p.bits.map toString) ++ "]"
  "{" ++
    "\"index\": " ++ toString p.index ++ ", " ++
    "\"row\": " ++ toString p.row ++ ", " ++
    "\"col\": " ++ toString p.col ++ ", " ++
    "\"bits\": " ++ bitsStr ++ ", " ++
    "\"status\": " ++ jsonStr (statusStr p.verdict.status) ++ ", " ++
    "\"violations\": " ++ jsonStrList p.verdict.violations ++ ", " ++
    "\"uncertain\": " ++ jsonStrList (p.verdict.uncertain.map uncertainStr) ++
  "}"

private def mkPoints (vs : List Verdict) : List AtlasPoint :=
  (List.range vs.length).zip vs |>.map fun (idx, v) =>
    let b0 := (idx / 8) % 2
    let b1 := (idx / 4) % 2
    let b2 := (idx / 2) % 2
    let b3 := idx % 2
    { index := idx
      row := 2 * b0 + b1
      col := 2 * b2 + b3
      bits := [b0, b1, b2, b3]
      verdict := v }

private def caseJson
    (id moduleCode leanModule provision theoremRef : String)
    (titleTr titleEn citationTr citationEn summaryTr summaryEn : String)
    (presetAIndex presetBIndex : Nat)
    (presetALabelTr presetALabelEn presetBLabelTr presetBLabelEn : String)
    (axes : List AxisMeta)
    (vs : List Verdict) : String :=
  let pts := mkPoints vs
  let satN := vs.countP (fun v => v.status == .sat)
  let violN := vs.countP (fun v => v.status == .viol)
  let undetN := vs.countP (fun v => v.status == .undet)
  let confN := vs.countP (fun v => v.status == .conf)
  let invariant := (satN == 16) || (violN == 16) || (undetN == 16) || (confN == 16)
  "    {\n" ++
  "      \"id\": " ++ jsonStr id ++ ",\n" ++
  "      \"moduleCode\": " ++ jsonStr moduleCode ++ ",\n" ++
  "      \"leanModule\": " ++ jsonStr leanModule ++ ",\n" ++
  "      \"provision\": " ++ jsonStr provision ++ ",\n" ++
  "      \"theoremRef\": " ++ jsonStr theoremRef ++ ",\n" ++
  "      \"titleTr\": " ++ jsonStr titleTr ++ ",\n" ++
  "      \"titleEn\": " ++ jsonStr titleEn ++ ",\n" ++
  "      \"citationTr\": " ++ jsonStr citationTr ++ ",\n" ++
  "      \"citationEn\": " ++ jsonStr citationEn ++ ",\n" ++
  "      \"summaryTr\": " ++ jsonStr summaryTr ++ ",\n" ++
  "      \"summaryEn\": " ++ jsonStr summaryEn ++ ",\n" ++
  "      \"invariant\": " ++ jsonBool invariant ++ ",\n" ++
  "      \"counts\": {\"sat\": " ++ toString satN ++ ", \"viol\": " ++ toString violN ++
               ", \"undet\": " ++ toString undetN ++ ", \"conf\": " ++ toString confN ++ "},\n" ++
  "      \"presets\": [\n" ++
  "        {\"index\": " ++ toString presetAIndex ++ ", \"labelTr\": " ++ jsonStr presetALabelTr ++
          ", \"labelEn\": " ++ jsonStr presetALabelEn ++ "},\n" ++
  "        {\"index\": " ++ toString presetBIndex ++ ", \"labelTr\": " ++ jsonStr presetBLabelTr ++
          ", \"labelEn\": " ++ jsonStr presetBLabelEn ++ "}\n" ++
  "      ],\n" ++
  "      \"axes\": [" ++ String.intercalate ", " (axes.map axisJson) ++ "],\n" ++
  "      \"points\": [\n        " ++ String.intercalate ",\n        " (pts.map pointJson) ++ "\n      ]\n" ++
  "    }"

-- ============================================================================
-- Reading Axes Metadata (M1 - M9)
-- ============================================================================

private def m1Axes : List AxisMeta := [
  { id := "extraterritorial", labelTr := "Ülke dışı yetki", labelEn := "Extraterritorial model",
    opt0Tr := "Dar yorum", opt0En := "Narrow territorial",
    opt1Tr := "Al-Skeini yaklaşımı", opt1En := "Al-Skeini functional" },
  { id := "activeHostilities", labelTr := "Aktif çatışma", labelEn := "Active hostilities",
    opt0Tr := "Çatışma dışı", opt0En := "Excluded (Georgia II)",
    opt1Tr := "Kontrol sınaması", opt1En := "Controlled review" },
  { id := "bosphorus", labelTr := "Bosphorus karinesi", labelEn := "Bosphorus presumption",
    opt0Tr := "Sıkı karine", opt0En := "Strict presumption",
    opt1Tr := "Açık eksiklikte çürütme", opt1En := "Rebuttable on manifest deficiency" },
  { id := "silih", labelTr := "Zaman bağı (Silih)", labelEn := "Temporal link (Silih)",
    opt0Tr := "On yıllık gerçek bağ", opt0En := "10-year genuine connection",
    opt1Tr := "Sözleşme değerleri kaydı", opt1En := "Convention values clause" }
]

private def m2Axes : List AxisMeta := [
  { id := "exhaustion", labelTr := "İç hukuk yolları", labelEn := "Domestic remedies",
    opt0Tr := "Vuckovic esnek yaklaşım", opt0En := "Vuckovic flexible",
    opt1Tr := "Sıkı şekli tüketim", opt1En := "Strict formalist" },
  { id := "covidExtension", labelTr := "Salgın uzatması", labelEn := "COVID-19 extension",
    opt0Tr := "Saakashvili +3 ay", opt0En := "Saakashvili +3 months",
    opt1Tr := "Karşı-olgusal +2 ay", opt1En := "Counterfactual +2 months" },
  { id := "potentialVictim", labelTr := "Potansiyel mağdur", labelEn := "Potential victim",
    opt0Tr := "Zakharov gizli gözetim", opt0En := "Zakharov surveillance",
    opt1Tr := "Yalnız doğrudan zarar", opt1En := "Strict direct harm" },
  { id := "rule47", labelTr := "İçtüzük m. 47", labelEn := "Rule 47 strictness",
    opt0Tr := "2014 sonrası sıkı şekil", opt0En := "Strict post-2014",
    opt1Tr := "Esaslı bildirim esnekliği", opt1En := "Flexible notice" }
]

private def m3Axes : List AxisMeta := [
  { id := "strictArt15Notice", labelTr := "m. 15 § 3 bildirim süresi", labelEn := "Art. 15 § 3 notice timing",
    opt0Tr := "Lawless esnek gecikme", opt0En := "Lawless excused short delay",
    opt1Tr := "Sıkı usul süresi", opt1En := "Strict timing bar" },
  { id := "strictArt16Scope", labelTr := "m. 16 Piermont kapsamı", labelEn := "Art. 16 Piermont scope",
    opt0Tr := "Geniş metinsel kapsam", opt0En := "Literal alien text",
    opt1Tr := "Piermont dar kapsam", opt1En := "Piermont narrow scope" },
  { id := "strictArt17Threshold", labelTr := "m. 17 eşiği", labelEn := "Art. 17 threshold",
    opt0Tr := "Geniş süzgeç", opt0En := "Broader abuse bar",
    opt1Tr := "Perincek istisnai eşik", opt1En := "Perincek extreme threshold" },
  { id := "strictArt18Proof", labelTr := "m. 18 ispat standardı", labelEn := "Art. 18 evidentiary lens",
    opt0Tr := "Merabishvili bütünsel", opt0En := "Merabishvili contextual",
    opt1Tr := "Sıkı doğrudan ispat", opt1En := "Strict direct proof" }
]

private def m4Axes : List AxisMeta := [
  { id := "rule39Impossibility", labelTr := "İçtüzük m. 39 imkansızlık", labelEn := "Rule 39 impossibility",
    opt0Tr := "Açık uçlu değerlendirme", opt0En := "Evaluative open texture",
    opt1Tr := "Sıkı olgusal ispat", opt1En := "Strict factual proof" },
  { id := "unilateralDeclParity", labelTr := "Tek taraflı bildirim", labelEn := "Unilateral declaration",
    opt0Tr := "Olay bazlı giderim", opt0En := "Case-by-case redress",
    opt1Tr := "Tam m. 41 eşdeğerliği", opt1En := "Strict Art. 41 parity" },
  { id := "nagmetovExOfficio", labelTr := "m. 41 resen tazminat", labelEn := "Art. 41 ex officio award",
    opt0Tr := "Katı İçtüzük m. 60 reddi", opt0En := "Strict Rule 60 bar",
    opt1Tr := "Nagmetov istisnai tazminat", opt1En := "Nagmetov ex officio" },
  { id := "art46Infringement", labelTr := "m. 46 § 4 ihlal süreci", labelEn := "Art. 46 § 4 infringement",
    opt0Tr := "Bireysel tedbir odaklı", opt0En := "Individual measure focus",
    opt1Tr := "Genel tedbirde de tetiklenir", opt1En := "Triggered on general measures" }
]

private def m5Axes : List AxisMeta := [
  { id := "deathPenaltyEvolution", labelTr := "Ölüm cezası evrimi", labelEn := "Death penalty evolution",
    opt0Tr := "Katı protokol onayı", opt0En := "Strict protocol binding",
    opt1Tr := "Yaşayan belge (Al-Saadoon)", opt1En := "Living instrument abolition" },
  { id := "useOfForceControl", labelTr := "Güç planlama denetimi", labelEn := "Force planning scope",
    opt0Tr := "Yalnız anlık eylem", opt0En := "Immediate action only",
    opt1Tr := "McCann planlama ve komuta", opt1En := "McCann planning & control" },
  { id := "severityCustody", labelTr := "Asgari ağırlık ve gözaltı", labelEn := "Severity & custody",
    opt0Tr := "Standart ağırlık eşiği", opt0En := "Standard threshold",
    opt1Tr := "Bouyid sıkı insan onuru", opt1En := "Bouyid strict dignity" },
  { id := "traffickingDuty", labelTr := "m. 4 insan ticareti", labelEn := "Art. 4 trafficking duties",
    opt0Tr := "Geleneksel metinsel kapsam", opt0En := "Traditional textual",
    opt1Tr := "Rantsev / S.M. pozitif görev", opt1En := "Rantsev / S.M. positive duties" }
]

private def m6Axes : List AxisMeta := [
  { id := "kettlingContext", labelTr := "Kordon bağlamı", labelEn := "Kettling context",
    opt0Tr := "Austin bağlamsal", opt0En := "Austin context-sensitive",
    opt1Tr := "Nesnel Guzzardi", opt1En := "Objective Guzzardi" },
  { id := "preventiveObligation", labelTr := "Önleyici tutma", labelEn := "Preventive detention",
    opt0Tr := "S., V. ve A. yaklaşımı", opt0En := "S., V. and A. specific duty",
    opt1Tr := "Klasik Lawless ceza şartı", opt1En := "Classic Lawless criminal limb" },
  { id := "promptnessThreshold", labelTr := "Hakim önüne çıkarma", labelEn := "Promptness ceiling",
    opt0Tr := "Brogan 4 gün sınırı", opt0En := "Brogan 4-day ceiling",
    opt1Tr := "Sıkı 48 saat sınırı", opt1En := "Strict 48-hour ceiling" },
  { id := "art5_4Review", labelTr := "m. 5 § 4 denetimi", labelEn := "Art. 5 § 4 review",
    opt0Tr := "De Wilde yerleşik denetim", opt0En := "De Wilde incorporated",
    opt1Tr := "Sürekli bağımsız denetim", opt1En := "Continuous independent review" }
]

private def m7Axes : List AxisMeta := [
  { id := "lexMitior", labelTr := "Lehe kanun (m. 7)", labelEn := "Lex mitior (Art. 7)",
    opt0Tr := "Scoppola No. 2 yaklaşımı", opt0En := "Scoppola No. 2 canonical",
    opt1Tr := "2009 öncesi dar metin", opt1En := "Pre-2009 textual" },
  { id := "astradsson", labelTr := "Kanunla kurulmuş mahkeme", labelEn := "Tribunal by law",
    opt0Tr := "Astradsson üç adım", opt0En := "Astradsson three-step",
    opt1Tr := "Sıkı şekli atama", opt1En := "Strict formal appointment" },
  { id := "salduzIbrahim", labelTr := "Müdafi erişimi", labelEn := "Access to counsel",
    opt0Tr := "Ibrahim / Beuze iki aşama", opt0En := "Ibrahim / Beuze two-stage",
    opt1Tr := "Sıkı Salduz kuralı", opt1En := "Strict per se Salduz" },
  { id := "engelMode", labelTr := "Engel ölçütleri", labelEn := "Engel criteria",
    opt0Tr := "Jussila birikimli yaklaşım", opt0En := "Jussila cumulative",
    opt1Tr := "Yalnız ayrık ölçüt", opt1En := "Strict alternative only" }
]

private def m8Axes : List AxisMeta := [
  { id := "art8Surveillance", labelTr := "m. 8 gözetim ve denge", labelEn := "Art. 8 surveillance & balance",
    opt0Tr := "Geniş ulusal takdir payı", opt0En := "Wider national margin",
    opt1Tr := "Zakharov / BBW sıkı güvence", opt1En := "Strict Zakharov / BBW review" },
  { id := "art9Margin", labelTr := "m. 9 dışavurum payı", labelEn := "Art. 9 manifestation margin",
    opt0Tr := "S.A.S. geniş kamusal pay", opt0En := "S.A.S. wider public-space margin",
    opt1Tr := "Eweida dar somut zarar", opt1En := "Eweida narrow concrete harm" },
  { id := "art10Press", labelTr := "m. 10 basın denetimi", labelEn := "Art. 10 press scrutiny",
    opt0Tr := "Delfi geniş aracı sorumluluğu", opt0En := "Wider intermediary margin",
    opt1Tr := "Handyside / Goodwin sıkı koruma", opt1En := "Heightened press scrutiny" },
  { id := "art11Assembly", labelTr := "m. 11 toplanma ve sendika", labelEn := "Art. 11 assembly & union",
    opt0Tr := "Geniş kamu düzeni payı", opt0En := "Wider public-order margin",
    opt1Tr := "Kudrevicius / Demir yüksek koruma", opt1En := "Broad assembly & union protection" }
]

private def m9Axes : List AxisMeta := [
  { id := "art14SuspectScrutiny", labelTr := "Ayrımcılık denetimi", labelEn := "Art. 14 scrutiny",
    opt0Tr := "Çok güçlü gerekçe", opt0En := "Very weighty reasons",
    opt1Tr := "Geniş takdir payı", opt1En := "Deferential margin" },
  { id := "p1Art1CompensationAxis", labelTr := "Mülkiyet tazminatı", labelEn := "P1-1 compensation",
    opt0Tr := "Makul tazminat şartı", opt0En := "Reasonable compensation",
    opt1Tr := "İstisnai hal esnekliği", opt1En := "Exceptional flexibility" },
  { id := "p4Art4OwnConductAxis", labelTr := "Toplu sınır dışı", labelEn := "Collective expulsion",
    opt0Tr := "N.D. ve N.T. istisnası", opt0En := "N.D. and N.T. exception",
    opt1Tr := "Her durumda bireysel inceleme", opt1En := "Strict individual review" },
  { id := "p7Art4DualProceedingsAxis", labelTr := "İkili yargılama (P7-4)", labelEn := "Dual proceedings (P7-4)",
    opt0Tr := "A ve B yakın bağlantı", opt0En := "A and B close connection",
    opt1Tr := "Katı Zolotukhin yasağı", opt1En := "Strict Zolotukhin bar" }
]

-- ============================================================================
-- 1. Full 9-Module Strazburg Atlas JSON Exporter (20 cases x 16 readings = 320)
-- ============================================================================

def buildAtlasJson : String :=
  let m1Rs := Echr.Reasoning.JurisdictionAttributionDefeasible.allJurisdictionReadings
  let m2Rs := Echr.Reasoning.AdmissibilityDefeasible.allReadings
  let m3Rs := Echr.Reasoning.DerogationAbuseDefeasible.allDerogationAbuseReadings
  let m4Rs := Echr.Reasoning.RemediesExecutionDefeasible.allReadings
  let m5Rs := Echr.Reasoning.Articles2to4Defeasible.allReadings
  let m6Rs := Echr.Reasoning.Article5Defeasible.allReadings
  let m7Rs := Echr.Reasoning.Articles6and7Defeasible.allReadings
  let m8Rs := Echr.Reasoning.Articles8to11Defeasible.allReadings
  let m9Rs := Echr.Reasoning.Articles13_14_ProtocolsDefeasible.allReadings

  -- M1 (3 cases)
  let cAlSkeini := caseJson
    "al-skeini" "M1" "Echr.Reasoning.JurisdictionAttributionDefeasible" "Art. 1" "al_skeini_reading_sensitivity"
    "Al-Skeini / Birleşik Krallık" "Al-Skeini v. United Kingdom"
    "AİHM Büyük Daire · Başvuru No. 55721/07 · 2011" "ECtHR Grand Chamber · App. No. 55721/07 · 2011"
    "Basra'daki güvenlik operasyonlarında kamu yetkisi kullanımı dar yorumda yetki dışında kalırken Al-Skeini yaklaşımında Madde 1 kapsamına girer."
    "Public-powers security operations in Basra fall outside Art. 1 under the narrow territorial reading but establish jurisdiction under Al-Skeini functional control."
    0 8 "Dar yorum" "Narrow territorial" "Al-Skeini yaklaşımı" "Al-Skeini functional"
    m1Axes
    (m1Rs.map fun r => Echr.Reasoning.JurisdictionAttributionDefeasible.evalArt1Jurisdiction r
      Echr.Reasoning.JurisdictionAttributionDefeasible.alSkeiniArt1Scenario)

  let cLoizidou := caseJson
    "loizidou" "M1" "Echr.Reasoning.JurisdictionAttributionDefeasible" "Art. 1" "loizidou_jurisdiction_all_readings"
    "Loizidou / Türkiye" "Loizidou v. Turkey"
    "AİHM Büyük Daire · Başvuru No. 15318/89 · 1995" "ECtHR Grand Chamber · App. No. 15318/89 · 1995"
    "Bölge üzerinde etkin genel kontrol kurulduğunda yargı yetkisi 16 yorumun tamamında değişmez biçimde kabul edilir."
    "Where effective overall control over an area is established, Art. 1 jurisdiction holds invariantly across all 16 readings."
    0 15 "En dar bileşim" "Strictest reading" "En geniş bileşim" "Broadest reading"
    m1Axes
    (m1Rs.map fun r => Echr.Reasoning.JurisdictionAttributionDefeasible.evalArt1Jurisdiction r
      Echr.Reasoning.JurisdictionAttributionDefeasible.loizidouArt1Scenario)

  let cGeorgiaII := caseJson
    "georgia-ii" "M1" "Echr.Reasoning.JurisdictionAttributionDefeasible" "Art. 1" "georgia_v_russia_ii_active_hostilities"
    "Gürcistan / Rusya (II)" "Georgia v. Russia (II)"
    "AİHM Büyük Daire · Başvuru No. 38263/08 · 2021" "ECtHR Grand Chamber · App. No. 38263/08 · 2021"
    "Aktif askeri çatışma aşamasında yetki tespiti, çatışma istisnası ile kontrol sınaması eksenleri arasında doğrudan ayrışır."
    "Jurisdiction during the active phase of hostilities splits cleanly along the active-hostilities axis."
    8 12 "Çatışma dışı (Gürcistan II)" "Excluded (Georgia II)" "Kontrol sınaması" "Controlled review"
    m1Axes
    (m1Rs.map fun r => Echr.Reasoning.JurisdictionAttributionDefeasible.evalArt1Jurisdiction r
      Echr.Reasoning.JurisdictionAttributionDefeasible.georgiaVRussiaIIActiveHostilitiesScenario)

  -- M2 (2 cases)
  let kryukCase : Echr.Reasoning.AdmissibilityDefeasible.AdmissibilityCase := {
    finalDecisionTakenDate := some ⟨2020, 4, 23⟩
    timeLimitStartDate := some ⟨2020, 4, 23⟩
    applicationDate := ⟨2020, 10, 31⟩
    examinationDate := ⟨2022, 6, 1⟩
  }
  let cKryuk := caseJson
    "kryuk-ukraine" "M2" "Echr.Reasoning.AdmissibilityDefeasible" "Art. 35 § 1" "kryuk_v_ukraine_start_in_covid_window_gets_three_months"
    "Kryuk / Ukrayna" "Kryuk v. Ukraine"
    "AİHM · Başvuru No. 50474/20 & 50480/20 · 2026" "ECtHR · App. Nos. 50474/20 & 50480/20 · 2026"
    "23 Nisan 2020 başlangıçlı sürede Saakashvili kümülatif 3 ay uzatması başvuruyu süresinde (.sat) kılarken, karşı-olgusal 2 aylık okuma süre aşımı (.viol) üretir."
    "With start date 23 April 2020, cumulative 3-month Saakashvili extension keeps the 31 Oct 2020 application timely (.sat), whereas the counterfactual 2-month reading rejects it (.viol)."
    0 4 "Saakashvili +3 ay" "Saakashvili +3 months" "Karşı-olgusal +2 ay" "Counterfactual +2 months"
    m2Axes
    (m2Rs.map fun r => Echr.Reasoning.AdmissibilityDefeasible.evalTimeLimit r kryukCase)

  let orhanCase : Echr.Reasoning.AdmissibilityDefeasible.AdmissibilityCase := {
    finalDecisionTakenDate := some ⟨2022, 1, 31⟩
    timeLimitStartDate := some ⟨2022, 2, 10⟩
    applicationDate := ⟨2022, 8, 5⟩
    examinationDate := ⟨2023, 1, 15⟩
  }
  let cOrhan := caseJson
    "orhan-turkiye" "M2" "Echr.Reasoning.AdmissibilityDefeasible" "Art. 35 § 1 · P15" "orhan_v_turkiye_decision_taken_before_cutoff_served_after_gets_six_months"
    "Orhan / Türkiye" "Orhan v. Turkiye"
    "AİHM · Protokol 15 geçiş kararı · 2022" "ECtHR · Protocol 15 transitional ruling · 2022"
    "31 Ocak 2022 tarihli nihai karar 10 Şubat 2022'de tebliğ edildiğinde 6 aylık geçiş rejimi korunur; 5 Ağustos 2022 başvurusu 16 yorumun tamamında süresindedir."
    "When the final decision is taken on 31 Jan 2022 and served on 10 Feb 2022, the 6-month transitional regime holds across all 16 readings."
    0 15 "Vuckovic esnek" "Vuckovic flexible" "Sıkı şekli" "Strict formalist"
    m2Axes
    (m2Rs.map fun r => Echr.Reasoning.AdmissibilityDefeasible.evalTimeLimit r orhanCase)

  -- M3 (2 cases)
  let perincekBorderline : Echr.Reasoning.DerogationAbuseDefeasible.Art17Input := {
    invokedRight := .art10Expression
    conductLevel := .borderlineUnderminingValues
    invokedRightUsedToCarryOutOrJustifyDestruction := .yes
    stateAimsAtGreaterLimitation := .no
  }
  let cPerincek := caseJson
    "perincek-art17" "M3" "Echr.Reasoning.DerogationAbuseDefeasible" "Art. 17 · Art. 10" "case_perincek_v_switzerland_gc_art17_threshold"
    "Perinçek / İsviçre (m. 17 eşiği)" "Perincek v. Switzerland (Art. 17 threshold)"
    "AİHM Büyük Daire · Başvuru No. 27510/08 · 2015" "ECtHR Grand Chamber · App. No. 27510/08 · 2015"
    "Sınır değerleri zorlayan ifadede Madde 17'nin doğrudan giyotin gibi uygulanması ile Perinçek istisnai eşiği 16 yorumu 8'e 8 böler."
    "On borderline value-undermining speech, a broader Art. 17 bar vs the extreme Perincek threshold splits the 16-reading space cleanly 8 vs 8."
    0 2 "Geniş m. 17 süzgeci" "Broader Art. 17 bar" "Perincek istisnai eşik" "Perincek extreme threshold"
    m3Axes
    (m3Rs.map fun r => Echr.Reasoning.DerogationAbuseDefeasible.evalArt17AbuseOfRights r perincekBorderline)

  let merabishviliInp : Echr.Reasoning.DerogationAbuseDefeasible.Art18Input := {
    underlyingRight := some .art5Liberty
    restrictionImposed := .yes
    underlyingRightBreachedAlone := .no
    purposeProfile := .pluralityUlteriorPredominant
  }
  let cMerabishvili := caseJson
    "merabishvili" "M3" "Echr.Reasoning.DerogationAbuseDefeasible" "Art. 18 + Art. 5" "case_merabishvili_v_georgia_gc_predominant_ulterior_purpose"
    "Merabishvili / Gürcistan" "Merabishvili v. Georgia"
    "AİHM Büyük Daire · Başvuru No. 72508/13 · 2017" "ECtHR Grand Chamber · App. No. 72508/13 · 2017"
    "Tutuklama başlangıçta meşru bir amaç taşısa dahi sonradan baskın hale gelen gizli siyasi amaç 16 yorumun tamamında Madde 18 ihlali doğurur."
    "Even where detention began with a prescribed purpose, an established predominant ulterior purpose violates Art. 18 across all 16 readings."
    0 15 "Merabishvili bütünsel" "Merabishvili contextual" "Sıkı doğrudan ispat" "Strict direct proof"
    m3Axes
    (m3Rs.map fun r => (Echr.Reasoning.DerogationAbuseDefeasible.evalArt18UlteriorPurpose r merabishviliInp).verdict)

  -- M4 (2 cases)
  let nagmetovInp : Echr.Reasoning.RemediesExecutionDefeasible.Art41JustSatisfactionInput := {
    violationFound := .yes
    internalLawAllowsFullReparation := .no
    causalLink := .yes
    timelyItemizedRule60Claim := .no
    applicantExpressedWishForJs := .yes
    applicantWaivedJs := .no
    compellingReasonsForExOfficioAward := .yes
    necessityAndEquitableQuantum := .yes
  }
  let cNagmetov := caseJson
    "nagmetov" "M4" "Echr.Reasoning.RemediesExecutionDefeasible" "Art. 41 · Rule 60" "art41_nagmetov_cumulative_criteria_and_rule60_discretion"
    "Nagmetov / Rusya" "Nagmetov v. Russia"
    "AİHM Büyük Daire · Başvuru No. 35589/08 · 2017" "ECtHR Grand Chamber · App. No. 35589/08 · 2017"
    "İçtüzük m. 60'a uygun ayrıntılı talep olmasa da kümülatif zorlayıcı koşullar varken resen manevi tazminat verilmesi katı şekilci okuma ile Nagmetov yaklaşımını ayırır."
    "Awarding non-pecuniary just satisfaction ex officio when cumulative compelling criteria hold splits strict Rule 60 bar vs Nagmetov discretion 8 vs 8."
    0 2 "Katı İçtüzük m. 60" "Strict Rule 60 bar" "Nagmetov resen tazminat" "Nagmetov ex officio"
    m4Axes
    (m4Rs.map fun r => Echr.Reasoning.RemediesExecutionDefeasible.evalArt41JustSatisfaction r nagmetovInp)

  let cMamatkulov := caseJson
    "mamatkulov" "M4" "Echr.Reasoning.RemediesExecutionDefeasible" "Art. 34 · Rule 39" "rule39_noncompliance_without_impossibility_breaches_art34_all_readings"
    "Mamatkulov ve Askarov / Türkiye" "Mamatkulov and Askarov v. Turkey"
    "AİHM Büyük Daire · Başvuru No. 46827/99 · 2005" "ECtHR Grand Chamber · App. No. 46827/99 · 2005"
    "Usulüne uygun bildirilen İçtüzük m. 39 ihtiyati tedbirine nesnel imkansızlık olmaksızın uyulmaması 16 yorumun tamamında Madde 34 ihlalidir."
    "Disregarding a timely notified Rule 39 interim measure without objective impossibility breaches Art. 34 across all 16 readings."
    0 15 "Açık uçlu imkansızlık" "Evaluative impossibility" "Sıkı olgusal ispat" "Strict factual proof"
    m4Axes
    (m4Rs.map fun r => Echr.Reasoning.RemediesExecutionDefeasible.evalRule39Compliance r
      Echr.Reasoning.RemediesExecutionDefeasible.mamatkulovCase)

  -- M5 (2 cases)
  let mccannInp : Echr.Reasoning.Articles2to4Defeasible.Art2UseOfForceInput := {
    potentiallyLethalStateForce := .yes
    lawfulActOfWarArt15_2 := .no
    purpose := .defenceFromUnlawfulViolence_2_2_a
    purposeFactuallyEstablished := .yes
    actionLawfullyTaken := .yes
    absolutelyNecessary := .yes
    operationProperlyPlannedAndControlled := .no
  }
  let cMcCann := caseJson
    "mccann" "M5" "Echr.Reasoning.Articles2to4Defeasible" "Art. 2 § 2" "art2_mccann_v_uk_planning_control_failure"
    "McCann ve Diğerleri / Birleşik Krallık" "McCann and Others v. United Kingdom"
    "AİHM Büyük Daire · Başvuru No. 18984/91 · 1995" "ECtHR Grand Chamber · App. No. 18984/91 · 1995"
    "Askerlerin anlık inancı dürüst olsa dahi operasyonun planlama ve komuta kontrolündeki eksiklik McCann yaklaşımında Madde 2 ihlali üretir."
    "Even where soldiers acted on an honest belief in self-defence, defective planning and command control yields an Art. 2 violation under McCann vs immediate-action-only review."
    0 4 "Yalnız anlık eylem" "Immediate action only" "McCann planlama ve komuta" "McCann planning & control"
    m5Axes
    (m5Rs.map fun r => Echr.Reasoning.Articles2to4Defeasible.evalArt2UseOfForce r mccannInp)

  let alSaadoonP13 : Echr.Reasoning.Articles2to4Defeasible.DeathPenaltyInput := {
    context := .transferExposingToRealRiskOfDeathPenalty
    actCommittedInWarOrImminentThreat := .no
    wartimeStatutoryProvisionApplied := .no
    ratification := ⟨true, true, .no⟩
    providedByLawAndCourtConviction := .yes
    fairTrialCompliant := .yes
    genuineFearOfExecution := .yes
    art15DerogationInvoked := false
  }
  let cAlSaadoon := caseJson
    "al-saadoon" "M5" "Echr.Reasoning.Articles2to4Defeasible" "Art. 3 · P13" "art2_al_saadoon_and_mufdhi_v_uk_death_penalty_transfer"
    "Al-Saadoon ve Mufdhi / Birleşik Krallık" "Al-Saadoon and Mufdhi v. United Kingdom"
    "AİHM · Başvuru No. 61498/08 · 2010" "ECtHR · App. No. 61498/08 · 2010"
    "Protokol 13 tarafı devletin kişiyi gerçek ölüm cezası riskiyle teslim etmesi 16 yorumun tamamında ihlaldir."
    "Transferring detainees to a real risk of the death penalty by a Protocol 13 State violates the Convention across all 16 readings."
    0 8 "Katı protokol onayı" "Strict protocol binding" "Yaşayan belge (Al-Saadoon)" "Living instrument abolition"
    m5Axes
    (m5Rs.map fun r => Echr.Reasoning.Articles2to4Defeasible.evalDeathPenaltyArt2 r alSaadoonP13)

  -- M6 (3 cases)
  let cAustin := caseJson
    "austin-kettling" "M6" "Echr.Reasoning.Article5Defeasible" "Art. 5 § 1" "austin_kettling_reading_divergence"
    "Austin ve Diğerleri / Birleşik Krallık" "Austin and Others v. United Kingdom"
    "AİHM Büyük Daire · Başvuru No. 39692/09 · 2012" "ECtHR Grand Chamber · App. No. 39692/09 · 2012"
    "Oxford Circus polis kordonu, bağlamsal Austin yaklaşımında Madde 5 dışında kalırken nesnel Guzzardi ölçütünde ihlal üretir."
    "The Oxford Circus police cordon stays outside Art. 5 under Austin context-sensitive review but violates Art. 5 under objective Guzzardi scrutiny."
    0 8 "Austin bağlamsal" "Austin context-sensitive" "Nesnel Guzzardi" "Objective Guzzardi"
    m6Axes
    (m6Rs.map fun r => Echr.Reasoning.Article5Defeasible.evalArticle5 r
      Echr.Reasoning.Article5Defeasible.austinKettlingCase)

  let cBrogan := caseJson
    "brogan" "M6" "Echr.Reasoning.Article5Defeasible" "Art. 5 § 3" "brogan_four_days_six_hours_violates_all_readings"
    "Brogan ve Diğerleri / Birleşik Krallık" "Brogan and Others v. United Kingdom"
    "AİHM Genel Kurul · Başvuru No. 11209/84 · 1988" "ECtHR Plenary · App. No. 11209/84 · 1988"
    "Hakim önüne çıkarılmadan 4 gün 6 saat tutma, yorum ekseni ne olursa olsun 16 noktanın tamamında Madde 5 § 3 ihlali verir."
    "Detention for 4 days and 6 hours without judicial appearance violates Art. 5 § 3 across all 16 readings."
    0 15 "Brogan 4 gün sınırı" "Brogan 4-day ceiling" "Sıkı 48 saat sınırı" "Strict 48-hour ceiling"
    m6Axes
    (m6Rs.map fun r => Echr.Reasoning.Article5Defeasible.evalArticle5 r
      Echr.Reasoning.Article5Defeasible.broganCase)

  let cSva := caseJson
    "sva-denmark" "M6" "Echr.Reasoning.Article5Defeasible" "Art. 5 § 1(c)" "sva_denmark_reading_sensitivity"
    "S., V. ve A. / Danimarka" "S., V. and A. v. Denmark"
    "AİHM Büyük Daire · Başvuru No. 35553/12 · 2018" "ECtHR Grand Chamber · App. No. 35553/12 · 2018"
    "Maç öncesi kısa süreli önleyici gözaltı, S., V. ve A. yaklaşımında uygun çıkarken klasik Lawless ceza şartında ihlale döner."
    "Short-term preventive football detention is compliant under S., V. and A. but violates Art. 5 § 1(c) under classic Lawless criminal-proceedings scrutiny."
    0 4 "S., V. ve A. yaklaşımı" "S., V. and A. specific duty" "Klasik Lawless şartı" "Classic Lawless"
    m6Axes
    (m6Rs.map fun r => Echr.Reasoning.Article5Defeasible.evalArticle5 r
      Echr.Reasoning.Article5Defeasible.svaDenmarkCase)

  -- M7 (2 cases)
  let scoppolaFacts : Echr.Reasoning.Articles6and7Defeasible.Art7Input :=
    { criminalConvictionOrPenaltyImposed := .yes
      offenceDefinedByNationalOrIntlLawAtCommission := .yes
      offenceAccessibleAndForeseeableAtCommission := .yes
      retroactiveExtensionByAnalogy := .no
      penaltyApplicableAtCommission := 600
      penaltyImposed := 600
      retroactivePenaltyRedefinitionDetrimental := .no
      milderLawEnactedBeforeFinalJudgment := true
      milderLawPenalty := some 360 }

  let cScoppola := caseJson
    "scoppola-no2" "M7" "Echr.Reasoning.Articles6and7Defeasible" "Art. 7 § 1" "art7_lex_mitior_reading_sensitivity"
    "Scoppola / İtalya (No. 2)" "Scoppola v. Italy (No. 2)"
    "AİHM Büyük Daire · Başvuru No. 10249/03 · 2009" "ECtHR Grand Chamber · App. No. 10249/03 · 2009"
    "Kesin hükümden önce yürürlüğe giren lehe ceza kanununun uygulanmaması Scoppola yaklaşımında ihlal, 2009 öncesi metinsel okumada uygunluk verir."
    "Refusing an intervening milder criminal law violates Art. 7 § 1 under Scoppola No. 2 while remaining compliant under pre-2009 textual reading."
    0 8 "Scoppola No. 2 yaklaşımı" "Scoppola No. 2 canonical" "2009 öncesi dar metin" "Pre-2009 textual"
    m7Axes
    (m7Rs.map fun r => Echr.Reasoning.Articles6and7Defeasible.evalArt7 r scoppolaFacts)

  let salduzFacts : Echr.Reasoning.Articles6and7Defeasible.OverallFairnessInput :=
    { evidenceObtainedByTortureArt3 := .no
      statementsObtainedByInhumanOrDegradingTreatmentArt3 := .no
      realEvidenceObtainedByNonTortureArt3IllTreatment := .no
      privilegeAgainstSelfIncrimination := .no
      lawyerAccessRestricted := .yes
      compellingReasonsForRestriction := .no
      irretrievablePrejudiceCaused := .yes
      strictScrutinyStateDemonstratedOverallFairness := .no
      overallFairnessAssessed := .no }

  let cSalduz := caseJson
    "salduz" "M7" "Echr.Reasoning.Articles6and7Defeasible" "Art. 6 §§ 1, 3(c)" "landmark_salduz_v_turkey_gc"
    "Salduz / Türkiye" "Salduz v. Turkey"
    "AİHM Büyük Daire · Başvuru No. 36391/02 · 2008" "ECtHR Grand Chamber · App. No. 36391/02 · 2008"
    "Zorlayıcı neden olmadan gözaltında müdafi erişiminin kısıtlanması ve telafi edilemez zarar doğması 16 yorumun tamamında ihlaldir."
    "Restricting access to counsel in custody without compelling reasons and causing irretrievable prejudice violates Art. 6 across all 16 readings."
    0 2 "Ibrahim / Beuze" "Ibrahim / Beuze" "Sıkı Salduz" "Strict Salduz"
    m7Axes
    (m7Rs.map fun r => Echr.Reasoning.Articles6and7Defeasible.evalArt6OverallFairnessAndLawyer r salduzFacts)

  -- M8 (2 cases)
  let sasEweidaInp : Echr.Reasoning.Articles8to11Defeasible.Art9Input := {
    dimension := .forumExternum .practice
    cogencySeriousnessCohesion := .yes
    interferenceOrCoercion := .yes
    domesticLegalBasis := .yes
    lawAccessibleAndForeseeable := .yes
    invokedAim := .protectionOfRightsAndFreedomsOfOthers
    aimFactuallyGenuine := .yes
    pressingSocialNeed := .yes
    proportionateMeasure := .yes
    concreteThirdPartyHarmShown := .no
    concreteSafetyOrHealthRisk := .unknown
    ulteriorPurposeArt18 := .no
  }
  let cSasEweida := caseJson
    "sas-eweida" "M8" "Echr.Reasoning.Articles8to11Defeasible" "Art. 9 § 2" "art9_margin_sensitivity_eweida_vs_sas"
    "S.A.S. / Fransa ve Eweida ayrımı" "S.A.S. v. France vs Eweida"
    "AİHM Büyük Daire · Başvuru No. 43835/11 · 2014" "ECtHR Grand Chamber · App. No. 43835/11 · 2014"
    "Somut üçüncü kişi zararı kanıtlanmadığında kamusal alan geniş takdir payı (.sat) ile dar Eweida somut zarar standardı (.viol) 16 yorumu tam ikiye böler."
    "Absent concrete third-party harm, wide public-space neutrality margin (S.A.S., .sat) diverges sharply from narrow Eweida scrutiny (.viol) across the 16 readings."
    0 4 "S.A.S. geniş pay" "S.A.S. wider margin" "Eweida dar somut zarar" "Eweida concrete harm"
    m8Axes
    (m8Rs.map fun r => Echr.Reasoning.Articles8to11Defeasible.evalArt9 r sasEweidaInp)

  let nolanInp : Echr.Reasoning.Articles8to11Defeasible.Art9Input := {
    dimension := .forumExternum .practice
    cogencySeriousnessCohesion := .yes
    interferenceOrCoercion := .yes
    domesticLegalBasis := .yes
    lawAccessibleAndForeseeable := .yes
    invokedAim := .nationalSecurity
    aimFactuallyGenuine := .yes
    pressingSocialNeed := .yes
    proportionateMeasure := .yes
    concreteThirdPartyHarmShown := .yes
    concreteSafetyOrHealthRisk := .yes
    ulteriorPurposeArt18 := .no
  }
  let cNolan := caseJson
    "nolan-russia" "M8" "Echr.Reasoning.Articles8to11Defeasible" "Art. 9 § 2" "nolan_and_k_art9_excludes_national_security"
    "Nolan and K. / Rusya" "Nolan and K. v. Russia"
    "AİHM · Başvuru No. 2512/04 · 2009" "ECtHR · App. No. 2512/04 · 2009"
    "Madde 9 § 2 kapalı listesinde ulusal güvenlik bulunmadığından bu amaca dayanan müdahale 16 yorumun tamamında ihlal verir."
    "Because Article 9 § 2 deliberately omits national security, invoking it violates Article 9 across all 16 readings."
    0 15 "Geniş takdir payı" "Wider margin" "Sıkı hak koruması" "Strict rights review"
    m8Axes
    (m8Rs.map fun r => Echr.Reasoning.Articles8to11Defeasible.evalArt9 r nolanInp)

  -- M9 (2 cases)
  let aAndBFacts : Echr.Reasoning.Articles13_14_ProtocolsDefeasible.P7Art4Input :=
    { protocolBinding := .boundAtRelevantDate
      sameStateJurisdiction := .yes
      firstProceedingCriminalEngel := .yes
      secondProceedingCriminalEngel := .yes
      firstDecisionFinal := .yes
      sameOrSubstantiallySameFacts := .yes
      duplicateTrialOrPunishment := .yes
      reopeningInAccordanceWithLaw := .no
      newFactsOrFundamentalDefectAffectingOutcome := .no
      dualProceedingsCloseConnectionSubstanceAndTime := .yes }

  let cAandB := caseJson
    "a-and-b-norway" "M9" "Echr.Reasoning.Articles13_14_ProtocolsDefeasible" "P7 Art. 4" "a_and_b_v_norway_gc_reading_divergence"
    "A ve B / Norveç" "A and B v. Norway"
    "AİHM Büyük Daire · Başvuru No. 24130/11 · 2016" "ECtHR Grand Chamber · App. No. 24130/11 · 2016"
    "Vergi cezası ve ceza davasının zaman ve öz bakımından bütünleşik yürütülmesi A ve B yaklaşımında uygun, katı Zolotukhin okumasında ihlaldir."
    "Closely connected administrative tax surcharge and criminal fraud proceedings are compliant under A and B but violate P7 Art. 4 under strict Zolotukhin."
    0 1 "A ve B yakın bağlantı" "A and B close connection" "Katı Zolotukhin yasağı" "Strict Zolotukhin bar"
    m9Axes
    (m9Rs.map fun r => Echr.Reasoning.Articles13_14_ProtocolsDefeasible.evalP7Art4 r aAndBFacts)

  let zolotukhinFacts : Echr.Reasoning.Articles13_14_ProtocolsDefeasible.P7Art4Input :=
    { protocolBinding := .boundAtRelevantDate
      sameStateJurisdiction := .yes
      firstProceedingCriminalEngel := .yes
      secondProceedingCriminalEngel := .yes
      firstDecisionFinal := .yes
      sameOrSubstantiallySameFacts := .yes
      duplicateTrialOrPunishment := .yes
      differentDomesticLegalClassification := true
      reopeningInAccordanceWithLaw := .no
      newFactsOrFundamentalDefectAffectingOutcome := .no
      dualProceedingsCloseConnectionSubstanceAndTime := .no
      art15EmergencyDerogationInvoked := true }

  let cZolotukhin := caseJson
    "zolotukhin" "M9" "Echr.Reasoning.Articles13_14_ProtocolsDefeasible" "P7 Art. 4" "sergey_zolotukhin_v_russia_gc"
    "Sergey Zolotukhin / Rusya" "Sergey Zolotukhin v. Russia"
    "AİHM Büyük Daire · Başvuru No. 14939/03 · 2009" "ECtHR Grand Chamber · App. No. 14939/03 · 2009"
    "Aynı fiilden kesin hüküm sonrası ikinci yargılama, farklı iç hukuk nitelemesine ve m. 15 olağanüstü hal iddiasına rağmen 16 yorumun tamamında ihlaldir."
    "A duplicate prosecution for substantially the same facts after a final decision violates P7 Art. 4 across all 16 readings, even under an Art. 15 claim."
    0 1 "A ve B yakın bağlantı" "A and B close connection" "Katı Zolotukhin yasağı" "Strict Zolotukhin bar"
    m9Axes
    (m9Rs.map fun r => Echr.Reasoning.Articles13_14_ProtocolsDefeasible.evalP7Art4 r zolotukhinFacts)

  let allCases := [
    cAlSkeini, cLoizidou, cGeorgiaII,
    cKryuk, cOrhan,
    cPerincek, cMerabishvili,
    cNagmetov, cMamatkulov,
    cMcCann, cAlSaadoon,
    cAustin, cBrogan, cSva,
    cScoppola, cSalduz,
    cSasEweida, cNolan,
    cAandB, cZolotukhin
  ]
  "{\n" ++
  "  \"source\": \"lake exe echr atlas\",\n" ++
  "  \"modulesCovered\": [\"M1\", \"M2\", \"M3\", \"M4\", \"M5\", \"M6\", \"M7\", \"M8\", \"M9\"],\n" ++
  "  \"readingsPerCase\": 16,\n" ++
  "  \"totalCases\": " ++ toString allCases.length ++ ",\n" ++
  "  \"cases\": [\n" ++
  String.intercalate ",\n" allCases ++ "\n" ++
  "  ]\n" ++
  "}"

-- ============================================================================
-- 2. Rota B (Level 2) Golden Parity Vectors JSON Exporter (`lake exe echr golden`)
-- ============================================================================

private structure DeadlineVectorSpec where
  id : String
  label : String
  dec : SimpleDate
  srv : SimpleDate
  lodg : SimpleDate

private def deadlineVectorJson (s : DeadlineVectorSpec) : String :=
  let r := Echr.Reasoning.AdmissibilityDefeasible.canonicalReading
  let allValid := s.dec.isValid && s.srv.isValid && s.lodg.isValid
  let chronoOk := allValid && s.dec.le s.srv && s.srv.le s.lodg
  if !chronoOk then
    "    {" ++
      "\"id\": " ++ jsonStr s.id ++ ", " ++
      "\"label\": " ++ jsonStr s.label ++ ", " ++
      "\"decisionDate\": " ++ jsonStr (isoDate s.dec) ++ ", " ++
      "\"serviceDate\": " ++ jsonStr (isoDate s.srv) ++ ", " ++
      "\"lodgingDate\": " ++ jsonStr (isoDate s.lodg) ++ ", " ++
      "\"valid\": false" ++
    "}"
  else
    let months := Echr.Reasoning.AdmissibilityDefeasible.regimeMonthsForDecision s.dec
    let ordinary := s.srv.addMonths months
    let effective := Echr.Reasoning.AdmissibilityDefeasible.computeTimeLimitDeadline r s.dec s.srv
    let covidApplied := effective != ordinary
    let examDate : SimpleDate := ⟨2026, 12, 1⟩
    let c : Echr.Reasoning.AdmissibilityDefeasible.AdmissibilityCase := {
      finalDecisionTakenDate := some s.dec
      timeLimitStartDate := some s.srv
      applicationDate := s.lodg
      examinationDate := examDate
    }
    let verdict := Echr.Reasoning.AdmissibilityDefeasible.evalTimeLimit r c
    let timely := verdict.status == .sat
    "    {" ++
      "\"id\": " ++ jsonStr s.id ++ ", " ++
      "\"label\": " ++ jsonStr s.label ++ ", " ++
      "\"decisionDate\": " ++ jsonStr (isoDate s.dec) ++ ", " ++
      "\"serviceDate\": " ++ jsonStr (isoDate s.srv) ++ ", " ++
      "\"lodgingDate\": " ++ jsonStr (isoDate s.lodg) ++ ", " ++
      "\"valid\": true, " ++
      "\"regimeMonths\": " ++ toString months ++ ", " ++
      "\"ordinaryDeadline\": " ++ jsonStr (isoDate ordinary) ++ ", " ++
      "\"covidApplied\": " ++ jsonBool covidApplied ++ ", " ++
      "\"effectiveDeadline\": " ++ jsonStr (isoDate effective) ++ ", " ++
      "\"timely\": " ++ jsonBool timely ++ ", " ++
      "\"leanStatus\": " ++ jsonStr (statusStr verdict.status) ++
    "}"

private def aimVectorJson (id : String) (a : CoreLegitimateAim) : String :=
  "    {" ++
    "\"id\": " ++ jsonStr id ++ ", " ++
    "\"art8\": " ++ jsonBool (a.allowedFor .art8_2) ++ ", " ++
    "\"art9\": " ++ jsonBool (a.allowedFor .art9_2_forumExternum) ++ ", " ++
    "\"art10\": " ++ jsonBool (a.allowedFor .art10_2) ++ ", " ++
    "\"art11\": " ++ jsonBool (a.allowedFor .art11_2) ++ ", " ++
    "\"p4Art2Sec3\": " ++ jsonBool (a.allowedFor .p4Art2_3) ++
  "}"

def buildGoldenJson : String :=
  let deadlineSpecs : List DeadlineVectorSpec := [
    { id := "DL01", label := "Orhan pre-cutoff 2022-01-31 served 2022-02-10 timely", dec := ⟨2022, 1, 31⟩, srv := ⟨2022, 2, 10⟩, lodg := ⟨2022, 8, 5⟩ },
    { id := "DL02", label := "Orhan exact 6-month final day 2022-08-10 timely", dec := ⟨2022, 1, 31⟩, srv := ⟨2022, 2, 10⟩, lodg := ⟨2022, 8, 10⟩ },
    { id := "DL03", label := "Orhan one day past 6-month deadline 2022-08-11 late", dec := ⟨2022, 1, 31⟩, srv := ⟨2022, 2, 10⟩, lodg := ⟨2022, 8, 11⟩ },
    { id := "DL04", label := "Protocol 15 cutoff day 2022-02-01 gets 4 months (late on Aug 5)", dec := ⟨2022, 2, 1⟩, srv := ⟨2022, 2, 10⟩, lodg := ⟨2022, 8, 5⟩ },
    { id := "DL05", label := "Protocol 15 exact 4-month deadline 2022-06-10 timely", dec := ⟨2022, 2, 1⟩, srv := ⟨2022, 2, 10⟩, lodg := ⟨2022, 6, 10⟩ },
    { id := "DL06", label := "Protocol 15 one day past 4 months 2022-06-11 late", dec := ⟨2022, 2, 1⟩, srv := ⟨2022, 2, 10⟩, lodg := ⟨2022, 6, 11⟩ },
    { id := "DL07", label := "Sabri Gunes month-end clamp non-leap 2021-08-31 -> 2022-02-28", dec := ⟨2021, 8, 31⟩, srv := ⟨2021, 8, 31⟩, lodg := ⟨2022, 2, 28⟩ },
    { id := "DL08", label := "Sabri Gunes month-end clamp non-leap one day late 2022-03-01", dec := ⟨2021, 8, 31⟩, srv := ⟨2021, 8, 31⟩, lodg := ⟨2022, 3, 1⟩ },
    { id := "DL09", label := "Leap year month-end clamp 2023-10-31 + 4m -> 2024-02-29", dec := ⟨2023, 10, 31⟩, srv := ⟨2023, 10, 31⟩, lodg := ⟨2024, 2, 29⟩ },
    { id := "DL10", label := "Leap year month-end clamp one day late 2024-03-01", dec := ⟨2023, 10, 31⟩, srv := ⟨2023, 10, 31⟩, lodg := ⟨2024, 3, 1⟩ },
    { id := "DL11", label := "Kryuk start inside COVID window 2020-04-23 gets +3m (2021-01-23)", dec := ⟨2020, 4, 23⟩, srv := ⟨2020, 4, 23⟩, lodg := ⟨2020, 10, 31⟩ },
    { id := "DL12", label := "Kryuk exact extended final day 2021-01-23 timely", dec := ⟨2020, 4, 23⟩, srv := ⟨2020, 4, 23⟩, lodg := ⟨2021, 1, 23⟩ },
    { id := "DL13", label := "Kryuk one day past extended deadline 2021-01-24 late", dec := ⟨2020, 4, 23⟩, srv := ⟨2020, 4, 23⟩, lodg := ⟨2021, 1, 24⟩ },
    { id := "DL14", label := "Saakashvili expiry inside COVID window 2019-10-20 -> 2020-04-20 +3m", dec := ⟨2019, 10, 20⟩, srv := ⟨2019, 10, 20⟩, lodg := ⟨2020, 7, 15⟩ },
    { id := "DL15", label := "COVID lower boundary start 2020-03-16 gets +3m", dec := ⟨2020, 3, 16⟩, srv := ⟨2020, 3, 16⟩, lodg := ⟨2020, 12, 16⟩ },
    { id := "DL16", label := "COVID upper boundary start 2020-06-15 gets +3m", dec := ⟨2020, 6, 15⟩, srv := ⟨2020, 6, 15⟩, lodg := ⟨2021, 3, 15⟩ },
    { id := "DL17", label := "COVID one day after upper boundary 2020-06-16 no extension", dec := ⟨2020, 6, 16⟩, srv := ⟨2020, 6, 16⟩, lodg := ⟨2020, 12, 17⟩ },
    { id := "DL18", label := "Hajili outside COVID window 2019-12-30 -> 2020-06-30 late on Jul 17", dec := ⟨2019, 12, 30⟩, srv := ⟨2019, 12, 30⟩, lodg := ⟨2020, 7, 17⟩ },
    { id := "DL19", label := "Invalid non-leap date 2023-02-29 rejected", dec := ⟨2023, 2, 29⟩, srv := ⟨2023, 3, 1⟩, lodg := ⟨2023, 4, 1⟩ },
    { id := "DL20", label := "Inverted chronology service before decision rejected", dec := ⟨2022, 5, 10⟩, srv := ⟨2022, 5, 1⟩, lodg := ⟨2022, 7, 1⟩ }
  ]

  let aimSpecs : List (String × CoreLegitimateAim) := [
    ("nationalSecurity", .nationalSecurity),
    ("territorialIntegrity", .territorialIntegrity),
    ("publicSafety", .publicSafety),
    ("economicWellBeing", .economicWellBeingOfTheCountry),
    ("preventionOfDisorderOrCrime", .preventionOfDisorderOrCrime),
    ("preventionOfCrime", .preventionOfCrime),
    ("protectionOfPublicOrder", .protectionOfPublicOrder),
    ("maintenanceOfOrdrePublic", .maintenanceOfOrdrePublic),
    ("healthOrMorals", .protectionOfHealthOrMorals),
    ("rightsAndFreedomsOfOthers", .protectionOfRightsAndFreedomsOfOthers),
    ("reputationOrRightsOfOthers", .protectionOfReputationOrRightsOfOthers),
    ("confidentialInfo", .preventingDisclosureOfConfidentialInformation),
    ("judicialAuthority", .maintainingAuthorityAndImpartialityOfJudiciary)
  ]

  let dlJsons := deadlineSpecs.map deadlineVectorJson
  let aimJsons := aimSpecs.map fun (id, a) => aimVectorJson id a
  let totalAssertions := deadlineSpecs.length + aimSpecs.length * 5
  "{\n" ++
  "  \"source\": \"lake exe echr golden\",\n" ++
  "  \"totalDeadlineVectors\": " ++ toString deadlineSpecs.length ++ ",\n" ++
  "  \"totalAimMatrixChecks\": " ++ toString (aimSpecs.length * 5) ++ ",\n" ++
  "  \"totalAssertions\": " ++ toString totalAssertions ++ ",\n" ++
  "  \"deadlines\": [\n" ++
  String.intercalate ",\n" dlJsons ++ "\n" ++
  "  ],\n" ++
  "  \"closedAims\": [\n" ++
  String.intercalate ",\n" aimJsons ++ "\n" ++
  "  ]\n" ++
  "}"

-- ============================================================================
-- 3. Independent 30-Case HUDOC Pilot Evaluator (`lake exe echr pilot30`)
-- ============================================================================

private def pilotRowJsonWithCanon
    (pilotId hudocItemId moduleCode provision evaluationMode : String)
    (canonV : Verdict) (vs : List Verdict) : String :=
  let satN := vs.countP (fun v => v.status == .sat)
  let violN := vs.countP (fun v => v.status == .viol)
  let undetN := vs.countP (fun v => v.status == .undet)
  let confN := vs.countP (fun v => v.status == .conf)
  let invariant := (satN == vs.length) || (violN == vs.length) || (undetN == vs.length) || (confN == vs.length)
  "    {" ++
    "\"pilotId\": " ++ jsonStr pilotId ++ ", " ++
    "\"hudocItemId\": " ++ jsonStr hudocItemId ++ ", " ++
    "\"moduleCode\": " ++ jsonStr moduleCode ++ ", " ++
    "\"provision\": " ++ jsonStr provision ++ ", " ++
    "\"evaluationMode\": " ++ jsonStr evaluationMode ++ ", " ++
    "\"readingsEvaluated\": " ++ toString vs.length ++ ", " ++
    "\"canonicalStatus\": " ++ jsonStr (statusStr canonV.status) ++ ", " ++
    "\"invariant\": " ++ jsonBool invariant ++ ", " ++
    "\"counts\": {\"sat\": " ++ toString satN ++ ", \"viol\": " ++ toString violN ++
      ", \"undet\": " ++ toString undetN ++ ", \"conf\": " ++ toString confN ++ "}, " ++
    "\"canonicalViolations\": " ++ jsonStrList canonV.violations ++ ", " ++
    "\"canonicalUncertain\": " ++ jsonStrList (canonV.uncertain.map uncertainStr) ++
  "}"

private def pilotRowJson
    (pilotId hudocItemId moduleCode provision evaluationMode : String)
    (canonicalIdx : Nat) (vs : List Verdict) : String :=
  pilotRowJsonWithCanon pilotId hudocItemId moduleCode provision evaluationMode
    (vs.getD canonicalIdx Verdict.mkSat) vs

private def buildPilot30Rows : List String :=
  let m1Rs := Echr.Reasoning.JurisdictionAttributionDefeasible.allJurisdictionReadings
  let m2Rs := Echr.Reasoning.AdmissibilityDefeasible.allReadings
  let m3Rs := Echr.Reasoning.DerogationAbuseDefeasible.allDerogationAbuseReadings
  let m4Rs := Echr.Reasoning.RemediesExecutionDefeasible.allReadings
  let m5Rs := Echr.Reasoning.Articles2to4Defeasible.allReadings
  let m6Rs := Echr.Reasoning.Article5Defeasible.allReadings
  let m7Rs := Echr.Reasoning.Articles6and7Defeasible.allReadings
  let m8Rs := Echr.Reasoning.Articles8to11Defeasible.allReadings
  let m9Rs := Echr.Reasoning.Articles13_14_ProtocolsDefeasible.allReadings

  -- P30-01 Belilos v. Switzerland [Plenary] (Art. 57 invalid general reservation -> reading-independent direct eval: Court retains competence .sat)
  let p01 := pilotRowJson "P30-01" "001-57434" "M1" "Art. 57" "reading_independent_direct" 0
    [Echr.Reasoning.JurisdictionAttributionDefeasible.evalRationeMateriae {} {
      invokedArticleCode := "Art.6"
      ratifiedInstruments := [.convention]
      withinProtectedRightScope := .yes
      art57Reservation := some {
        qualifiesAsReservationInSubstance := .yes
        inForceAndNotWithdrawnAtEventDate := .yes
        coversInvokedProvision := .yes
        isOfGeneralCharacter := .yes
        relatesToSpecificIncompatibleLawInForce := .yes
        madeAtSignatureOrRatification := .yes
        containsBriefStatementOfLaw := .no
      }
    }]

  -- P30-02 Bosphorus v. Ireland [GC] (reading-parametric 16 readings)
  let p02 := pilotRowJson "P30-02" "001-69564" "M1" "Art. 1 (Bosphorus)" "reading_parametric_16" 15
    (m1Rs.map fun r => Echr.Reasoning.JurisdictionAttributionDefeasible.evalBosphorusScrutiny r {
      strictIoMembershipObligation := true
      stateHadDiscretion := .no
      ioSupervisoryMachineryFullyDeployed := .yes
      ioEquivalentProtection := .yes
      manifestDeficiency := .no
    })

  -- P30-03 Guzelyurtlu v. Cyprus and Turkey [GC] (Art. 2 procedural link via investigation + special features -> .sat)
  let p03 := pilotRowJson "P30-03" "001-189781" "M1" "Art. 1 (procedural link)" "reading_parametric_16" 8
    (m1Rs.map fun r => Echr.Reasoning.JurisdictionAttributionDefeasible.evalArt1Jurisdiction r {
      location := .extraterritorial
      art2Or3ProceduralClaim := true
      domesticInvestigationOpened := .yes
      guzelyurtluSpecialFeatures := .yes
    })

  -- P30-04 Duarte Agostinho v. Portugal and 32 Others [GC] (2024: extraterritorial climate claim against non-territorial States -> .viol no jurisdiction)
  let p04 := pilotRowJson "P30-04" "001-233261" "M1" "Art. 1" "reading_parametric_16" 8
    (m1Rs.map fun r => Echr.Reasoning.JurisdictionAttributionDefeasible.evalArt1Jurisdiction r {
      location := .extraterritorial
      withinEspaceJuridique := true
    })

  -- P30-05 Akdivar and Others v. Turkey [GC] (Art. 35 § 1 special circumstances dispensation -> .sat admissible)
  let p05 := pilotRowJson "P30-05" "001-58062" "M2" "Art. 35 § 1" "reading_parametric_16" 0
    (m2Rs.map fun r => Echr.Reasoning.AdmissibilityDefeasible.evalExhaustion r {
      effectiveRemedyExists := .yes
      structurallyIneffective := .no
      specialCircumstancesDispensation := .yes
      exhaustedInSubstance := .no
      compliedWithFormalRules := .no
    })

  -- P30-06 Varnava and Others v. Turkey [GC] (continuing disappearance, due diligence exercised -> .sat)
  let p06 := pilotRowJson "P30-06" "001-94162" "M2" "Art. 35 § 1 (continuing)" "reading_parametric_16" 0
    (m2Rs.map fun r => Echr.Reasoning.AdmissibilityDefeasible.evalTimeLimit r {
      continuingSituation := .yes
      dueDiligenceRequired := true
      dueDiligenceExercised := .yes
      applicationDate := ⟨1990, 1, 25⟩
      examinationDate := ⟨2009, 9, 18⟩
    })

  -- P30-08 A. and Others v. UK [GC] (Art. 15 discriminatory detention of non-nationals -> .viol)
  let p08 := pilotRowJson "P30-08" "001-91403" "M3" "Art. 15" "reading_parametric_16" 0
    (m3Rs.map fun r => (Echr.Reasoning.DerogationAbuseDefeasible.evalArt15Derogation r {
      targetRight := .art5Liberty
      publicEmergencyThreateningNation := .yes
      isTimeOfWar := .no
      deathsFromLawfulActsOfWarIHL := .no
      involvesDeathPenalty := .no
      strictlyRequiredByExigencies := .no
      unjustifiablyDiscriminatory := .yes
      consistentWithOtherIntlLaw := .yes
      noticeToSecretaryGeneral := .promptAndComplete
    }).verdict)

  -- P30-09 Selahattin Demirtas v. Turkey (No. 2) [GC] (Art. 18 + Art. 5 predominant ulterior political purpose -> .viol)
  let p09 := pilotRowJson "P30-09" "001-207173" "M3" "Art. 18 + Art. 5" "reading_parametric_16" 0
    (m3Rs.map fun r => (Echr.Reasoning.DerogationAbuseDefeasible.evalArt18UlteriorPurpose r {
      underlyingRight := some .art5Liberty
      restrictionImposed := .yes
      underlyingRightBreachedAlone := .yes
      purposeProfile := .pluralityUlteriorPredominant
    }).verdict)

  -- P30-10 Kavala v. Turkey (Art. 18 + Art. 5 § 1(c) solely ulterior political purpose -> .viol)
  let p10 := pilotRowJson "P30-10" "001-199515" "M3" "Art. 18 + Art. 5" "reading_parametric_16" 0
    (m3Rs.map fun r => (Echr.Reasoning.DerogationAbuseDefeasible.evalArt18UlteriorPurpose r {
      underlyingRight := some .art5Liberty
      restrictionImposed := .yes
      underlyingRightBreachedAlone := .yes
      purposeProfile := .singleUlteriorPurpose
    }).verdict)

  -- P30-11 Broniowski v. Poland [GC] (Rule 61 pilot judgment structural systemic defect -> reading-independent direct eval .sat)
  let p11 := pilotRowJson "P30-11" "001-61828" "M4" "Art. 46 · Rule 61" "reading_independent_direct" 0
    [Echr.Reasoning.RemediesExecutionDefeasible.evalRule61PilotJudgment
      Echr.Reasoning.RemediesExecutionDefeasible.broniowskiPilotCase]

  -- P30-12 Jeronovics v. Latvia [GC] (Art. 37 § 2 restoration denied -> reading-independent direct eval .viol)
  let p12 := pilotRowJson "P30-12" "001-165032" "M4" "Art. 37 § 2" "reading_independent_direct" 0
    [Echr.Reasoning.RemediesExecutionDefeasible.evalArt37Restoration
      Echr.Reasoning.RemediesExecutionDefeasible.jeronovicsRestorationCase]

  -- P30-13 Ilgar Mammadov v. Azerbaijan [GC] (Art. 46 § 4 infringement -> .viol)
  let p13 := pilotRowJson "P30-13" "001-193543" "M4" "Art. 46 § 4" "reading_parametric_16" 0
    (m4Rs.map fun r => Echr.Reasoning.RemediesExecutionDefeasible.evalArt46_4Infringement r
      Echr.Reasoning.RemediesExecutionDefeasible.ilgarMammadovExecution)

  -- P30-14 Bouyid v. Belgium [GC] (police slap in custody -> diverges between standard threshold and Bouyid strict dignity)
  let p14 := pilotRowJson "P30-14" "001-157670" "M5" "Art. 3" "reading_parametric_16" 2
    (m5Rs.map fun r => Echr.Reasoning.Articles2to4Defeasible.evalArt3Substantive r {
      treatmentClass := .belowMinimumSeverity
      stateAttribution := .yes
      inStateCustodyOrPoliceControl := .yes
      unnecessaryPhysicalForceByStateAgent := .yes
    })

  -- P30-15 Oneryildiz v. Turkey [GC] (known real & immediate lethal methane risk -> reading-independent direct eval .viol)
  let p15 := pilotRowJson "P30-15" "001-67614" "M5" "Art. 2 (Osman duty)" "reading_independent_direct" 0
    [Echr.Reasoning.Articles2to4Defeasible.evalArt2OsmanPreventiveDuty {
      realAndImmediateRiskToLife := .yes
      authoritiesKnewOrOughtToHaveKnown := .yes
      reasonableMeasuresTaken := .no
      imposesDisproportionateBurden := .no
    }]

  -- P30-16 S.M. v. Croatia [GC] (§§ 324-346: underlying conduct not conclusively established -> .unknown; procedural failure -> .viol)
  let p16 := pilotRowJson "P30-16" "001-203503" "M5" "Art. 4 (procedural)" "reading_parametric_16" 1
    (m5Rs.map fun r => Echr.Reasoning.Articles2to4Defeasible.evalArt4 r {
      substantive := {
        conduct := .forcedProstitutionOrExploitation
        conductFactuallyEstablished := .unknown
        directStatePerpetrationOrComplicity := .no
        privateActorConduct := .yes
      }
      traffickingPositive := {
        adequateLegislativeCriminalisation := .yes
        realAndImmediateRiskToIndividual := .no
        authoritiesKnewOrOughtToHaveKnown := .no
        operationalProtectionMeasuresTaken := .yes
        credibleSuspicionOrArguableClaim := .yes
        effectiveOfficialInvestigation := .no
      }
    })

  -- P30-17 Soering v. UK [Plenary] (proposed extradition to real Art. 3 death-row risk -> reading-independent direct eval .viol)
  let p17 := pilotRowJson "P30-17" "001-57619" "M5" "Art. 3 (non-refoulement)" "reading_independent_direct" 0
    [Echr.Reasoning.Articles2to4Defeasible.evalArt3NonRefoulement {
      removalOrExtraditionContemplated := .yes
      removalStatus := .proposedPendingExecution
      substantialGroundsRealRiskArt3 := .yes
    }]

  -- P30-18 Guzzardi v. Italy [Plenary] (island confinement without Art. 5 § 1(a)-(f) ground -> .viol)
  let p18 := pilotRowJson "P30-18" "001-57498" "M6" "Art. 5 § 1" "reading_parametric_16" 0
    (m6Rs.map fun r => Echr.Reasoning.Article5Defeasible.evalArt5_1 r {
      measure := .clearDeprivation
      validConsent := .no
      ground := .outsideClosedList "preventive_island_confinement"
      lawfulness := Echr.Reasoning.Article5Defeasible.fullyLawfulArt5_1
      art5_2 := Echr.Reasoning.Article5Defeasible.compliantArt5_2
      art5_3 := Echr.Reasoning.Article5Defeasible.mckayCase.art5_3
      art5_4 := Echr.Reasoning.Article5Defeasible.compliantArt5_4
      art5_5 := Echr.Reasoning.Article5Defeasible.compliantArt5_5
    })

  -- P30-19 Medvedyev and Others v. France [GC] (high-seas detention without accessible/foreseeable legal basis -> Art. 5 § 1 .viol)
  let p19 := pilotRowJson "P30-19" "001-97979" "M6" "Art. 5 § 1" "reading_parametric_16" 0
    (m6Rs.map fun r => Echr.Reasoning.Article5Defeasible.evalArt5_1 r {
      measure := .clearDeprivation
      validConsent := .no
      ground := Echr.Reasoning.Article5Defeasible.mckayCase.ground
      lawfulness := { Echr.Reasoning.Article5Defeasible.fullyLawfulArt5_1 with
        procedurePrescribedByLaw := .no
        qualityOfLawForeseeable := .no }
      art5_2 := Echr.Reasoning.Article5Defeasible.compliantArt5_2
      art5_3 := Echr.Reasoning.Article5Defeasible.mckayCase.art5_3
      art5_4 := Echr.Reasoning.Article5Defeasible.compliantArt5_4
      art5_5 := Echr.Reasoning.Article5Defeasible.compliantArt5_5
    })

  -- P30-20 Buzadji v. Moldova [GC] (remand on reasonable suspicion alone without relevant & sufficient reasons -> .viol)
  let p20 := pilotRowJson "P30-20" "001-164928" "M6" "Art. 5 § 3" "reading_parametric_16" 0
    (m6Rs.map fun r => Echr.Reasoning.Article5Defeasible.evalArticle5 r
      Echr.Reasoning.Article5Defeasible.buzadjiCase)

  -- P30-21 Ibrahim and Others v. UK [GC] (urgent compelling public-safety reasons delaying lawyer for applicants 1-3, overall fairness preserved -> .sat)
  let p21 := pilotRowJson "P30-21" "001-166680" "M7" "Art. 6 §§ 1, 3(c)" "reading_parametric_16" 0
    (m7Rs.map fun r => Echr.Reasoning.Articles6and7Defeasible.evalArt6OverallFairnessAndLawyer r {
      privilegeAgainstSelfIncrimination := .yes
      lawyerAccessRestricted := .yes
      compellingReasonsForRestriction := .yes
      irretrievablePrejudiceCaused := .no
      strictScrutinyStateDemonstratedOverallFairness := .yes
      overallFairnessAssessed := .yes
    })

  -- P30-22 Yuksel Yalcinkaya v. Turkiye [GC] (2023: unforeseeable automatic presumption under Art. 7 § 1 -> .viol)
  let p22 := pilotRowJson "P30-22" "001-227636" "M7" "Art. 7 § 1" "reading_parametric_16" 0
    (m7Rs.map fun r => Echr.Reasoning.Articles6and7Defeasible.evalArt7 r {
      criminalConvictionOrPenaltyImposed := .yes
      offenceDefinedByNationalOrIntlLawAtCommission := .yes
      offenceAccessibleAndForeseeableAtCommission := .no
      retroactiveExtensionByAnalogy := .yes
      penaltyApplicableAtCommission := 75
      penaltyImposed := 75
    })

  -- P30-23 Gudmundur Andri Astradsson v. Iceland [GC] (manifest breach of fundamental appointment rule without domestic redress -> .viol)
  let p23 := pilotRowJson "P30-23" "001-206582" "M7" "Art. 6 § 1 (tribunal by law)" "reading_parametric_16" 0
    (m7Rs.map fun r => Echr.Reasoning.Articles6and7Defeasible.evalArt6TribunalEstablishedByLaw r {
      statutoryLegalBasisExists := .yes
      manifestBreachOfDomesticLaw := .yes
      compatibleWithObjectAndPurposeArt6 := .no
      breachPertainsToFundamentalRule := .yes
      effectiveDomesticReviewAndRedress := .no
    })

  -- P30-24 Big Brother Watch v. UK [GC] (2021: bulk interception lacking end-to-end safeguards -> .viol)
  let p24 := pilotRowJson "P30-24" "001-210077" "M8" "Art. 8 (bulk interception)" "reading_parametric_16" 8
    (m8Rs.map fun r => Echr.Reasoning.Articles8to11Defeasible.evalArt8 r {
      limb := .correspondence
      obligationKind := .negativeInterference
      withinProtectedScope := .yes
      interferenceOrStateFailure := .yes
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      surveillanceProfile := .bulkInterception
      bulkEndToEndSafeguards := .no
      invokedAim := .nationalSecurity
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateOrFairBalance := .yes
    })

  -- P30-25 Demir and Baykara v. Turkey [GC] (§ 107: municipal civil servants are NOT "administration of the State")
  let p25 := pilotRowJson "P30-25" "001-89558" "M8" "Art. 11" "reading_parametric_16" 1
    (m8Rs.map fun r => Echr.Reasoning.Articles8to11Defeasible.evalArt11 r {
      activityKind := .tradeUnionAndCollectiveBargaining
      specialCategory := .ordinaryCivilian
      destroysEssenceOfRight := true
      interference := .yes
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .preventionOfDisorderOrCrime
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .no
      proportionateMeasure := .no
    })

  -- P30-26 Delfi AS v. Estonia [GC] (intermediary liability for manifestly unlawful third-party hate speech -> .sat)
  let p26 := pilotRowJson "P30-26" "001-155105" "M8" "Art. 10 (intermediary)" "reading_parametric_16" 0
    (m8Rs.map fun r => Echr.Reasoning.Articles8to11Defeasible.evalArt10 r {
      speechCategory := .intermediaryPlatformLiability {
        contextManifestlyUnlawfulHateOrViolence := .yes
        intermediaryPreventiveMeasuresInsufficient := .yes
        actualAuthorLiabilityUnfeasible := .yes
        sanctionModerateNotChilling := .yes
      }
      interference := .yes
      domesticLegalBasis := .yes
      lawAccessibleAndForeseeable := .yes
      invokedAim := .protectionOfReputationOrRightsOfOthers
      aimFactuallyGenuine := .yes
      pressingSocialNeed := .yes
      proportionateMeasure := .yes
      publicWatchdogCompellingReasonsShown := .unknown
    })

  -- P30-28 Kudla v. Poland [GC] (arguable Art. 6 length-of-proceedings claim with no effective remedy -> reading-independent direct eval .viol)
  let p28 := pilotRowJson "P30-28" "001-58920" "M9" "Art. 13" "reading_independent_direct" 0
    [Echr.Reasoning.Articles13_14_ProtocolsDefeasible.evalArt13 {
      arguableConventionClaim := .yes
      substantiveViolationEstablished := .yes
      remedyEffectiveInLaw := .no
      remedyEffectiveInPractice := .no
      capableOfProvidingRedress := .no
    }]

  -- P30-30 N.D. and N.T. v. Spain [GC] (Melilla border pushback with genuine lawful entry access + own culpable conduct -> splits 8 vs 8)
  let p30 := pilotRowJson "P30-30" "001-201353" "M9" "P4 Art. 4" "reading_parametric_16" 0
    (m9Rs.map fun r => Echr.Reasoning.Articles13_14_ProtocolsDefeasible.evalP4Art4 r {
      protocolBinding := .boundAtRelevantDate
      isAlien := .yes
      stateJurisdictionExercised := .yes
      expulsionOrPushbackOccurred := .yes
      collectiveMeasureOrGroupNexus := .yes
      genuineIndividualisedExamination := .no
      genuineEffectiveAccessToLawfulEntry := .yes
      noCogentReasonsAttributableToStatePreventingLegalEntry := .yes
      lackOfIndividualDecisionDueToOwnCulpableConduct := .yes
    })

  [
    p01, p02, p03, p04, p05, p06, p08, p09, p10, p11, p12, p13,
    p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p28, p30
  ]

def buildPilot30Json : String :=
  let rows := buildPilot30Rows
  "{\n" ++
  "  \"source\": \"lake exe echr pilot30\",\n" ++
  "  \"inScopeEvaluatedCases\": " ++ toString rows.length ++ ",\n" ++
  "  \"results\": [\n" ++
  String.intercalate ",\n" rows ++ "\n" ++
  "  ]\n" ++
  "}"

-- ============================================================================
-- 4. Independent 100-Case Pan-European HUDOC Benchmark (`lake exe echr pilot100`)
-- ============================================================================

private def pilot100M1Rows : List String :=
  let rs := Echr.Reasoning.JurisdictionAttributionDefeasible.allJurisdictionReadings
  let cR := Echr.Reasoning.JurisdictionAttributionDefeasible.r_strasbourg
  let evalA1 (inp : Echr.Reasoning.JurisdictionAttributionDefeasible.Art1Input) :=
    (Echr.Reasoning.JurisdictionAttributionDefeasible.evalArt1Jurisdiction cR inp,
     rs.map fun r => Echr.Reasoning.JurisdictionAttributionDefeasible.evalArt1Jurisdiction r inp)
  let evalComp (inp : Echr.Reasoning.JurisdictionAttributionDefeasible.CompetenceInput) :=
    (Echr.Reasoning.JurisdictionAttributionDefeasible.evalFullCompetence cR inp,
     rs.map fun r => Echr.Reasoning.JurisdictionAttributionDefeasible.evalFullCompetence r inp)
  -- P100-031 Assanidze v. Georgia [GC] (territorial jurisdiction over autonomous region -> .sat)
  let (c31, v31) := evalComp Echr.Reasoning.JurisdictionAttributionDefeasible.assanidzeScenario
  let r31 := pilotRowJsonWithCanon "P100-031" "001-61875" "M1" "Art. 1 (territorial)" "reading_parametric_16" c31 v31
  -- P100-032 Ilascu and Others v. Moldova and Russia [GC] (restricted metropolitan control positive duty -> .sat)
  let (c32, v32) := evalComp Echr.Reasoning.JurisdictionAttributionDefeasible.ilascuMoldovaScenario
  let r32 := pilotRowJsonWithCanon "P100-032" "001-61886" "M1" "Art. 1 (positive duty)" "reading_parametric_16" c32 v32
  -- P100-033 Jaloud v. the Netherlands [GC] (checkpoint physical authority in Iraq -> .sat)
  let (c33, v33) := evalA1 Echr.Reasoning.JurisdictionAttributionDefeasible.jaloudArt1Scenario
  let r33 := pilotRowJsonWithCanon "P100-033" "001-148367" "M1" "Art. 1 (checkpoint)" "reading_parametric_16" c33 v33
  -- P100-034 Hassan v. the United Kingdom [GC] (custody in Iraq military camp -> Art. 1 jurisdiction .sat)
  let hassanInp : Echr.Reasoning.JurisdictionAttributionDefeasible.Art1Input := {
    location := .extraterritorial
    withinEspaceJuridique := false
    physicalCustodyDetention := .yes
  }
  let (c34, v34) := evalA1 hassanInp
  let r34 := pilotRowJsonWithCanon "P100-034" "001-146501" "M1" "Art. 1 (custody)" "reading_parametric_16" c34 v34
  -- P100-035 Silih v. Slovenia [GC] (detachable procedural Art. 2 obligation after critical date -> .sat)
  let r35 := pilotRowJsonWithCanon "P100-035" "001-92142" "M1" "Art. 35 § 3(a) (ratione temporis)" "reading_parametric_16"
    (Echr.Reasoning.JurisdictionAttributionDefeasible.evalRationeTemporis cR ⟨1993, 5, 19⟩ Echr.Reasoning.JurisdictionAttributionDefeasible.silihTemporisScenario)
    (rs.map fun r => Echr.Reasoning.JurisdictionAttributionDefeasible.evalRationeTemporis r ⟨1993, 5, 19⟩ Echr.Reasoning.JurisdictionAttributionDefeasible.silihTemporisScenario)
  -- P100-036 Janowiec and Others v. Russia [GC] (pre-1950 Katyn massacre outside temporal jurisdiction -> .viol)
  let r36 := pilotRowJsonWithCanon "P100-036" "001-127684" "M1" "Art. 35 § 3(a) (ratione temporis)" "reading_parametric_16"
    (Echr.Reasoning.JurisdictionAttributionDefeasible.evalRationeTemporis cR ⟨1940, 4, 15⟩ Echr.Reasoning.JurisdictionAttributionDefeasible.janowiecTemporisScenario)
    (rs.map fun r => Echr.Reasoning.JurisdictionAttributionDefeasible.evalRationeTemporis r ⟨1940, 4, 15⟩ Echr.Reasoning.JurisdictionAttributionDefeasible.janowiecTemporisScenario)
  -- P100-037 Avotins v. Latvia [GC] (Brussels I mutual recognition under Bosphorus presumption -> .sat)
  let avotinsInp : Echr.Reasoning.JurisdictionAttributionDefeasible.BosphorusInput := {
    strictIoMembershipObligation := true
    stateHadDiscretion := .no
    ioSupervisoryMachineryFullyDeployed := .yes
    ioEquivalentProtection := .yes
    manifestDeficiency := .no
  }
  let r37 := pilotRowJsonWithCanon "P100-037" "001-163114" "M1" "Art. 1 (Bosphorus)" "reading_parametric_16"
    (Echr.Reasoning.JurisdictionAttributionDefeasible.evalBosphorusScrutiny cR avotinsInp)
    (rs.map fun r => Echr.Reasoning.JurisdictionAttributionDefeasible.evalBosphorusScrutiny r avotinsInp)
  -- P100-038 M.N. and Others v. Belgium [GC] (embassy humanitarian visa applications outside Art. 1 jurisdiction -> .viol)
  let (c38, v38) := evalA1 Echr.Reasoning.JurisdictionAttributionDefeasible.mnVBelgiumEmbassyScenario
  let r38 := pilotRowJsonWithCanon "P100-038" "001-202468" "M1" "Art. 1 (diplomatic)" "reading_parametric_16" c38 v38
  [r31, r32, r33, r34, r35, r36, r37, r38]

private def pilot100M2Rows : List String :=
  let rs := Echr.Reasoning.AdmissibilityDefeasible.allReadings
  let cR := Echr.Reasoning.AdmissibilityDefeasible.canonicalReading
  -- P100-039 Vuckovic and Others v. Serbia [GC] (§§ 82-85, 91: discrimination complaint not raised in substance)
  let vuckovicInp : Echr.Reasoning.AdmissibilityDefeasible.AdmissibilityCase := {
    effectiveRemedyExists := .yes
    structurallyIneffective := .no
    exhaustedInSubstance := .no
    compliedWithFormalRules := .yes
  }
  let r39 := pilotRowJsonWithCanon "P100-039" "001-142199" "M2" "Art. 35 § 1 (exhaustion)" "reading_parametric_16"
    (Echr.Reasoning.AdmissibilityDefeasible.evalExhaustion cR vuckovicInp)
    (rs.map fun r => Echr.Reasoning.AdmissibilityDefeasible.evalExhaustion r vuckovicInp)
  -- P100-040 Roman Zakharov v. Russia [GC] (secret surveillance legislation potential victim status -> .sat)
  let zakharovInp : Echr.Reasoning.AdmissibilityDefeasible.AdmissibilityCase := {
    victimCategory := .potentialVictim
    potentialVictimDemonstrated := .yes
    victimStatusSubstantiated := .yes
  }
  let r40 := pilotRowJsonWithCanon "P100-040" "001-159324" "M2" "Art. 34 (secret surveillance)" "reading_parametric_16"
    (Echr.Reasoning.AdmissibilityDefeasible.evalArt34Standing cR zakharovInp)
    (rs.map fun r => Echr.Reasoning.AdmissibilityDefeasible.evalArt34Standing r zakharovInp)
  -- P100-041 Scordino v. Italy (No. 1) [GC] (EVALUATIVE: domestic breach acknowledged, redress adequacy left .unknown -> .undet)
  let v41 := Echr.Reasoning.AdmissibilityDefeasible.evalScordinoVictimRetention .yes .unknown
  let r41 := pilotRowJsonWithCanon "P100-041" "001-72925" "M2" "Art. 34 (victim redress)" "reading_independent_direct" v41 [v41]
  -- P100-042 Mocanu and Others v. Romania [GC] (§§ 1, 281-283: Stoica application date 2008-06-25)
  let mocanuInp : Echr.Reasoning.AdmissibilityDefeasible.AdmissibilityCase := {
    continuingSituation := .yes
    dueDiligenceRequired := true
    dueDiligenceExercised := .yes
    applicationDate := ⟨2008, 6, 25⟩
    examinationDate := ⟨2014, 9, 17⟩
  }
  let r42 := pilotRowJsonWithCanon "P100-042" "001-146540" "M2" "Art. 35 § 1 (continuing)" "reading_parametric_16"
    (Echr.Reasoning.AdmissibilityDefeasible.evalTimeLimit cR mocanuInp)
    (rs.map fun r => Echr.Reasoning.AdmissibilityDefeasible.evalTimeLimit r mocanuInp)
  -- P100-044 Gherghina v. Romania [GC] (dec.) (available domestic judicial remedies not exhausted -> .viol)
  let gherghinaInp : Echr.Reasoning.AdmissibilityDefeasible.AdmissibilityCase := {
    effectiveRemedyExists := .yes
    structurallyIneffective := .no
    exhaustedInSubstance := .no
    compliedWithFormalRules := .no
  }
  let r44 := pilotRowJsonWithCanon "P100-044" "001-157408" "M2" "Art. 35 § 1 (exhaustion)" "reading_parametric_16"
    (Echr.Reasoning.AdmissibilityDefeasible.evalExhaustion cR gherghinaInp)
    (rs.map fun r => Echr.Reasoning.AdmissibilityDefeasible.evalExhaustion r gherghinaInp)
  -- P100-046 Harkins v. UK [GC] (dec.) (EVALUATIVE: prior examination yes, relevant new info left .unknown -> .undet)
  let harkinsInp : Echr.Reasoning.AdmissibilityDefeasible.AdmissibilityCase := {
    isAnonymousToCourt := .no
    alreadyExaminedByCourt := .yes
    matterSubstantiallySame := .yes
    containsRelevantNewInfo := .unknown
  }
  let v46 := Echr.Reasoning.AdmissibilityDefeasible.evalArt35_2 harkinsInp
  let r46 := pilotRowJsonWithCanon "P100-046" "001-175502" "M2" "Art. 35 § 2(b)" "reading_independent_direct" v46 [v46]
  [r39, r40, r41, r42, r44, r46]

private def pilot100M3Rows : List String :=
  let rs := Echr.Reasoning.DerogationAbuseDefeasible.allDerogationAbuseReadings
  let cR := Echr.Reasoning.DerogationAbuseDefeasible.r_strasbourgGC
  -- P100-047 Lawless v. Ireland (No. 3) (Art. 15 valid emergency derogation with short notice delay -> splits across strict notice!)
  let lawless3Inp : Echr.Reasoning.DerogationAbuseDefeasible.Art15Input := {
    targetRight := .art5Liberty
    publicEmergencyThreateningNation := .yes
    isTimeOfWar := .no
    deathsFromLawfulActsOfWarIHL := .no
    involvesDeathPenalty := .no
    strictlyRequiredByExigencies := .yes
    unjustifiablyDiscriminatory := .no
    consistentWithOtherIntlLaw := .yes
    noticeToSecretaryGeneral := .shortExcusedDelay
  }
  let r47 := pilotRowJsonWithCanon "P100-047" "001-57518" "M3" "Art. 15" "reading_parametric_16"
    (Echr.Reasoning.DerogationAbuseDefeasible.evalArt15Derogation cR lawless3Inp).verdict
    (rs.map fun r => (Echr.Reasoning.DerogationAbuseDefeasible.evalArt15Derogation r lawless3Inp).verdict)
  -- P100-048 Brannigan and McBride v. UK (Art. 15 derogation for extended detention -> .sat)
  let branniganInp : Echr.Reasoning.DerogationAbuseDefeasible.Art15Input := {
    targetRight := .art5Liberty
    publicEmergencyThreateningNation := .yes
    isTimeOfWar := .no
    deathsFromLawfulActsOfWarIHL := .no
    involvesDeathPenalty := .no
    strictlyRequiredByExigencies := .yes
    unjustifiablyDiscriminatory := .no
    consistentWithOtherIntlLaw := .yes
    noticeToSecretaryGeneral := .promptAndComplete
  }
  let r48 := pilotRowJsonWithCanon "P100-048" "001-57819" "M3" "Art. 15" "reading_parametric_16"
    (Echr.Reasoning.DerogationAbuseDefeasible.evalArt15Derogation cR branniganInp).verdict
    (rs.map fun r => (Echr.Reasoning.DerogationAbuseDefeasible.evalArt15Derogation r branniganInp).verdict)
  -- P100-049 Piermont v. France (Art. 16 cannot justify restricting MEP's political expression -> splits on Piermont scope!)
  let piermontInp : Echr.Reasoning.DerogationAbuseDefeasible.Art16Input := {
    invokedRight := .art10Expression
    applicantIsAlien := .yes
    applicantIsEuCitizen := .yes
    applicantIsMep := .yes
    politicalActivityLinkedToEuElectionsOrTerritory := .yes
    activityIsPolitical := .yes
    directlyAffectsPoliticalProcess := .yes
    art18PurposeProfile := .solelyPrescribedPurpose
  }
  let r49 := pilotRowJsonWithCanon "P100-049" "001-57925" "M3" "Art. 16" "reading_parametric_16"
    (Echr.Reasoning.DerogationAbuseDefeasible.evalArt16AlienPoliticalRestriction cR piermontInp)
    (rs.map fun r => Echr.Reasoning.DerogationAbuseDefeasible.evalArt16AlienPoliticalRestriction r piermontInp)
  -- P100-050 Navalnyy v. Russia [GC] (§§ 166, 175-176: episodes 5 & 6 single ulterior purpose without plurality analysis, Art. 18 + Art. 5/11)
  let navalnyyInp : Echr.Reasoning.DerogationAbuseDefeasible.Art18Input := {
    underlyingRight := some .art5Liberty
    restrictionImposed := .yes
    underlyingRightBreachedAlone := .yes
    purposeProfile := .singleUlteriorPurpose
  }
  let r50 := pilotRowJsonWithCanon "P100-050" "001-187605" "M3" "Art. 18 + Art. 5 / Art. 11" "reading_parametric_16"
    (Echr.Reasoning.DerogationAbuseDefeasible.evalArt18UlteriorPurpose cR navalnyyInp).verdict
    (rs.map fun r => (Echr.Reasoning.DerogationAbuseDefeasible.evalArt18UlteriorPurpose r navalnyyInp).verdict)
  -- P100-051 Garaudy v. France (dec.) (Art. 17 Holocaust denial aimed at destruction of rights -> .viol bar applies)
  let garaudyInp : Echr.Reasoning.DerogationAbuseDefeasible.Art17Input := {
    invokedRight := .art10Expression
    conductLevel := .aimedAtDestructionOfRights
    invokedRightUsedToCarryOutOrJustifyDestruction := .yes
  }
  let r51 := pilotRowJsonWithCanon "P100-051" "001-23829" "M3" "Art. 17" "reading_parametric_16"
    (Echr.Reasoning.DerogationAbuseDefeasible.evalArt17AbuseOfRights cR garaudyInp)
    (rs.map fun r => Echr.Reasoning.DerogationAbuseDefeasible.evalArt17AbuseOfRights r garaudyInp)
  -- P100-052 Norwood v. UK (dec.) (Art. 17 vehement attack against religious group incompatible with Convention values -> .viol bar applies)
  let norwoodInp : Echr.Reasoning.DerogationAbuseDefeasible.Art17Input := {
    invokedRight := .art10Expression
    conductLevel := .aimedAtDestructionOfRights
    invokedRightUsedToCarryOutOrJustifyDestruction := .yes
  }
  let r52 := pilotRowJsonWithCanon "P100-052" "001-67632" "M3" "Art. 17" "reading_parametric_16"
    (Echr.Reasoning.DerogationAbuseDefeasible.evalArt17AbuseOfRights cR norwoodInp)
    (rs.map fun r => Echr.Reasoning.DerogationAbuseDefeasible.evalArt17AbuseOfRights r norwoodInp)
  [r47, r48, r49, r50, r51, r52]

private def pilot100M4Rows : List String :=
  let rs := Echr.Reasoning.RemediesExecutionDefeasible.allReadings
  let cR := Echr.Reasoning.RemediesExecutionDefeasible.r_orthodox
  -- P100-053 Paladi v. Moldova [GC] (Rule 39 interim measure non-compliance violates Art. 34 -> .viol)
  let r53 := pilotRowJsonWithCanon "P100-053" "001-91702" "M4" "Art. 34 · Rule 39" "reading_parametric_16"
    (Echr.Reasoning.RemediesExecutionDefeasible.evalRule39Compliance cR Echr.Reasoning.RemediesExecutionDefeasible.paladiCase)
    (rs.map fun r => Echr.Reasoning.RemediesExecutionDefeasible.evalRule39Compliance r Echr.Reasoning.RemediesExecutionDefeasible.paladiCase)
  -- P100-054 Tahsin Acar v. Turkey [GC] (defective unilateral declaration rejected -> .viol strike-out refused)
  let r54 := pilotRowJsonWithCanon "P100-054" "001-61076" "M4" "Art. 37 § 1(c) · Rule 62A" "reading_parametric_16"
    (Echr.Reasoning.RemediesExecutionDefeasible.evalArt37StrikeOut cR Echr.Reasoning.RemediesExecutionDefeasible.tahsinAcarCase)
    (rs.map fun r => Echr.Reasoning.RemediesExecutionDefeasible.evalArt37StrikeOut r Echr.Reasoning.RemediesExecutionDefeasible.tahsinAcarCase)
  -- P100-055 Yuriy Nikolayevich Ivanov v. Ukraine (Rule 61 pilot judgment on structural non-enforcement -> .sat pilot conditions met)
  let ivanovInp : Echr.Reasoning.RemediesExecutionDefeasible.Rule61PilotJudgmentInput := {
    structuralOrSystemicProblem := .yes
    partiesViewsSought := .yes
    operativeMeasuresIdentified := .yes
    cloneApplicationsAdjourned := true
    stateCompliedWithPilot := .no
  }
  let v55 := Echr.Reasoning.RemediesExecutionDefeasible.evalRule61PilotJudgment ivanovInp
  let r55 := pilotRowJsonWithCanon "P100-055" "001-95032" "M4" "Art. 46 · Rule 61" "reading_independent_direct" v55 [v55]
  -- P100-057 Torreggiani and Others v. Italy (Rule 61 pilot judgment on systemic prison overcrowding -> .sat pilot conditions met)
  let torreggianiInp : Echr.Reasoning.RemediesExecutionDefeasible.Rule61PilotJudgmentInput := {
    structuralOrSystemicProblem := .yes
    partiesViewsSought := .yes
    operativeMeasuresIdentified := .yes
    cloneApplicationsAdjourned := true
    stateCompliedWithPilot := .yes
  }
  let v57 := Echr.Reasoning.RemediesExecutionDefeasible.evalRule61PilotJudgment torreggianiInp
  let r57 := pilotRowJsonWithCanon "P100-057" "001-115937" "M4" "Art. 46 · Rule 61" "reading_independent_direct" v57 [v57]
  [r53, r54, r55, r57]

private def pilot100M5Rows : List String :=
  let rs := Echr.Reasoning.Articles2to4Defeasible.allReadings
  let cR := Echr.Reasoning.Articles2to4Defeasible.canonicalStrasbourgReading
  -- P100-059 Osman v. UK [GC] (§ 121: knowledge threshold fails; reasonableMeasuresTaken left .unknown so it does not short-circuit!)
  let v59 := Echr.Reasoning.Articles2to4Defeasible.evalArt2OsmanPreventiveDuty {
    realAndImmediateRiskToLife := .unknown
    authoritiesKnewOrOughtToHaveKnown := .no
    reasonableMeasuresTaken := .unknown
    imposesDisproportionateBurden := .no
  }
  let r59 := pilotRowJsonWithCanon "P100-059" "001-58257" "M5" "Art. 2 (Osman)" "reading_independent_direct" v59 [v59]
  -- (P100-060 Makaratzis v. Greece [GC] moved to outside_current_model_scope: §§ 67, 71-72 Art. 2 § 1 regulatory framework without examining § 2)
  -- P100-061 Selmouni v. France [GC] (severe police custody beatings classified as torture -> .viol across all 16 readings)
  let selmouniInp : Echr.Reasoning.Articles2to4Defeasible.Art3SubstantiveInput := {
    treatmentClass := .torture
    stateAttribution := .yes
    inStateCustodyOrPoliceControl := .yes
    unnecessaryPhysicalForceByStateAgent := .yes
  }
  let r61 := pilotRowJsonWithCanon "P100-061" "001-58287" "M5" "Art. 3 (torture)" "reading_parametric_16"
    (Echr.Reasoning.Articles2to4Defeasible.evalArt3Substantive cR selmouniInp)
    (rs.map fun r => Echr.Reasoning.Articles2to4Defeasible.evalArt3Substantive r selmouniInp)
  -- P100-062 Gafgen v. Germany [GC] (threat of torture to locate kidnapped child; ticking-bomb pleaded -> absolute Art. 3 .viol)
  let gafgenInp : Echr.Reasoning.Articles2to4Defeasible.Art3SubstantiveInput := {
    treatmentClass := .inhumanTreatmentOrPunishment
    stateAttribution := .yes
    inStateCustodyOrPoliceControl := .yes
    counterTerrorismOrTickingBombPleaded := true
    proportionalityBalancingPleaded := true
  }
  let r62 := pilotRowJsonWithCanon "P100-062" "001-99015" "M5" "Art. 3 (absolute)" "reading_parametric_16"
    (Echr.Reasoning.Articles2to4Defeasible.evalArt3Substantive cR gafgenInp)
    (rs.map fun r => Echr.Reasoning.Articles2to4Defeasible.evalArt3Substantive r gafgenInp)
  -- P100-063 Saadi v. Italy [GC] (expulsion to real Art. 3 risk despite terrorism/national security -> absolute .viol)
  let v63 := Echr.Reasoning.Articles2to4Defeasible.evalArt3NonRefoulement {
    removalOrExtraditionContemplated := .yes
    removalStatus := .proposedPendingExecution
    substantialGroundsRealRiskArt3 := .yes
    nationalSecurityThreat := true
    terrorismConvictionOrSuspicion := true
  }
  let r63 := pilotRowJsonWithCanon "P100-063" "001-85276" "M5" "Art. 3 (non-refoulement)" "reading_independent_direct" v63 [v63]
  -- P100-064 Chahal v. UK [GC] (deportation to real Art. 3 risk despite national security -> absolute .viol)
  let v64 := Echr.Reasoning.Articles2to4Defeasible.evalArt3NonRefoulement {
    removalOrExtraditionContemplated := .yes
    removalStatus := .proposedPendingExecution
    substantialGroundsRealRiskArt3 := .yes
    nationalSecurityThreat := true
    applicantDangerousness := true
  }
  let r64 := pilotRowJsonWithCanon "P100-064" "001-58004" "M5" "Art. 3 (non-refoulement)" "reading_independent_direct" v64 [v64]
  -- P100-065 Ireland v. UK [Plenary] (§§ 166-168: five techniques in police custody; severity threshold left evaluative -> .undet)
  let irelandInp : Echr.Reasoning.Articles2to4Defeasible.Art3SubstantiveInput := {
    treatmentClass := .evaluativeUnresolved
    stateAttribution := .yes
    inStateCustodyOrPoliceControl := .yes
    unnecessaryPhysicalForceByStateAgent := .no
    publicEmergencyArt15Pleaded := true
  }
  let r65 := pilotRowJsonWithCanon "P100-065" "001-57506" "M5" "Art. 3 (threshold)" "reading_parametric_16"
    (Echr.Reasoning.Articles2to4Defeasible.evalArt3Substantive cR irelandInp)
    (rs.map fun r => Echr.Reasoning.Articles2to4Defeasible.evalArt3Substantive r irelandInp)
  -- P100-066 Rantsev v. Cyprus and Russia (Cyprus §§ 290, 294-298, 300: criminal law adequate § 290, operational protection failure §§ 294-298, investigation not examined separately § 300)
  let rantsevCyprusInp : Echr.Reasoning.Articles2to4Defeasible.Art4CaseInput := {
    substantive := {
      conduct := .humanTrafficking
      conductFactuallyEstablished := .yes
      directStatePerpetrationOrComplicity := .no
      privateActorConduct := .yes
    }
    traffickingPositive := {
      adequateLegislativeCriminalisation := .yes
      realAndImmediateRiskToIndividual := .yes
      authoritiesKnewOrOughtToHaveKnown := .yes
      operationalProtectionMeasuresTaken := .no
      credibleSuspicionOrArguableClaim := .yes
      effectiveOfficialInvestigation := .unknown
    }
  }
  let r66 := pilotRowJsonWithCanon "P100-066" "001-96549" "M5" "Art. 4 (trafficking, CYP)" "reading_parametric_16"
    (Echr.Reasoning.Articles2to4Defeasible.evalArt4 cR rantsevCyprusInp)
    (rs.map fun r => Echr.Reasoning.Articles2to4Defeasible.evalArt4 r rantsevCyprusInp)
  -- P100-067 Siliadin v. France (domestic servitude without adequate criminal-law protection -> .viol)
  let siliadinInp : Echr.Reasoning.Articles2to4Defeasible.Art4CaseInput := {
    substantive := {
      conduct := .servitude_4_1
      conductFactuallyEstablished := .yes
      directStatePerpetrationOrComplicity := .no
      privateActorConduct := .yes
    }
    traffickingPositive := {
      adequateLegislativeCriminalisation := .no
      realAndImmediateRiskToIndividual := .no
      authoritiesKnewOrOughtToHaveKnown := .no
      operationalProtectionMeasuresTaken := .yes
      credibleSuspicionOrArguableClaim := .yes
      effectiveOfficialInvestigation := .yes
    }
  }
  let r67 := pilotRowJsonWithCanon "P100-067" "001-69891" "M5" "Art. 4 (servitude)" "reading_parametric_16"
    (Echr.Reasoning.Articles2to4Defeasible.evalArt4 cR siliadinInp)
    (rs.map fun r => Echr.Reasoning.Articles2to4Defeasible.evalArt4 r siliadinInp)
  [r59, r61, r62, r63, r64, r65, r66, r67]

private def pilot100M6Rows : List String :=
  let rs := Echr.Reasoning.Article5Defeasible.allReadings
  let cR := Echr.Reasoning.Article5Defeasible.defaultReading
  -- P100-069 Saadi v. UK [GC] (Art. 5 § 1(f) short asylum detention without strict necessity -> splits 8 vs 8, canonical .sat)
  let r69 := pilotRowJsonWithCanon "P100-069" "001-84709" "M6" "Art. 5 § 1(f)" "reading_parametric_16"
    (Echr.Reasoning.Article5Defeasible.evalArt5_1 cR Echr.Reasoning.Article5Defeasible.saadiVUkCase)
    (rs.map fun r => Echr.Reasoning.Article5Defeasible.evalArt5_1 r Echr.Reasoning.Article5Defeasible.saadiVUkCase)
  -- P100-070 McKay v. UK [GC] (§§ 48-50: 36 hours before magistrate empowered to review lawfulness & release -> .sat)
  let mckayPilotCase : Echr.Reasoning.Article5Defeasible.Article5Case := {
    Echr.Reasoning.Article5Defeasible.mckayCase with
    art5_3 := { Echr.Reasoning.Article5Defeasible.mckayCase.art5_3 with hoursBeforeOfficer := some 36 }
  }
  let r70 := pilotRowJsonWithCanon "P100-070" "001-77177" "M6" "Art. 5 § 3" "reading_parametric_16"
    (Echr.Reasoning.Article5Defeasible.evalArt5_3 cR mckayPilotCase)
    (rs.map fun r => Echr.Reasoning.Article5Defeasible.evalArt5_3 r mckayPilotCase)
  -- P100-071 Amuur v. France (airport transit-zone holding without foreseeable domestic legal framework -> .viol)
  let amuurCase : Echr.Reasoning.Article5Defeasible.Article5Case := {
    measure := .clearDeprivation
    validConsent := .no
    ground := .groundF_immigrationExtradition (.preventUnauthorisedEntry .yes)
    lawfulness := { Echr.Reasoning.Article5Defeasible.fullyLawfulArt5_1 with
      procedurePrescribedByLaw := .no
      qualityOfLawForeseeable := .no }
    art5_2 := Echr.Reasoning.Article5Defeasible.compliantArt5_2
    art5_3 := Echr.Reasoning.Article5Defeasible.mckayCase.art5_3
    art5_4 := Echr.Reasoning.Article5Defeasible.compliantArt5_4
    art5_5 := Echr.Reasoning.Article5Defeasible.compliantArt5_5
  }
  let r71 := pilotRowJsonWithCanon "P100-071" "001-57988" "M6" "Art. 5 § 1(f)" "reading_parametric_16"
    (Echr.Reasoning.Article5Defeasible.evalArt5_1 cR amuurCase)
    (rs.map fun r => Echr.Reasoning.Article5Defeasible.evalArt5_1 r amuurCase)
  -- P100-072 Winterwerp v. the Netherlands (Art. 5 § 1(e) unsound mind satisfied -> .sat on § 1)
  let r72 := pilotRowJsonWithCanon "P100-072" "001-57597" "M6" "Art. 5 § 1(e)" "reading_parametric_16"
    (Echr.Reasoning.Article5Defeasible.evalArt5_1 cR Echr.Reasoning.Article5Defeasible.winterwerpCase)
    (rs.map fun r => Echr.Reasoning.Article5Defeasible.evalArt5_1 r Echr.Reasoning.Article5Defeasible.winterwerpCase)
  -- P100-073 De Wilde, Ooms and Versyp v. Belgium [Plenary] (vagrancy detention lacking judicial Art. 5 § 4 review -> .viol)
  let deWildeCase : Echr.Reasoning.Article5Defeasible.Article5Case := {
    measure := .clearDeprivation
    validConsent := .no
    ground := .groundE_socialMedical (.vagrant .yes)
    lawfulness := Echr.Reasoning.Article5Defeasible.fullyLawfulArt5_1
    art5_2 := Echr.Reasoning.Article5Defeasible.compliantArt5_2
    art5_3 := Echr.Reasoning.Article5Defeasible.mckayCase.art5_3
    art5_4 := {
      accessibleJudicialCourt := .no
      reviewCoversLawfulnessSubstantively := .no
      adversarialAndEqualityOfArms := .no
      powerToOrderBindingRelease := .no
      decidedSpeedily := .no
    }
    art5_5 := Echr.Reasoning.Article5Defeasible.compliantArt5_5
  }
  let r73 := pilotRowJsonWithCanon "P100-073" "001-57606" "M6" "Art. 5 § 4" "reading_parametric_16"
    (Echr.Reasoning.Article5Defeasible.evalArt5_4 cR deWildeCase)
    (rs.map fun r => Echr.Reasoning.Article5Defeasible.evalArt5_4 r deWildeCase)
  -- P100-074 Labita v. Italy [GC] (§§ 24, 171-174: post-acquittal overnight administrative delay after 00:25 until ~08:30 -> Art. 5 § 1 .viol)
  let labitaCase : Echr.Reasoning.Article5Defeasible.Article5Case := {
    measure := .clearDeprivation
    validConsent := .no
    ground := .outsideClosedList "post_acquittal_administrative_delay"
    lawfulness := { Echr.Reasoning.Article5Defeasible.fullyLawfulArt5_1 with procedurePrescribedByLaw := .no }
    art5_2 := Echr.Reasoning.Article5Defeasible.compliantArt5_2
    art5_3 := Echr.Reasoning.Article5Defeasible.mckayCase.art5_3
    art5_4 := Echr.Reasoning.Article5Defeasible.compliantArt5_4
    art5_5 := Echr.Reasoning.Article5Defeasible.compliantArt5_5
  }
  let r74 := pilotRowJsonWithCanon "P100-074" "001-58559" "M6" "Art. 5 § 1" "reading_parametric_16"
    (Echr.Reasoning.Article5Defeasible.evalArt5_1 cR labitaCase)
    (rs.map fun r => Echr.Reasoning.Article5Defeasible.evalArt5_1 r labitaCase)
  -- P100-075 Denis and Irvine v. Belgium [GC] (§§ 123-179: dedicated Art. 5 § 1(e) persistent mental disorder after legislative reform)
  let denisIrvineCase : Echr.Reasoning.Article5Defeasible.Article5Case := {
    measure := .clearDeprivation
    validConsent := .no
    ground := .groundE_socialMedical (.unsoundMind {
      stage := .continuedDetention
      reliableObjectiveMedicalExpertise := .yes
      kindOrDegreeWarrantingCompulsoryConfinement := .yes
      persistenceOfDisorder := .yes
      urgentEmergencyAdmissionPendingPromptMedicalExam := .no
    })
    lawfulness := Echr.Reasoning.Article5Defeasible.fullyLawfulArt5_1
    art5_2 := Echr.Reasoning.Article5Defeasible.compliantArt5_2
    art5_3 := Echr.Reasoning.Article5Defeasible.mckayCase.art5_3
    art5_4 := Echr.Reasoning.Article5Defeasible.compliantArt5_4
    art5_5 := Echr.Reasoning.Article5Defeasible.compliantArt5_5
  }
  let r75 := pilotRowJsonWithCanon "P100-075" "001-210363" "M6" "Art. 5 § 1(e)" "reading_parametric_16"
    (Echr.Reasoning.Article5Defeasible.evalArt5_1 cR denisIrvineCase)
    (rs.map fun r => Echr.Reasoning.Article5Defeasible.evalArt5_1 r denisIrvineCase)
  -- P100-076 Khlaifia and Others v. Italy [GC] (Lampedusa detention lacking statutory legal basis -> Art. 5 § 1 .viol)
  let khlaifiaCase : Echr.Reasoning.Article5Defeasible.Article5Case := {
    measure := .clearDeprivation
    validConsent := .no
    ground := .groundF_immigrationExtradition (.preventUnauthorisedEntry .yes)
    lawfulness := { Echr.Reasoning.Article5Defeasible.fullyLawfulArt5_1 with
      procedurePrescribedByLaw := .no
      qualityOfLawForeseeable := .no }
    art5_2 := Echr.Reasoning.Article5Defeasible.compliantArt5_2
    art5_3 := Echr.Reasoning.Article5Defeasible.mckayCase.art5_3
    art5_4 := Echr.Reasoning.Article5Defeasible.compliantArt5_4
    art5_5 := Echr.Reasoning.Article5Defeasible.compliantArt5_5
  }
  let r76 := pilotRowJsonWithCanon "P100-076" "001-170054" "M6" "Art. 5 § 1(f)" "reading_parametric_16"
    (Echr.Reasoning.Article5Defeasible.evalArt5_1 cR khlaifiaCase)
    (rs.map fun r => Echr.Reasoning.Article5Defeasible.evalArt5_1 r khlaifiaCase)
  [r69, r70, r71, r72, r73, r74, r75, r76]

private def uncertaintyToVerdict : UncertaintyItem → Verdict
  | .missingFact c => Verdict.mkMissing c
  | .openTexture k => Verdict.mkOpenTexture k

private def ruleAppToVerdict : RuleApplicability → Verdict
  | .applicable => Verdict.mkSat
  | .inapplicablePrereq c => Verdict.mkViol c
  | .defeatedByException c => Verdict.mkViol c
  | .undetermined h t => t.foldl (fun acc u => acc.and (uncertaintyToVerdict u)) (uncertaintyToVerdict h)

private def pilot100M7Rows : List String :=
  let rs := Echr.Reasoning.Articles6and7Defeasible.allReadings
  let cR := Echr.Reasoning.Articles6and7Defeasible.r_canonical
  -- P100-077 Engel and Others v. the Netherlands [Plenary] (autonomous criminal charge via severe military committal -> .sat criminal limb engaged)
  let engelInp : Echr.Reasoning.Articles6and7Defeasible.Art6CriminalLimbInput := {
    domesticClassificationCriminal := .no
    ruleOfGeneralApplication := .no
    punitiveAndDeterrentPurpose := .yes
    potentialPenaltySevere := .yes
  }
  let r77 := pilotRowJsonWithCanon "P100-077" "001-57479" "M7" "Art. 6 § 1 (Engel)" "reading_parametric_16"
    (ruleAppToVerdict (Echr.Reasoning.Articles6and7Defeasible.evalArt6CriminalLimb cR engelInp))
    (rs.map fun r => ruleAppToVerdict (Echr.Reasoning.Articles6and7Defeasible.evalArt6CriminalLimb r engelInp))
  -- P100-078 Jussila v. Finland [GC] (tax surcharge of punitive & deterrent nature -> Art. 6 criminal limb engaged .sat)
  let jussilaInp : Echr.Reasoning.Articles6and7Defeasible.Art6CriminalLimbInput := {
    domesticClassificationCriminal := .no
    ruleOfGeneralApplication := .yes
    punitiveAndDeterrentPurpose := .yes
    potentialPenaltySevere := .no
  }
  let r78 := pilotRowJsonWithCanon "P100-078" "001-78135" "M7" "Art. 6 § 1 (Jussila)" "reading_parametric_16"
    (ruleAppToVerdict (Echr.Reasoning.Articles6and7Defeasible.evalArt6CriminalLimb cR jussilaInp))
    (rs.map fun r => ruleAppToVerdict (Echr.Reasoning.Articles6and7Defeasible.evalArt6CriminalLimb r jussilaInp))
  -- P100-079 Vilho Eskelinen and Others v. Finland [GC] (civil servants have domestic court access -> Art. 6 civil limb applies .sat)
  let eskelinenInp : Echr.Reasoning.Articles6and7Defeasible.Art6CivilLimbInput := {
    arguableRightInDomesticLaw := .yes
    genuineAndSeriousDispute := .yes
    outcomeDirectlyDecisive := .yes
    rightHasAutonomousCivilCharacter := .yes
    isCivilServantDispute := true
    domesticLawExcludesCourtAccess := .no
    exclusionObjectivelyJustifiedInStateInterest := .no
  }
  let v79 := ruleAppToVerdict (Echr.Reasoning.Articles6and7Defeasible.evalArt6CivilLimb eskelinenInp)
  let r79 := pilotRowJsonWithCanon "P100-079" "001-80249" "M7" "Art. 6 § 1 (Eskelinen)" "reading_independent_direct" v79 [v79]
  -- P100-080 Allen v. UK [GC] (linked post-acquittal compensation refusal did not impute guilt -> .sat no Art. 6 § 2 breach)
  let v80 := Echr.Reasoning.Articles6and7Defeasible.evalArt6PresumptionOfInnocence {
    burdenOfProofAndReasonablePresumptions := .yes
    noPrematureOfficialDeclarationOfGuilt := .yes
    linkedPostAcquittalOrDiscontinuanceImputation := .no
  }
  let r80 := pilotRowJsonWithCanon "P100-080" "001-122859" "M7" "Art. 6 § 2 (Allen)" "reading_independent_direct" v80 [v80]
  -- P100-081 Beuze v. Belgium [GC] (blanket statutory ban on lawyer at police questioning without compelling reasons -> .viol)
  let beuzeInp : Echr.Reasoning.Articles6and7Defeasible.OverallFairnessInput := {
    privilegeAgainstSelfIncrimination := .yes
    lawyerAccessRestricted := .yes
    compellingReasonsForRestriction := .no
    irretrievablePrejudiceCaused := .yes
    strictScrutinyStateDemonstratedOverallFairness := .no
    overallFairnessAssessed := .yes
  }
  let r81 := pilotRowJsonWithCanon "P100-081" "001-187802" "M7" "Art. 6 §§ 1, 3(c)" "reading_parametric_16"
    (Echr.Reasoning.Articles6and7Defeasible.evalArt6OverallFairnessAndLawyer cR beuzeInp)
    (rs.map fun r => Echr.Reasoning.Articles6and7Defeasible.evalArt6OverallFairnessAndLawyer r beuzeInp)
  -- P100-082 Kononov v. Latvia [GC] (§ 39: 1 yr 8 mos = 20 mos sentence; §§ 185-245: 1944 war crimes defined & foreseeable under customary intl law -> .sat)
  let kononovInp : Echr.Reasoning.Articles6and7Defeasible.Art7Input := {
    criminalConvictionOrPenaltyImposed := .yes
    offenceDefinedByNationalOrIntlLawAtCommission := .yes
    offenceAccessibleAndForeseeableAtCommission := .yes
    retroactiveExtensionByAnalogy := .no
    penaltyApplicableAtCommission := 20
    penaltyImposed := 20
    art7_2Category := .warCrimeUnderCustomaryIntlLaw
    art7_2ForeseeableAtCommission := .yes
  }
  let r82 := pilotRowJsonWithCanon "P100-082" "001-98669" "M7" "Art. 7 § 1" "reading_parametric_16"
    (Echr.Reasoning.Articles6and7Defeasible.evalArt7 cR kononovInp)
    (rs.map fun r => Echr.Reasoning.Articles6and7Defeasible.evalArt7 r kononovInp)
  -- P100-083 Del Rio Prada v. Spain [GC] (retroactive Parot doctrine redefining remission of penalty -> .viol Art. 7)
  let delRioInp : Echr.Reasoning.Articles6and7Defeasible.Art7Input := {
    criminalConvictionOrPenaltyImposed := .yes
    offenceDefinedByNationalOrIntlLawAtCommission := .yes
    offenceAccessibleAndForeseeableAtCommission := .yes
    penaltyApplicableAtCommission := 30
    penaltyImposed := 30
    retroactivePenaltyRedefinitionDetrimental := .yes
  }
  let r83 := pilotRowJsonWithCanon "P100-083" "001-127697" "M7" "Art. 7 § 1" "reading_parametric_16"
    (Echr.Reasoning.Articles6and7Defeasible.evalArt7 cR delRioInp)
    (rs.map fun r => Echr.Reasoning.Articles6and7Defeasible.evalArt7 r delRioInp)
  -- P100-084 Schatschaschwili v. Germany [GC] (decisive untested absent witnesses without sufficient counterbalancing -> .viol)
  let v84 := Echr.Reasoning.Articles6and7Defeasible.evalArt6WitnessExamination {
    absentOrUntestedWitnessUsed := .yes
    goodReasonForWitnessAbsence := .yes
    evidenceSoleDecisiveOrSignificant := .yes
    sufficientCounterbalancingFactors := .no
    defenceWitnessEqualityRespected := .yes
  }
  let r84 := pilotRowJsonWithCanon "P100-084" "001-159566" "M7" "Art. 6 §§ 1, 3(d)" "reading_independent_direct" v84 [v84]
  [r77, r78, r79, r80, r81, r82, r83, r84]

private def pilot100M8Rows : List String :=
  let rs := Echr.Reasoning.Articles8to11Defeasible.allReadings
  let cR := Echr.Reasoning.Articles8to11Defeasible.r_orthodox
  -- P100-085 Handyside v. UK [Plenary] (EVALUATIVE: morals margin proportionality left .unknown -> .undet)
  let handysideInp : Echr.Reasoning.Articles8to11Defeasible.Art10Input := {
    speechCategory := .artisticOrAcademic
    interference := .yes
    domesticLegalBasis := .yes
    lawAccessibleAndForeseeable := .yes
    invokedAim := .protectionOfHealthOrMorals
    aimFactuallyGenuine := .yes
    pressingSocialNeed := .unknown
    proportionateMeasure := .unknown
  }
  let r85 := pilotRowJsonWithCanon "P100-085" "001-57499" "M8" "Art. 10 (morals)" "reading_parametric_16"
    (Echr.Reasoning.Articles8to11Defeasible.evalArt10 cR handysideInp)
    (rs.map fun r => Echr.Reasoning.Articles8to11Defeasible.evalArt10 r handysideInp)
  -- P100-086 Sunday Times v. UK (No. 1) [Plenary] (EVALUATIVE: pressing social need left .unknown -> .undet)
  let sundayTimesInp : Echr.Reasoning.Articles8to11Defeasible.Art10Input := {
    speechCategory := .politicalOrPublicInterestPress
    interference := .yes
    priorRestraintOrChillingCriminalSanction := true
    domesticLegalBasis := .yes
    lawAccessibleAndForeseeable := .yes
    invokedAim := .maintainingAuthorityImpartialityOfJudiciary
    aimFactuallyGenuine := .yes
    pressingSocialNeed := .unknown
    proportionateMeasure := .unknown
    publicWatchdogCompellingReasonsShown := .unknown
  }
  let r86 := pilotRowJsonWithCanon "P100-086" "001-57584" "M8" "Art. 10 (press)" "reading_parametric_16"
    (Echr.Reasoning.Articles8to11Defeasible.evalArt10 cR sundayTimesInp)
    (rs.map fun r => Echr.Reasoning.Articles8to11Defeasible.evalArt10 r sundayTimesInp)
  -- P100-087 Goodwin v. UK [GC] (EVALUATIVE: necessity, proportionality & compelling reasons left .unknown -> .undet)
  let goodwinInp : Echr.Reasoning.Articles8to11Defeasible.Art10Input := {
    speechCategory := .politicalOrPublicInterestPress
    interference := .yes
    priorRestraintOrChillingCriminalSanction := true
    domesticLegalBasis := .yes
    lawAccessibleAndForeseeable := .yes
    invokedAim := .protectionOfReputationOrRightsOfOthers
    aimFactuallyGenuine := .yes
    pressingSocialNeed := .unknown
    proportionateMeasure := .unknown
    publicWatchdogCompellingReasonsShown := .unknown
  }
  let r87 := pilotRowJsonWithCanon "P100-087" "001-57974" "M8" "Art. 10 (sources)" "reading_parametric_16"
    (Echr.Reasoning.Articles8to11Defeasible.evalArt10 cR goodwinInp)
    (rs.map fun r => Echr.Reasoning.Articles8to11Defeasible.evalArt10 r goodwinInp)
  -- P100-088 Magyar Helsinki Bizottsag v. Hungary [GC] (EVALUATIVE: 4 access criteria met, necessity left .unknown -> .undet)
  let helsinkiInp : Echr.Reasoning.Articles8to11Defeasible.Art10Input := {
    speechCategory := .publicInterestAccessToInformation {
      purposeOfRequestContributesToPublicDebate := .yes
      natureOfInfoMeetsPublicInterestTest := .yes
      roleOfApplicantSocialWatchdog := .yes
      informationReadyAndAvailable := .yes
    }
    interference := .yes
    domesticLegalBasis := .yes
    lawAccessibleAndForeseeable := .yes
    invokedAim := .protectionOfReputationOrRightsOfOthers
    aimFactuallyGenuine := .yes
    pressingSocialNeed := .unknown
    proportionateMeasure := .unknown
  }
  let r88 := pilotRowJsonWithCanon "P100-088" "001-167828" "M8" "Art. 10 (access)" "reading_parametric_16"
    (Echr.Reasoning.Articles8to11Defeasible.evalArt10 cR helsinkiInp)
    (rs.map fun r => Echr.Reasoning.Articles8to11Defeasible.evalArt10 r helsinkiInp)
  -- P100-089 Kudrevicius and Others v. Lithuania [GC] (EVALUATIVE: necessity & proportionality left .unknown -> .undet)
  let kudreviciusInp : Echr.Reasoning.Articles8to11Defeasible.Art11Input := {
    activityKind := .peacefulAssembly
    applicantPeacefulIntentAndConduct := .yes
    applicantIncitementToViolence := .no
    sporadicViolenceByOthers := .no
    interference := .yes
    domesticLegalBasis := .yes
    lawAccessibleAndForeseeable := .yes
    invokedAim := .preventionOfDisorderOrCrime
    aimFactuallyGenuine := .yes
    pressingSocialNeed := .unknown
    proportionateMeasure := .unknown
    punitiveDispersalForMinorDisruption := false
  }
  let r89 := pilotRowJsonWithCanon "P100-089" "001-158200" "M8" "Art. 11" "reading_parametric_16"
    (Echr.Reasoning.Articles8to11Defeasible.evalArt11 cR kudreviciusInp)
    (rs.map fun r => Echr.Reasoning.Articles8to11Defeasible.evalArt11 r kudreviciusInp)
  -- P100-090 Eweida and Others v. UK (EVALUATIVE: workplace cross restriction, proportionality left .unknown -> .undet)
  let eweidaInp : Echr.Reasoning.Articles8to11Defeasible.Art9Input := {
    dimension := .forumExternum .observance
    cogencySeriousnessCohesion := .yes
    interferenceOrCoercion := .yes
    domesticLegalBasis := .yes
    lawAccessibleAndForeseeable := .yes
    invokedAim := .protectionOfRightsAndFreedomsOfOthers
    aimFactuallyGenuine := .yes
    pressingSocialNeed := .unknown
    proportionateMeasure := .unknown
    concreteThirdPartyHarmShown := .no
  }
  let r90 := pilotRowJsonWithCanon "P100-090" "001-115881" "M8" "Art. 9" "reading_parametric_16"
    (Echr.Reasoning.Articles8to11Defeasible.evalArt9 cR eweidaInp)
    (rs.map fun r => Echr.Reasoning.Articles8to11Defeasible.evalArt9 r eweidaInp)
  -- P100-091 S. and Marper v. UK [GC] (EVALUATIVE: § 99 quality-of-law undecided, necessity & balance left .unknown -> .undet)
  let marperInp : Echr.Reasoning.Articles8to11Defeasible.Art8Input := {
    limb := .privateLife
    obligationKind := .negativeInterference
    withinProtectedScope := .yes
    interferenceOrStateFailure := .yes
    domesticLegalBasis := .yes
    lawAccessibleAndForeseeable := .unknown
    invokedAim := .preventionOfDisorderOrCrime
    aimFactuallyGenuine := .yes
    pressingSocialNeed := .unknown
    proportionateOrFairBalance := .unknown
  }
  let r91 := pilotRowJsonWithCanon "P100-091" "001-90051" "M8" "Art. 8 (biometrics)" "reading_parametric_16"
    (Echr.Reasoning.Articles8to11Defeasible.evalArt8 cR marperInp)
    (rs.map fun r => Echr.Reasoning.Articles8to11Defeasible.evalArt8 r marperInp)
  -- P100-092 Von Hannover v. Germany (No. 2) [GC] (EVALUATIVE: §§ 109-113 five criteria, sanction left .unknown, margin .unknown -> .undet)
  let vh2Inp : Echr.Reasoning.Articles8to11Defeasible.HorizontalConflictInput := {
    actorAndCaseLabel := "VonHannover2_GC"
    art8PrivacyClaimEngaged := .yes
    art10ExpressionClaimEngaged := .yes
    domesticCourtsAppliedVonHannoverBalancing := .yes
    domesticBalanceFavoured := .favouredArt10Expression
    domesticBalanceWithinStrasbourgMargin := .unknown
    criteria := {
      contributionToPublicInterestDebate := .yes
      notorietyAndSubjectMatter := .yes
      priorConductOfPersonConcerned := .yes
      methodOfObtainingInformationAndVeracity := .yes
      contentFormAndConsequencesOfPublication := .yes
      severityOfSanctionImposed := .unknown
    }
  }
  let r92 := pilotRowJsonWithCanon "P100-092" "001-109029" "M8" "Art. 8 / Art. 10" "reading_parametric_16"
    (Echr.Reasoning.Articles8to11Defeasible.evalArt8Art10HorizontalConflict cR vh2Inp)
    (rs.map fun r => Echr.Reasoning.Articles8to11Defeasible.evalArt8Art10HorizontalConflict r vh2Inp)
  -- P100-093 Cumpana and Mazare v. Romania [GC] (EVALUATIVE: proportionality & compelling reasons left .unknown -> .undet)
  let cumpanaInp : Echr.Reasoning.Articles8to11Defeasible.Art10Input := {
    speechCategory := .politicalOrPublicInterestPress
    interference := .yes
    priorRestraintOrChillingCriminalSanction := true
    domesticLegalBasis := .yes
    lawAccessibleAndForeseeable := .yes
    invokedAim := .protectionOfReputationOrRightsOfOthers
    aimFactuallyGenuine := .yes
    pressingSocialNeed := .unknown
    proportionateMeasure := .unknown
    publicWatchdogCompellingReasonsShown := .unknown
  }
  let r93 := pilotRowJsonWithCanon "P100-093" "001-67816" "M8" "Art. 10 (sanction)" "reading_parametric_16"
    (Echr.Reasoning.Articles8to11Defeasible.evalArt10 cR cumpanaInp)
    (rs.map fun r => Echr.Reasoning.Articles8to11Defeasible.evalArt10 r cumpanaInp)
  [r85, r86, r87, r88, r89, r90, r91, r92, r93]

private def pilot100M9Rows : List String :=
  let rs := Echr.Reasoning.Articles13_14_ProtocolsDefeasible.allReadings
  let cR := Echr.Reasoning.Articles13_14_ProtocolsDefeasible.canonicalReading
  -- P100-095 Sporrong and Lonnroth v. Sweden [Plenary] (EVALUATIVE: fair balance left .unknown -> .undet)
  let sporrongInp : Echr.Reasoning.Articles13_14_ProtocolsDefeasible.P1Art1Input := {
    protocolBinding := .boundAtRelevantDate
    possessionExists := .yes
    interference := .yes
    rule := .firstRulePeacefulEnjoyment
    providedForByLaw := .yes
    lawAccessibleAndForeseeable := .yes
    inPublicOrGeneralInterest := .yes
    fairBalanceAchieved := .unknown
  }
  let r95 := pilotRowJsonWithCanon "P100-095" "001-57580" "M9" "P1 Art. 1" "reading_parametric_16"
    (Echr.Reasoning.Articles13_14_ProtocolsDefeasible.evalP1Art1 cR sporrongInp)
    (rs.map fun r => Echr.Reasoning.Articles13_14_ProtocolsDefeasible.evalP1Art1 r sporrongInp)
  -- P100-096 James and Others v. UK [Plenary] (EVALUATIVE: compensation reasonableness & fair balance left .unknown -> .undet)
  let jamesInp : Echr.Reasoning.Articles13_14_ProtocolsDefeasible.P1Art1Input := {
    protocolBinding := .boundAtRelevantDate
    possessionExists := .yes
    interference := .yes
    rule := .secondRuleDeprivation
    providedForByLaw := .yes
    lawAccessibleAndForeseeable := .yes
    inPublicOrGeneralInterest := .yes
    ownerIsForeignNational := .no
    compensationReasonablyRelated := .unknown
    fairBalanceAchieved := .unknown
  }
  let r96 := pilotRowJsonWithCanon "P100-096" "001-57507" "M9" "P1 Art. 1" "reading_parametric_16"
    (Echr.Reasoning.Articles13_14_ProtocolsDefeasible.evalP1Art1 cR jamesInp)
    (rs.map fun r => Echr.Reasoning.Articles13_14_ProtocolsDefeasible.evalP1Art1 r jamesInp)
  -- P100-097 Sejdic and Finci v. Bosnia and Herzegovina [GC] (NON-CIRCULAR: proportionality & veryWeightyReasons left .unknown; structural exclusive ethnic bar independently yields .viol under P12 Art. 1!)
  let sejdicInp : Echr.Reasoning.Articles13_14_ProtocolsDefeasible.Protocol12Art1Input := {
    protocolBinding := .boundAtRelevantDate
    rightSetForthByDomesticLawOrPublicAuthority := .yes
    withinConventionAmbit := .yes
    facts := {
      ground := .race
      form := .directAnalogous
      analogousSituationsTreatedDifferently := .yes
      exclusiveOrDecisiveEthnicRacialBasis := .yes
      legitimateAim := .unknown
      reasonableRelationshipOfProportionality := .unknown
      veryWeightyReasons := .unknown
    }
  }
  let r97 := pilotRowJsonWithCanon "P100-097" "001-96491" "M9" "P12 Art. 1 (Presidency)" "reading_parametric_16"
    (Echr.Reasoning.Articles13_14_ProtocolsDefeasible.evalProtocol12Art1 cR sejdicInp)
    (rs.map fun r => Echr.Reasoning.Articles13_14_ProtocolsDefeasible.evalProtocol12Art1 r sejdicInp)
  -- P100-098 Garib v. the Netherlands [GC] (EVALUATIVE: P4 Art. 2 § 4 proportionality left .unknown -> .undet)
  let garibInp : Echr.Reasoning.Articles13_14_ProtocolsDefeasible.P4Art2Input := {
    protocolBinding := .boundAtRelevantDate
    right := .movementAndResidenceP4Art2_1
    lawfullyWithinTerritory := .yes
    interference := .yes
    domesticLegalBasis := .yes
    lawAccessibleAndForeseeable := .yes
    invokedAim := .publicInterestInParticularArea
    restrictedToParticularArea := true
    aimFactuallyGenuine := .yes
    pressingSocialNeed := .no
    proportionateMeasure := .unknown
  }
  let v98 := Echr.Reasoning.Articles13_14_ProtocolsDefeasible.evalP4Art2 garibInp
  let r98 := pilotRowJsonWithCanon "P100-098" "001-177406" "M9" "P4 Art. 2 § 4" "reading_independent_direct" v98 [v98]
  -- P100-099 De Souza Ribeiro v. France [GC] (EVALUATIVE: practical effectiveness & redress capability left .unknown -> .undet)
  let v99 := Echr.Reasoning.Articles13_14_ProtocolsDefeasible.evalArt13 {
    arguableConventionClaim := .yes
    substantiveViolationEstablished := .no
    remedyEffectiveInLaw := .yes
    remedyEffectiveInPractice := .unknown
    capableOfProvidingRedress := .unknown
  }
  let r99 := pilotRowJsonWithCanon "P100-099" "001-115498" "M9" "Art. 13 + Art. 8" "reading_independent_direct" v99 [v99]
  -- P100-100 Hirst v. UK (No. 2) [GC] (NON-CIRCULAR: proportionate left .unknown; blanket automatic disenfranchisement independently yields .viol!)
  let hirstInp : Echr.Reasoning.Articles13_14_ProtocolsDefeasible.P1Art3Input := {
    protocolBinding := .boundAtRelevantDate
    concernsLegislature := .yes
    restrictionOnVotingOrCandidacy := .yes
    blanketAutomaticDisenfranchisement := .yes
    lawfulAndNonArbitrary := .yes
    legitimateAim := .yes
    proportionate := .unknown
  }
  let v100 := Echr.Reasoning.Articles13_14_ProtocolsDefeasible.evalP1Art3 hirstInp
  let r100 := pilotRowJsonWithCanon "P100-100" "001-70442" "M9" "P1 Art. 3" "reading_independent_direct" v100 [v100]
  [r95, r96, r97, r98, r99, r100]

def buildPilot100Json : String :=
  let rows :=
    buildPilot30Rows ++
    pilot100M1Rows ++ pilot100M2Rows ++ pilot100M3Rows ++
    pilot100M4Rows ++ pilot100M5Rows ++ pilot100M6Rows ++
    pilot100M7Rows ++ pilot100M8Rows ++ pilot100M9Rows
  "{\n" ++
  "  \"source\": \"lake exe echr pilot100\",\n" ++
  "  \"inScopeEvaluatedCases\": " ++ toString rows.length ++ ",\n" ++
  "  \"results\": [\n" ++
  String.intercalate ",\n" rows ++ "\n" ++
  "  ]\n" ++
  "}"

-- ============================================================================
-- 5. Exhaustive Lean-Compiled Decision Tables for Interactive Case Tester
--    (`lake exe echr tables` -> 100% zero-drift Lean-to-UI parity)
-- ============================================================================

private def triStr : TriBool → String
  | .yes => "yes"
  | .no => "no"
  | .unknown => "unknown"

private def m5TableRowJson (rem risk : TriBool) (ns em : Bool) : String :=
  let v := Echr.Reasoning.Articles2to4Defeasible.evalArt3NonRefoulement {
    removalOrExtraditionContemplated := rem
    removalStatus := .proposedPendingExecution
    substantialGroundsRealRiskArt3 := risk
    nationalSecurityThreat := ns
    art15EmergencyPleaded := em
  }
  "    {" ++
    "\"removal\": " ++ jsonStr (triStr rem) ++ ", " ++
    "\"realRisk\": " ++ jsonStr (triStr risk) ++ ", " ++
    "\"nationalSecurity\": " ++ jsonBool ns ++ ", " ++
    "\"art15Emergency\": " ++ jsonBool em ++ ", " ++
    "\"status\": " ++ jsonStr (statusStr v.status) ++ ", " ++
    "\"violations\": " ++ jsonStrList v.violations ++ ", " ++
    "\"uncertain\": " ++ jsonStrList (v.uncertain.map uncertainStr) ++
  "}"

private def m6OfficerStr : Echr.Reasoning.Article5Defeasible.Art5_3OfficerKind → String
  | .judge => "judge"
  | .independentJudicialOfficer => "judicial_officer"
  | .prosecutorWhoMayLaterProsecute => "prosecutor"
  | .executiveOrPoliceOfficer => "executive"
  | _ => "none"

private def m6TableRowJson (hrs : Nat)
    (off : Echr.Reasoning.Article5Defeasible.Art5_3OfficerKind)
    (canRelease autoRev : TriBool) : String :=
  let rs := Echr.Reasoning.Article5Defeasible.allReadings
  let cR := Echr.Reasoning.Article5Defeasible.defaultReading
  let base := Echr.Reasoning.Article5Defeasible.mckayCase
  let c : Echr.Reasoning.Article5Defeasible.Article5Case := {
    base with
    art5_3 := {
      base.art5_3 with
      officer := off
      hoursBeforeOfficer := some hrs
      promptnessInIntermediateWindow := .unknown
      unjustifiedAvoidableDelay := .no
      automaticReviewWithoutDetaineeApplication := autoRev
      officerHasPowerToOrderRelease := canRelease
      independentOfExecutiveAndParties :=
        match off with
        | .judge | .independentJudicialOfficer => .yes
        | _ => .no
    }
  }
  let canonV := Echr.Reasoning.Article5Defeasible.evalArt5_3 cR c
  let vs := rs.map fun r => Echr.Reasoning.Article5Defeasible.evalArt5_3 r c
  let satN := vs.countP (fun v => v.status == .sat)
  let violN := vs.countP (fun v => v.status == .viol)
  let undetN := vs.countP (fun v => v.status == .undet)
  let confN := vs.countP (fun v => v.status == .conf)
  "    {" ++
    "\"hours\": " ++ toString hrs ++ ", " ++
    "\"officer\": " ++ jsonStr (m6OfficerStr off) ++ ", " ++
    "\"powerToRelease\": " ++ jsonStr (triStr canRelease) ++ ", " ++
    "\"automaticReview\": " ++ jsonStr (triStr autoRev) ++ ", " ++
    "\"canonicalStatus\": " ++ jsonStr (statusStr canonV.status) ++ ", " ++
    "\"counts\": {\"sat\": " ++ toString satN ++ ", \"viol\": " ++ toString violN ++
      ", \"undet\": " ++ toString undetN ++ ", \"conf\": " ++ toString confN ++ "}, " ++
    "\"canonicalViolations\": " ++ jsonStrList canonV.violations ++ ", " ++
    "\"canonicalUncertain\": " ++ jsonStrList (canonV.uncertain.map uncertainStr) ++
  "}"

private def m8ObjectiveLockRowJson (art : String) (aimKey : String)
    (aim : Echr.Reasoning.Articles8to11Defeasible.CandidateLegitimateAim)
    (claimedProp : TriBool) : String :=
  let rs := Echr.Reasoning.Articles8to11Defeasible.allReadings
  let cR := Echr.Reasoning.Articles8to11Defeasible.r_orthodox
  let (canonV, vs) :=
    if art == "Art.9" then
      let inp : Echr.Reasoning.Articles8to11Defeasible.Art9Input := {
        dimension := .forumExternum .practice
        cogencySeriousnessCohesion := .yes
        interferenceOrCoercion := .yes
        domesticLegalBasis := .yes
        lawAccessibleAndForeseeable := .yes
        invokedAim := aim
        aimFactuallyGenuine := .yes
        pressingSocialNeed := claimedProp
        proportionateMeasure := claimedProp
        concreteThirdPartyHarmShown := claimedProp
        concreteSafetyOrHealthRisk := claimedProp
      }
      (Echr.Reasoning.Articles8to11Defeasible.evalArt9ObjectiveOnly cR inp,
       rs.map fun r => Echr.Reasoning.Articles8to11Defeasible.evalArt9ObjectiveOnly r inp)
    else
      let inp : Echr.Reasoning.Articles8to11Defeasible.Art10Input := {
        speechCategory := .artisticOrAcademic
        art17DestructionOfRightsAimed := .no
        broadcastingLicensingMeasure := false
        interference := .yes
        priorRestraintOrChillingCriminalSanction := false
        domesticLegalBasis := .yes
        lawAccessibleAndForeseeable := .yes
        invokedAim := aim
        aimFactuallyGenuine := .yes
        pressingSocialNeed := claimedProp
        proportionateMeasure := claimedProp
        publicWatchdogCompellingReasonsShown := claimedProp
        ulteriorPurposeArt18 := .no
      }
      (Echr.Reasoning.Articles8to11Defeasible.evalArt10ObjectiveOnly cR inp,
       rs.map fun r => Echr.Reasoning.Articles8to11Defeasible.evalArt10ObjectiveOnly r inp)
  let satN := vs.countP (fun v => v.status == .sat)
  let violN := vs.countP (fun v => v.status == .viol)
  let undetN := vs.countP (fun v => v.status == .undet)
  let confN := vs.countP (fun v => v.status == .conf)
  "    {" ++
    "\"article\": " ++ jsonStr art ++ ", " ++
    "\"aim\": " ++ jsonStr aimKey ++ ", " ++
    "\"callerClaimedProportionate\": " ++ jsonStr (triStr claimedProp) ++ ", " ++
    "\"canonicalStatus\": " ++ jsonStr (statusStr canonV.status) ++ ", " ++
    "\"counts\": {\"sat\": " ++ toString satN ++ ", \"viol\": " ++ toString violN ++
      ", \"undet\": " ++ toString undetN ++ ", \"conf\": " ++ toString confN ++ "}, " ++
    "\"canonicalViolations\": " ++ jsonStrList canonV.violations ++ ", " ++
    "\"canonicalUncertain\": " ++ jsonStrList (canonV.uncertain.map uncertainStr) ++
  "}"

def buildTablesJson : String :=
  let tris : List TriBool := [.yes, .no, .unknown]
  let bools : List Bool := [false, true]
  let m5Rows :=
    (tris.flatMap fun rem =>
      tris.flatMap fun risk =>
        bools.flatMap fun ns =>
          bools.map fun em => m5TableRowJson rem risk ns em)
  let m6Hours : List Nat := [24, 36, 72, 120]
  let m6Officers : List Echr.Reasoning.Article5Defeasible.Art5_3OfficerKind :=
    [.judge, .prosecutorWhoMayLaterProsecute, .executiveOrPoliceOfficer]
  let m6Bins : List TriBool := [.yes, .no]
  let m6Rows :=
    (m6Hours.flatMap fun h =>
      m6Officers.flatMap fun off =>
        m6Bins.flatMap fun rel =>
          m6Bins.map fun autoR => m6TableRowJson h off rel autoR)
  let m8Aims : List (String × Echr.Reasoning.Articles8to11Defeasible.CandidateLegitimateAim) := [
    ("nationalSecurity", .nationalSecurity),
    ("healthOrMorals", .protectionOfHealthOrMorals),
    ("unlistedAim", .unlistedAdministrativeOrPoliticalAim)
  ]
  let m8Rows :=
    (["Art.9", "Art.10"].flatMap fun art =>
      m8Aims.flatMap fun (ak, av) =>
        tris.map fun cp => m8ObjectiveLockRowJson art ak av cp)
  let totalVerdicts := m5Rows.length + m6Rows.length * 16 + m8Rows.length * 16
  "{\n" ++
  "  \"source\": \"lake exe echr tables\",\n" ++
  "  \"totalEntries\": " ++ toString (m5Rows.length + m6Rows.length + m8Rows.length) ++ ",\n" ++
  "  \"totalCompiledVerdicts\": " ++ toString totalVerdicts ++ ",\n" ++
  "  \"m5NonRefoulement\": [\n" ++
  String.intercalate ",\n" m5Rows ++ "\n" ++
  "  ],\n" ++
  "  \"m6Art5_3Promptness\": [\n" ++
  String.intercalate ",\n" m6Rows ++ "\n" ++
  "  ],\n" ++
  "  \"m8ObjectiveOnlyLock\": [\n" ++
  String.intercalate ",\n" m8Rows ++ "\n" ++
  "  ]\n" ++
  "}"

end Echr.Export

def main (args : List String) : IO UInt32 := do
  match args with
  | ["verify", "--input", path] =>
    try
      let raw ← IO.FS.readFile path
      match Echr.Verify.runVerifyJson raw with
      | .ok (code, outJson) =>
        IO.println outJson
        return code
      | .error msg =>
        IO.eprintln s!"echr verify error: {msg}"
        return 1
    catch e =>
      IO.eprintln s!"echr verify IO error: {e}"
      return 1
  | ["verify", "--stdin"] =>
    let stdin ← IO.getStdin
    let raw ← stdin.readToEnd
    match Echr.Verify.runVerifyJson raw with
    | .ok (code, outJson) =>
      IO.println outJson
      return code
    | .error msg =>
      IO.eprintln s!"echr verify error: {msg}"
      return 1
  | "verify" :: _ =>
    IO.eprintln "Usage: echr verify (--input <path.json> | --stdin)"
    return 1
  | ["reading-invariance", "--stdin"] =>
    let stdin ← IO.getStdin
    let raw ← stdin.readToEnd
    match Echr.Core.ReadingInvariance.runReadingInvarianceJson raw with
    | .ok (code, outJson) =>
      IO.println outJson
      return code
    | .error msg =>
      IO.eprintln s!"echr reading-invariance error: {msg}"
      return 1
  | ["verify-bundle", "--stdin"] =>
    let stdin ← IO.getStdin
    let raw ← stdin.readToEnd
    match Echr.ClaimBundle.runVerifyBundleJson raw with
    | .ok (code, outJson) =>
      IO.println outJson
      return code
    | .error msg =>
      IO.eprintln s!"echr verify-bundle error: {msg}"
      return 1
  | ["atlas"] =>
    IO.println Echr.Export.buildAtlasJson
    return 0
  | ["golden"] =>
    IO.println Echr.Export.buildGoldenJson
    return 0
  | ["pilot30"] =>
    IO.println Echr.Export.buildPilot30Json
    return 0
  | ["pilot100"] =>
    IO.println Echr.Export.buildPilot100Json
    return 0
  | ["tables"] =>
    IO.println Echr.Export.buildTablesJson
    return 0
  | _ =>
    let chain50 := computeGrounded (makeChainNodes 50) (makeChainEdges 50)
    let cycle20 := computeGrounded (makeChainNodes 20) (makeCycleEdges 20)
    IO.println s!"lean-echr loaded: {coreArticles.length} indexed articles, {explicitTextualCrossRefs.length} explicit textual cross-references, {doctrinalLinkCrossRefs.length} doctrinal links, 9 Level-3 reasoning modules (M1-M9) + Composite + Verify."
    IO.println s!"dung-50-chain(N48={repr (chain50 "N48")}, N49={repr (chain50 "N49")}), dung-20-cycle(N0={repr (cycle20 "N0")})"
    return 0

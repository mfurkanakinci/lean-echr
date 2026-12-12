import Echr

open Echr.Core.Corpus
open Echr.Core.Defeasible
open Echr.Core.Verdict

namespace Echr.AtlasExport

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
  "      \"invariant\": " ++ (if invariant then "true" else "false") ++ ",\n" ++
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

def buildAtlasJson : String :=
  let m1Rs := Echr.Reasoning.JurisdictionAttributionDefeasible.allJurisdictionReadings
  let m6Rs := Echr.Reasoning.Article5Defeasible.allReadings
  let m7Rs := Echr.Reasoning.Articles6and7Defeasible.allReadings
  let m9Rs := Echr.Reasoning.Articles13_14_ProtocolsDefeasible.allReadings

  -- M1 cases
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

  -- M6 cases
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

  -- M7 cases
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

  -- M9 cases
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
    cAustin, cBrogan, cSva,
    cScoppola, cSalduz,
    cAandB, cZolotukhin
  ]
  "{\n" ++
  "  \"source\": \"lake exe echr atlas\",\n" ++
  "  \"readingsPerCase\": 16,\n" ++
  "  \"totalCases\": " ++ toString allCases.length ++ ",\n" ++
  "  \"cases\": [\n" ++
  String.intercalate ",\n" allCases ++ "\n" ++
  "  ]\n" ++
  "}"

end Echr.AtlasExport

def main (args : List String) : IO Unit := do
  match args with
  | ["atlas"] =>
    IO.println Echr.AtlasExport.buildAtlasJson
  | _ =>
    let chain50 := computeGrounded (makeChainNodes 50) (makeChainEdges 50)
    let cycle20 := computeGrounded (makeChainNodes 20) (makeCycleEdges 20)
    IO.println s!"lean-echr loaded: {coreArticles.length} indexed articles, {explicitTextualCrossRefs.length} explicit textual cross-references, {doctrinalLinkCrossRefs.length} doctrinal links, 9 Level-3 reasoning modules (M1-M9)."
    IO.println s!"dung-50-chain(N48={repr (chain50 "N48")}, N49={repr (chain50 "N49")}), dung-20-cycle(N0={repr (cycle20 "N0")})"

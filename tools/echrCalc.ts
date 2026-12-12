// Deterministic TypeScript mirror of Lean 4 Echr.Core.Date, M2 Art. 35 § 1 deadline rules,
// M8/Core closed legitimate-aim lists, and Core/M3/M1 derogability + Art. 18 restrictability.

export interface SimpleDate {
  year: number;
  month: number;
  day: number;
}

export function isLeapYear(y: number): boolean {
  return (y % 4 === 0 && y % 100 !== 0) || y % 400 === 0;
}

export function daysInMonth(y: number, m: number): number {
  switch (m) {
    case 1:
    case 3:
    case 5:
    case 7:
    case 8:
    case 10:
    case 12:
      return 31;
    case 4:
    case 6:
    case 9:
    case 11:
      return 30;
    case 2:
      return isLeapYear(y) ? 29 : 28;
    default:
      return 0;
  }
}

export function isValidDate(d: SimpleDate): boolean {
  return (
    Number.isInteger(d.year) &&
    Number.isInteger(d.month) &&
    Number.isInteger(d.day) &&
    d.year >= 1 &&
    d.month >= 1 &&
    d.month <= 12 &&
    d.day >= 1 &&
    d.day <= daysInMonth(d.year, d.month)
  );
}

export function parseIsoDate(raw: string): SimpleDate | null {
  const m = /^(\d{4})-(\d{2})-(\d{2})$/.exec(raw.trim());
  if (!m) return null;
  const d: SimpleDate = { year: Number(m[1]), month: Number(m[2]), day: Number(m[3]) };
  return isValidDate(d) ? d : null;
}

export function formatIsoDate(d: SimpleDate): string {
  const y = String(d.year).padStart(4, '0');
  const m = String(d.month).padStart(2, '0');
  const day = String(d.day).padStart(2, '0');
  return `${y}-${m}-${day}`;
}

export function dateLe(a: SimpleDate, b: SimpleDate): boolean {
  if (a.year !== b.year) return a.year < b.year;
  if (a.month !== b.month) return a.month < b.month;
  return a.day <= b.day;
}

export function inRange(d: SimpleDate, lo: SimpleDate, hi: SimpleDate): boolean {
  return dateLe(lo, d) && dateLe(d, hi);
}

export function addMonthsChecked(d: SimpleDate, months: number): SimpleDate | null {
  if (!isValidDate(d)) return null;
  const zeroMonth = d.month - 1 + months;
  const newYear = d.year + Math.floor(zeroMonth / 12);
  const newMonth = (zeroMonth % 12) + 1;
  const maxDay = daysInMonth(newYear, newMonth);
  const newDay = d.day > maxDay ? maxDay : d.day;
  return { year: newYear, month: newMonth, day: newDay };
}

const P15_CUTOFF: SimpleDate = { year: 2022, month: 2, day: 1 };
const COVID_START: SimpleDate = { year: 2020, month: 3, day: 16 };
const COVID_END: SimpleDate = { year: 2020, month: 6, day: 15 };

export interface Art35DeadlineResult {
  valid: boolean;
  errorTr?: string;
  errorEn?: string;
  regimeMonths?: 4 | 6;
  ordinaryDeadline?: string;
  covidApplied?: boolean;
  effectiveDeadline?: string;
  timely?: boolean;
  reasonTr?: string;
  reasonEn?: string;
}

/** Exact mirror of M2 `AdmissibilityDefeasible` Art. 35 § 1 + Orhan + Saakashvili/Kryuk/Hajili. */
export function evaluateArt35Deadline(
  decisionDateStr: string,
  serviceDateStr: string,
  lodgingDateStr: string,
): Art35DeadlineResult {
  const dec = parseIsoDate(decisionDateStr);
  const srv = parseIsoDate(serviceDateStr || decisionDateStr);
  const lodg = parseIsoDate(lodgingDateStr);
  if (!dec || !srv || !lodg) {
    return {
      valid: false,
      errorTr: 'Geçerli bir YYYY-AA-GG tarihi girilmelidir.',
      errorEn: 'All dates must be valid Gregorian YYYY-MM-DD dates.',
    };
  }
  if (!dateLe(dec, srv)) {
    return {
      valid: false,
      errorTr: 'Tebliğ veya öğrenme tarihi, nihai karar tarihinden önce olamaz.',
      errorEn: 'Service/knowledge date cannot precede the final domestic decision date.',
    };
  }
  if (!dateLe(srv, lodg)) {
    return {
      valid: false,
      errorTr: 'Başvuru tarihi, sürenin başlangıç tarihinden önce olamaz.',
      errorEn: 'Application lodging date cannot precede the start of the time limit.',
    };
  }

  // Orhan v. Turkey: decision date selects 6-month vs 4-month regime; service date starts clock.
  const regimeMonths: 4 | 6 = dateLe(P15_CUTOFF, dec) ? 4 : 6;
  const ordinary = addMonthsChecked(srv, regimeMonths)!;

  // Saakashvili / Kryuk / Hajili: 3 calendar months total extension if start OR ordinary expiry
  // falls inside 2020-03-16 .. 2020-06-15 under the 6-month regime.
  const covidApplied =
    regimeMonths === 6 &&
    (inRange(srv, COVID_START, COVID_END) || inRange(ordinary, COVID_START, COVID_END));
  const effective = covidApplied ? addMonthsChecked(ordinary, 3)! : ordinary;
  const timely = dateLe(lodg, effective);

  return {
    valid: true,
    regimeMonths,
    ordinaryDeadline: formatIsoDate(ordinary),
    covidApplied,
    effectiveDeadline: formatIsoDate(effective),
    timely,
    reasonTr: covidApplied
      ? 'Başlangıç veya olağan bitiş 16 Mart - 15 Haziran 2020 salgın penceresine girdiği için toplam 3 takvim ayı uzatma uygulandı (Saakashvili / Kryuk).'
      : regimeMonths === 4
        ? 'Nihai karar 1 Şubat 2022 veya sonrasında alındığı için Protokol 15 uyarınca 4 aylık süre uygulandı (Orhan).'
        : 'Nihai karar 1 Şubat 2022 öncesinde alındığı için 6 aylık geçiş rejimi uygulandı (Protokol 15 m. 8 § 3, Orhan).',
    reasonEn: covidApplied
      ? 'Start or ordinary expiry falls within the 16 March - 15 June 2020 COVID-19 window; 3-calendar-month extension applied (Saakashvili / Kryuk).'
      : regimeMonths === 4
        ? 'Final domestic decision taken on or after 1 February 2022; 4-month Protocol 15 regime applies (Orhan).'
        : 'Final domestic decision taken before 1 February 2022; transitional 6-month regime preserved (Protocol 15 Art. 8 § 3, Orhan).',
  };
}

export interface AimRow {
  id: string;
  labelTr: string;
  labelEn: string;
  art8: boolean;
  art9: boolean;
  art10: boolean;
  art11: boolean;
  p4Art2Sec3: boolean;
  noteTr?: string;
  noteEn?: string;
}

export const CLOSED_AIM_MATRIX: AimRow[] = [
  {
    id: 'nationalSecurity',
    labelTr: 'Ulusal güvenlik',
    labelEn: 'National security',
    art8: true,
    art9: false,
    art10: true,
    art11: true,
    p4Art2Sec3: true,
    noteTr: 'Madde 9 § 2 listesinde yer almaz (Nolan and K. / Rusya, § 73).',
    noteEn: 'Absent from Art. 9 § 2 exhaustive list (Nolan and K. v. Russia, § 73).',
  },
  {
    id: 'territorialIntegrity',
    labelTr: 'Ülke bütünlüğü',
    labelEn: 'Territorial integrity',
    art8: false,
    art9: false,
    art10: true,
    art11: false,
    p4Art2Sec3: false,
    noteTr: 'Yalnızca m. 10 § 2 metninde yer alır.',
    noteEn: 'Appears exclusively in Art. 10 § 2.',
  },
  {
    id: 'publicSafety',
    labelTr: 'Kamu güvenliği',
    labelEn: 'Public safety',
    art8: true,
    art9: true,
    art10: true,
    art11: true,
    p4Art2Sec3: true,
  },
  {
    id: 'economicWellBeing',
    labelTr: 'Ülkenin ekonomik refahı',
    labelEn: 'Economic well-being of the country',
    art8: true,
    art9: false,
    art10: false,
    art11: false,
    p4Art2Sec3: false,
    noteTr: 'Yalnızca m. 8 § 2 metninde yer alır.',
    noteEn: 'Appears exclusively in Art. 8 § 2.',
  },
  {
    id: 'preventionOfDisorderOrCrime',
    labelTr: 'Düzenin korunması ve suç işlenmesinin önlenmesi',
    labelEn: 'Prevention of disorder or crime',
    art8: true,
    art9: false,
    art10: true,
    art11: true,
    p4Art2Sec3: false,
    noteTr: 'P4 m. 2 § 3 bunun yerine "ordre public" ve "suçun önlenmesi" amaçlarını ayrı sayar.',
    noteEn: 'P4 Art. 2 § 3 separates "maintenance of ordre public" and "prevention of crime".',
  },
  {
    id: 'preventionOfCrime',
    labelTr: 'Suçun önlenmesi',
    labelEn: 'Prevention of crime',
    art8: true,
    art9: false,
    art10: true,
    art11: true,
    p4Art2Sec3: true,
    noteTr: 'Madde 8, 10 ve 11 § 2 "düzenin korunması ve suçun önlenmesi" kapsamında, P4 m. 2 § 3 ise ayrı başlık olarak yer verir.',
    noteEn: 'Covered by "prevention of disorder or crime" in Arts. 8, 10, 11 § 2, and listed separately in P4 Art. 2 § 3.',
  },
  {
    id: 'protectionOfPublicOrder',
    labelTr: 'Kamu düzeninin korunması',
    labelEn: 'Protection of public order',
    art8: false,
    art9: true,
    art10: false,
    art11: false,
    p4Art2Sec3: false,
    noteTr: 'Madde 9 § 2 metnine özgüdür; P4 m. 2 § 3 ise "ordre public" ifadesini kullanır.',
    noteEn: 'Specific to Art. 9 § 2; P4 Art. 2 § 3 uses "maintenance of ordre public".',
  },
  {
    id: 'maintenanceOfOrdrePublic',
    labelTr: 'Kamu düzeninin (ordre public) sürdürülmesi',
    labelEn: 'Maintenance of ordre public',
    art8: false,
    art9: false,
    art10: false,
    art11: false,
    p4Art2Sec3: true,
  },
  {
    id: 'healthOrMorals',
    labelTr: 'Sağlığın veya ahlakın korunması',
    labelEn: 'Protection of health or morals',
    art8: true,
    art9: true,
    art10: true,
    art11: true,
    p4Art2Sec3: true,
  },
  {
    id: 'rightsAndFreedomsOfOthers',
    labelTr: 'Başkalarının hak ve özgürlüklerinin korunması',
    labelEn: 'Protection of the rights and freedoms of others',
    art8: true,
    art9: true,
    art10: false,
    art11: true,
    p4Art2Sec3: true,
    noteTr: 'Madde 10 § 2 bunun yerine "başkalarının şöhret veya haklarının korunması" ifadesini kullanır.',
    noteEn: 'Art. 10 § 2 uses "protection of the reputation or rights of others".',
  },
  {
    id: 'reputationOrRightsOfOthers',
    labelTr: 'Başkalarının şöhret veya haklarının korunması',
    labelEn: 'Protection of the reputation or rights of others',
    art8: false,
    art9: false,
    art10: true,
    art11: false,
    p4Art2Sec3: false,
  },
  {
    id: 'confidentialInfo',
    labelTr: 'Gizli bilgilerin açığa vurulmasının önlenmesi',
    labelEn: 'Preventing disclosure of confidential information',
    art8: false,
    art9: false,
    art10: true,
    art11: false,
    p4Art2Sec3: false,
  },
  {
    id: 'judicialAuthority',
    labelTr: 'Yargı erkinin otorite ve tarafsızlığının sağlanması',
    labelEn: 'Maintaining authority and impartiality of the judiciary',
    art8: false,
    art9: false,
    art10: true,
    art11: false,
    p4Art2Sec3: false,
  },
];

export interface DerogabilityRow {
  code: string;
  titleTr: string;
  titleEn: string;
  derogable: 'no' | 'warOnly' | 'split' | 'yes';
  art18Pairable: boolean;
  exceptionTr: string;
  exceptionEn: string;
}

export const DEROGABILITY_MATRIX: DerogabilityRow[] = [
  {
    code: 'Art. 2',
    titleTr: 'Yaşam hakkı',
    titleEn: 'Right to life',
    derogable: 'warOnly',
    art18Pairable: false,
    exceptionTr: 'Madde 15 § 2 yalnız hukuka uygun savaş fiillerinden doğan ölümleri hariç tutar; m. 2 § 2 kapalı güç amaçları içerir.',
    exceptionEn: 'Art. 15 § 2 excludes only deaths resulting from lawful acts of war; Art. 2 § 2 lists closed lethal-force purposes.',
  },
  {
    code: 'Art. 3',
    titleTr: 'İşkence yasağı',
    titleEn: 'Prohibition of torture',
    derogable: 'no',
    art18Pairable: false,
    exceptionTr: 'Mutlak yasak, hiçbir istisna veya askıya alma kabul etmez; m. 18 ile eşleştirilemez.',
    exceptionEn: 'Absolute prohibition with zero exceptions or derogation; cannot be paired with Art. 18.',
  },
  {
    code: 'Art. 4 § 1 / § 2',
    titleTr: 'Kölelik (§ 1) ve zorla çalıştırma (§ 2)',
    titleEn: 'Slavery (§ 1) and forced labour (§ 2)',
    derogable: 'split',
    art18Pairable: false,
    exceptionTr: 'Fıkra 1 (kölelik ve kulluk) askıya alınamaz; fıkra 2 (zorla çalıştırma) m. 15 kapsamında askıya alınabilir ve § 3 kapsam sınırlaması içerir.',
    exceptionEn: 'Paragraph 1 (slavery/servitude) is non-derogable; paragraph 2 (forced labour) is derogable under Art. 15 with § 3 delimitations.',
  },
  {
    code: 'Art. 5',
    titleTr: 'Özgürlük ve güvenlik hakkı',
    titleEn: 'Right to liberty and security',
    derogable: 'yes',
    art18Pairable: true,
    exceptionTr: 'Madde 5 § 1(a)-(f) kapalı tutma sebeplerini sayar; m. 15 askıya alması kanunilik ve keyfilik yasağını kaldırmaz (Alparslan Altan).',
    exceptionEn: 'Art. 5 § 1(a)-(f) closed detention grounds; Art. 15 derogation never removes lawfulness or anti-arbitrariness (Alparslan Altan).',
  },
  {
    code: 'Art. 6',
    titleTr: 'Adil yargılanma hakkı',
    titleEn: 'Right to a fair trial',
    derogable: 'yes',
    art18Pairable: true,
    exceptionTr: 'Askıya alınabilir; m. 6 § 1 aleniyet kapalı istisna listesi ve örtülü sınırlamalar nedeniyle m. 18 ile eşleştirilebilir.',
    exceptionEn: 'Derogable; subject to closed publicity exclusions and implied restrictions allowing Art. 18 linkage.',
  },
  {
    code: 'Art. 7',
    titleTr: 'Kanunsuz ceza olmaz',
    titleEn: 'No punishment without law',
    derogable: 'no',
    art18Pairable: false,
    exceptionTr: 'Madde 15 § 2 uyarınca askıya alınamaz; m. 7 § 2 aleyhe kıyas için bağımsız istisna oluşturmaz (Kononov / Vasiliauskas).',
    exceptionEn: 'Non-derogable under Art. 15 § 2; Art. 7 § 2 is not an independent exception to non-retroactivity (Kononov / Vasiliauskas).',
  },
  {
    code: 'Arts. 8–11',
    titleTr: 'Nitelikli özgürlükler (özel hayat, din, ifade, toplanma)',
    titleEn: 'Qualified freedoms (privacy, religion, expression, assembly)',
    derogable: 'yes',
    art18Pairable: true,
    exceptionTr: 'Üç aşamalı test ve maddeye özgü kapalı meşru amaç listesi uygulanır; m. 9 § 1 iç inanç alanı mutlaktır.',
    exceptionEn: 'Three-stage test with article-specific closed legitimate-aim lists; Art. 9 § 1 forum internum is absolute.',
  },
  {
    code: 'P6 Art. 1–3',
    titleTr: 'Ölüm cezasının kaldırılması (Protokol 6)',
    titleEn: 'Abolition of the death penalty (Protocol 6)',
    derogable: 'no',
    art18Pairable: false,
    exceptionTr: 'P6 m. 3 askıya almayı yasaklar; P6 m. 2 yalnız savaş veya yakın savaş tehdidinde işlenen fiiller için özel kanun istisnası tanır.',
    exceptionEn: 'P6 Art. 3 bars Art. 15 derogation; P6 Art. 2 preserves a narrow statutory saving for acts committed in time of war.',
  },
  {
    code: 'P7 Art. 4',
    titleTr: 'Aynı suçtan iki kez yargılanmama (ne bis in idem)',
    titleEn: 'Right not to be tried or punished twice (ne bis in idem)',
    derogable: 'no',
    art18Pairable: false,
    exceptionTr: 'P7 m. 4 § 3 askıya almayı yasaklar; § 2 yeni olgu veya esaslı usul hatası halinde yeniden yargılamaya izin verir.',
    exceptionEn: 'P7 Art. 4 § 3 bars derogation; § 2 permits reopening upon new facts or fundamental procedural defects.',
  },
  {
    code: 'P13 Art. 1–2',
    titleTr: 'Ölüm cezasının her koşulda kaldırılması (Protokol 13)',
    titleEn: 'Abolition of the death penalty in all circumstances (Protocol 13)',
    derogable: 'no',
    art18Pairable: false,
    exceptionTr: 'Savaş zamanı dahil mutlak yasak; P13 m. 2 askıya almayı, P13 m. 3 çekinceyi yasaklar.',
    exceptionEn: 'Absolute abolition including wartime; P13 Art. 2 bars derogation and P13 Art. 3 bars reservations.',
  },
];

#!/usr/bin/env node
/**
 * Lean 4 ikilisinden (`lake exe echr golden`) uretilen altin vektorleri
 * TypeScript `echrCalc.ts` cekirdegiyle birebir karsilastirir.
 *
 * Kullanim:
 *   node verify_golden.mjs          (echr/ kokunden)
 *   node tools/verify_golden.mjs    (lean-echr/ kokunden)
 */

import { existsSync, readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const scriptDir = dirname(fileURLToPath(import.meta.url));
const isToolsLayout = existsSync(join(scriptDir, '..', 'results', 'golden_vectors.json'));
const rootDir = isToolsLayout ? dirname(scriptDir) : scriptDir;
const outDir = isToolsLayout ? join(rootDir, 'results') : join(rootDir, 'out');

const calcCandidates = [
  join(scriptDir, 'echrCalc.ts'),
  join(rootDir, 'web', 'src', 'lib', 'echrCalc.ts'),
];
const calcPath = calcCandidates.find((p) => existsSync(p));
if (!calcPath) {
  console.error('FAIL: echrCalc.ts not found.');
  process.exit(1);
}

const calc = await import(pathToFileURL(calcPath).href);
const golden = JSON.parse(readFileSync(join(outDir, 'golden_vectors.json'), 'utf8'));

function assert(cond, msg) {
  if (!cond) {
    console.error(`FAIL: ${msg}`);
    process.exit(1);
  }
}

let deadlineChecked = 0;
for (const v of golden.deadlines) {
  const res = calc.evaluateArt35Deadline(v.decisionDate, v.serviceDate, v.lodgingDate);
  assert(
    res.valid === v.valid,
    `${v.id} (${v.label}): valid mismatch (Lean=${v.valid}, TS=${res.valid})`,
  );
  if (v.valid) {
    assert(
      res.regimeMonths === v.regimeMonths,
      `${v.id}: regimeMonths mismatch (Lean=${v.regimeMonths}, TS=${res.regimeMonths})`,
    );
    assert(
      res.ordinaryDeadline === v.ordinaryDeadline,
      `${v.id}: ordinaryDeadline mismatch (Lean=${v.ordinaryDeadline}, TS=${res.ordinaryDeadline})`,
    );
    assert(
      res.covidApplied === v.covidApplied,
      `${v.id}: covidApplied mismatch (Lean=${v.covidApplied}, TS=${res.covidApplied})`,
    );
    assert(
      res.effectiveDeadline === v.effectiveDeadline,
      `${v.id}: effectiveDeadline mismatch (Lean=${v.effectiveDeadline}, TS=${res.effectiveDeadline})`,
    );
    assert(
      res.timely === v.timely,
      `${v.id}: timely mismatch (Lean=${v.timely}, TS=${res.timely})`,
    );
  }
  deadlineChecked += 1;
}

const aimMap = new Map(calc.CLOSED_AIM_MATRIX.map((row) => [row.id, row]));
let aimChecks = 0;
for (const v of golden.closedAims) {
  const row = aimMap.get(v.id);
  assert(Boolean(row), `Closed aim ${v.id} missing in CLOSED_AIM_MATRIX`);
  for (const field of ['art8', 'art9', 'art10', 'art11', 'p4Art2Sec3']) {
    assert(
      row[field] === v[field],
      `Aim ${v.id}.${field} mismatch (Lean=${v[field]}, TS=${row[field]})`,
    );
    aimChecks += 1;
  }
}

const total = deadlineChecked + aimChecks;
assert(
  total === golden.totalAssertions,
  `Assertion count mismatch (checked=${total}, golden=${golden.totalAssertions})`,
);

// Direct single-step month-addition calendar regression (no step-by-step Jan 31 -> Feb 28/29 -> May 28/29 drift!)
const dl2025 = calc.evaluateArt35Deadline('2025-01-31', '2025-01-31', '2025-05-31');
const dl2024 = calc.evaluateArt35Deadline('2024-01-31', '2024-01-31', '2024-05-31');
assert(
  dl2025.valid && dl2025.regimeMonths === 4 && dl2025.ordinaryDeadline === '2025-05-31' && dl2025.timely === true,
  `Calendar regression 2025-01-31 + 4m expected 2025-05-31 timely, got ${JSON.stringify(dl2025)}`,
);
assert(
  dl2024.valid && dl2024.regimeMonths === 4 && dl2024.ordinaryDeadline === '2024-05-31' && dl2024.timely === true,
  `Calendar regression 2024-01-31 + 4m expected 2024-05-31 timely, got ${JSON.stringify(dl2024)}`,
);
let step2025 = calc.parseIsoDate('2025-01-31');
let step2024 = calc.parseIsoDate('2024-01-31');
for (let i = 0; i < 4; i += 1) {
  step2025 = calc.addMonthsChecked(step2025, 1);
  step2024 = calc.addMonthsChecked(step2024, 1);
}
assert(
  calc.formatIsoDate(step2025) === '2025-05-28',
  `Expected step-by-step drift witness 2025-05-28, got ${calc.formatIsoDate(step2025)}`,
);
assert(
  calc.formatIsoDate(step2024) === '2024-05-29',
  `Expected step-by-step drift witness 2024-05-29, got ${calc.formatIsoDate(step2024)}`,
);

console.log(
  `OK: Lean-TS golden parity passed (${deadlineChecked} Art. 35 § 1 deadline vectors + ${aimChecks} closed-aim checks = ${total} assertions; + 2 Jan-31+4m calendar regressions).`,
);

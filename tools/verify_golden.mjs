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

console.log(
  `OK: Lean-TS golden parity passed (${deadlineChecked} Art. 35 § 1 deadline vectors + ${aimChecks} closed-aim checks = ${total} assertions).`,
);

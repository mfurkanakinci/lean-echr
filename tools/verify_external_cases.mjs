#!/usr/bin/env node
/**
 * HUDOC kaynakli 24 icthat senaryosunu ve belge kimligi kayitlarini
 * (M1-M9 + sure/kapali amac) hem resmi HUDOC provenance kaydina,
 * hem TypeScript hesap cekirdegine hem de derlenmis Lean 4 `atlas_16.json`
 * ciktisina karsi deterministik olarak dogrular.
 *
 * Kullanim:
 *   node verify_external_cases.mjs          (echr/ kokunden)
 *   node tools/verify_external_cases.mjs    (lean-echr/ kokunden)
 */

import { existsSync, readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const scriptDir = dirname(fileURLToPath(import.meta.url));
const isToolsLayout = existsSync(join(scriptDir, '..', 'results', 'external_legal_cases.json'));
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
const suite = JSON.parse(readFileSync(join(outDir, 'external_legal_cases.json'), 'utf8'));
const registry = JSON.parse(readFileSync(join(outDir, 'hudoc_provenance_registry.json'), 'utf8'));
const atlas = JSON.parse(readFileSync(join(outDir, 'atlas_16.json'), 'utf8'));

const VALID_VERIFICATION_TYPES = new Set([
  'case_reproduction',
  'pedagogical_scenario',
  'normative_table_check',
  'atlas_doctrinal_scenario',
]);

function assert(cond, msg) {
  if (!cond) {
    console.error(`FAIL: ${msg}`);
    process.exit(1);
  }
}

const atlasMap = new Map(atlas.cases.map((c) => [c.id, c]));
const aimMap = new Map(calc.CLOSED_AIM_MATRIX.map((r) => [r.id, r]));
const seenModules = new Set();
const seenHudocIds = new Set();
const typeCounts = {};

for (const item of suite.cases) {
  assert(
    typeof item.hudocItemId === 'string' && /^001-\d+$/.test(item.hudocItemId),
    `${item.id}: missing or malformed hudocItemId`,
  );
  assert(!seenHudocIds.has(item.hudocItemId), `${item.id}: duplicate hudocItemId ${item.hudocItemId}`);
  seenHudocIds.add(item.hudocItemId);

  const reg = registry.documents?.[item.hudocItemId];
  assert(Boolean(reg), `${item.id}: hudocItemId ${item.hudocItemId} missing from hudoc_provenance_registry.json`);
  assert(
    item.hudocUrl === `https://hudoc.echr.coe.int/eng?i=${item.hudocItemId}`,
    `${item.id}: hudocUrl mismatch (expected ${reg.hudocUrl}, got ${item.hudocUrl})`,
  );
  assert(
    item.appNo === reg.appno,
    `${item.id}: appNo mismatch against official HUDOC registry (${item.appNo} != ${reg.appno})`,
  );
  assert(
    item.judgmentDate === reg.kpdate,
    `${item.id}: judgmentDate mismatch against official HUDOC registry (${item.judgmentDate} != ${reg.kpdate})`,
  );
  assert(
    typeof item.sourceParagraphs === 'string' && item.sourceParagraphs.trim().length > 0,
    `${item.id}: missing sourceParagraphs`,
  );
  assert(
    VALID_VERIFICATION_TYPES.has(item.verificationType),
    `${item.id}: invalid verificationType ${item.verificationType}`,
  );
  typeCounts[item.verificationType] = (typeCounts[item.verificationType] || 0) + 1;
  seenModules.add(item.moduleCode);

  if (item.kind === 'deadline') {
    const res = calc.evaluateArt35Deadline(
      item.input.decisionDate,
      item.input.serviceDate,
      item.input.lodgingDate,
    );
    assert(res.valid === item.expected.valid, `${item.id}: valid mismatch`);
    assert(res.regimeMonths === item.expected.regimeMonths, `${item.id}: regimeMonths mismatch`);
    assert(res.effectiveDeadline === item.expected.effectiveDeadline, `${item.id}: deadline mismatch`);
    assert(res.timely === item.expected.timely, `${item.id}: timely mismatch`);
    if (typeof item.expected.covidApplied === 'boolean') {
      assert(res.covidApplied === item.expected.covidApplied, `${item.id}: covidApplied mismatch`);
    }
  } else if (item.kind === 'closedAim') {
    const row = aimMap.get(item.input.aimId);
    assert(Boolean(row), `${item.id}: missing aim ${item.input.aimId}`);
    for (const k of ['art8', 'art9', 'art10', 'art11', 'p4Art2Sec3']) {
      assert(row[k] === item.expected[k], `${item.id}: ${k} mismatch`);
    }
  } else if (item.kind === 'atlas') {
    const ac = atlasMap.get(item.atlasCaseId);
    assert(Boolean(ac), `${item.id}: atlas case ${item.atlasCaseId} not found`);
    assert(ac.points.length === 16, `${item.id}: expected 16 points`);
    assert(ac.invariant === item.expected.invariant, `${item.id}: invariant mismatch`);
    const s0 = ac.points[ac.presets[0].index].status;
    const s1 = ac.points[ac.presets[1].index].status;
    assert(s0 === item.expected.preset0, `${item.id}: preset0 expected ${item.expected.preset0}, got ${s0}`);
    assert(s1 === item.expected.preset1, `${item.id}: preset1 expected ${item.expected.preset1}, got ${s1}`);
  } else {
    assert(false, `${item.id}: unknown kind ${item.kind}`);
  }
}

assert(suite.cases.length === suite.totalCases, 'totalCases count mismatch');
assert(seenHudocIds.size === suite.uniqueHudocDocuments, 'uniqueHudocDocuments count mismatch');
for (const mod of ['M1', 'M2', 'M3', 'M4', 'M5', 'M6', 'M7', 'M8', 'M9']) {
  assert(seenModules.has(mod), `Missing HUDOC benchmark coverage for ${mod}`);
}

const breakdownStr = Object.entries(typeCounts)
  .map(([k, v]) => `${k}=${v}`)
  .join(', ');

console.log(
  `OK: ${suite.cases.length}/${suite.totalCases} HUDOC-verified scenarios (${seenHudocIds.size} unique official HUDOC IDs; ${breakdownStr}) passed across all 9 modules (M1-M9).`,
);

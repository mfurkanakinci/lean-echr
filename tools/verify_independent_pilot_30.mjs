#!/usr/bin/env node
/**
 * 30 bagimsiz HUDOC karar pilotunu (`independent_hudoc_pilot_30.json`):
 *   1. Resmi HUDOC provenance kaydina (`hudoc_provenance_registry.json`),
 *   2. Mevcut 24 kayitla sifir kesisime (`external_legal_cases.json`),
 *   3. Beklenen hukuki sonuc (expectedCanonicalStatus) ve 23/4/3 siniflandirmasina,
 *   4. `lake exe echr pilot30` canli Lean 4 ciktisina (--check-lean ile)
 * karsi deterministik olarak dogrular.
 */

import { existsSync, readFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const scriptDir = dirname(fileURLToPath(import.meta.url));
const isToolsLayout = existsSync(join(scriptDir, '..', 'results', 'independent_hudoc_pilot_30.json'));
const rootDir = isToolsLayout ? dirname(scriptDir) : scriptDir;
const outDir = isToolsLayout ? join(rootDir, 'results') : join(rootDir, 'out');

const pilot = JSON.parse(readFileSync(join(outDir, 'independent_hudoc_pilot_30.json'), 'utf8'));
const ext24 = JSON.parse(readFileSync(join(outDir, 'external_legal_cases.json'), 'utf8'));
const registry = JSON.parse(readFileSync(join(outDir, 'hudoc_provenance_registry.json'), 'utf8'));
const aym = JSON.parse(readFileSync(join(outDir, 'aym_echr_bridge.json'), 'utf8'));
const emp = JSON.parse(readFileSync(join(outDir, 'hudoc_empirical_map.json'), 'utf8'));

function assert(cond, msg) {
  if (!cond) {
    console.error(`FAIL: ${msg}`);
    process.exit(1);
  }
}

const ext24Ids = new Set(ext24.cases.map((c) => c.hudocItemId));
const pilotIds = new Set();
const seenModules = new Set();
let inScopeCount = 0;
let outScopeCount = 0;
let directEvalCount = 0;
let parametricEvalCount = 0;
const computedOutcomes = {
  concordant_invariant: 0,
  concordant_canonical_reading: 0,
  outside_current_model_scope: 0,
};

for (const c of pilot.cases) {
  assert(typeof c.hudocItemId === 'string' && /^001-\d+$/.test(c.hudocItemId), `${c.pilotId}: bad hudocItemId`);
  assert(!pilotIds.has(c.hudocItemId), `${c.pilotId}: duplicate hudocItemId in pilot30`);
  assert(!ext24Ids.has(c.hudocItemId), `${c.pilotId}: overlaps with external_legal_cases.json (${c.hudocItemId})`);
  pilotIds.add(c.hudocItemId);
  seenModules.add(c.moduleCode);

  const reg = registry.documents?.[c.hudocItemId];
  assert(Boolean(reg), `${c.pilotId}: missing from hudoc_provenance_registry.json`);
  assert(c.hudocUrl === reg.hudocUrl, `${c.pilotId}: hudocUrl mismatch`);
  assert(c.appNo === reg.appno, `${c.pilotId}: appNo mismatch`);
  assert(c.judgmentDate === reg.kpdate, `${c.pilotId}: judgmentDate mismatch`);
  assert(typeof c.sourceParagraphs === 'string' && c.sourceParagraphs.length > 0, `${c.pilotId}: missing sourceParagraphs`);
  assert(typeof c.evaluationSubject === 'string' && c.evaluationSubject.length > 0, `${c.pilotId}: missing evaluationSubject`);

  if (c.evaluationOutcome === 'outside_current_model_scope') {
    assert(c.leanEvaluation === null, `${c.pilotId}: out-of-scope case must have leanEvaluation=null`);
    assert(c.expectedCanonicalStatus === null, `${c.pilotId}: out-of-scope case must have expectedCanonicalStatus=null`);
    outScopeCount += 1;
    computedOutcomes.outside_current_model_scope += 1;
  } else {
    assert(Boolean(c.leanEvaluation), `${c.pilotId}: missing leanEvaluation`);
    const mode = c.leanEvaluation.evaluationMode;
    assert(
      mode === 'reading_parametric_16' || mode === 'reading_independent_direct',
      `${c.pilotId}: invalid evaluationMode ${mode}`,
    );
    const expectedReadings = mode === 'reading_independent_direct' ? 1 : 16;
    assert(
      c.leanEvaluation.readingsEvaluated === expectedReadings,
      `${c.pilotId}: expected ${expectedReadings} readings for ${mode}`,
    );
    const sum =
      c.leanEvaluation.counts.sat +
      c.leanEvaluation.counts.viol +
      c.leanEvaluation.counts.undet +
      c.leanEvaluation.counts.conf;
    assert(sum === expectedReadings, `${c.pilotId}: counts sum (${sum}) != ${expectedReadings}`);

    // Real legal alignment check: Lean canonical status MUST equal expectedCanonicalStatus
    assert(
      c.expectedCanonicalStatus === 'sat' || c.expectedCanonicalStatus === 'viol',
      `${c.pilotId}: missing expectedCanonicalStatus`,
    );
    assert(
      c.leanEvaluation.canonicalStatus === c.expectedCanonicalStatus,
      `${c.pilotId}: Lean canonicalStatus (${c.leanEvaluation.canonicalStatus}) != expectedCanonicalStatus (${c.expectedCanonicalStatus})`,
    );

    // Derive and check exact outcome classification
    const expectedOutcome = c.leanEvaluation.invariant
      ? 'concordant_invariant'
      : 'concordant_canonical_reading';
    assert(
      c.evaluationOutcome === expectedOutcome,
      `${c.pilotId}: evaluationOutcome (${c.evaluationOutcome}) != derived (${expectedOutcome})`,
    );
    computedOutcomes[expectedOutcome] += 1;
    if (mode === 'reading_independent_direct') directEvalCount += 1;
    else parametricEvalCount += 1;
    inScopeCount += 1;
  }
}

assert(pilot.cases.length === pilot.totalCases && pilot.totalCases === 30, 'expected 30 pilot cases');
assert(inScopeCount === pilot.inScopeLeanEvaluated, 'inScopeLeanEvaluated mismatch');
assert(outScopeCount === pilot.outsideCurrentModelScope, 'outsideCurrentModelScope mismatch');
for (const k of Object.keys(computedOutcomes)) {
  assert(
    pilot.outcomeBreakdown[k] === computedOutcomes[k],
    `outcomeBreakdown[${k}] mismatch (${pilot.outcomeBreakdown[k]} != ${computedOutcomes[k]})`,
  );
}
for (const mod of ['M1', 'M2', 'M3', 'M4', 'M5', 'M6', 'M7', 'M8', 'M9']) {
  assert(seenModules.has(mod), `Missing pilot30 coverage for ${mod}`);
}

if (process.argv.includes('--check-lean')) {
  const leanDir = join(rootDir, 'lean');
  const raw = execFileSync('lake', ['exe', 'echr', 'pilot30'], { cwd: leanDir, encoding: 'utf8' });
  const live = JSON.parse(raw);
  const liveMap = new Map(live.results.map((r) => [r.pilotId, r]));
  for (const c of pilot.cases) {
    if (!c.leanEvaluation) continue;
    const lr = liveMap.get(c.pilotId);
    assert(Boolean(lr), `${c.pilotId}: missing from live lake exe echr pilot30`);
    assert(lr.evaluationMode === c.leanEvaluation.evaluationMode, `${c.pilotId}: live evaluationMode mismatch`);
    assert(lr.readingsEvaluated === c.leanEvaluation.readingsEvaluated, `${c.pilotId}: live readingsEvaluated mismatch`);
    assert(lr.canonicalStatus === c.expectedCanonicalStatus, `${c.pilotId}: live canonicalStatus != expected`);
    assert(lr.invariant === c.leanEvaluation.invariant, `${c.pilotId}: live invariant mismatch`);
    assert(
      JSON.stringify(lr.counts) === JSON.stringify(c.leanEvaluation.counts),
      `${c.pilotId}: live counts mismatch`,
    );
  }
}

// Empirical & AYM privacy / small-cell sanity checks
assert(aym.disambiguation.totalResolvedToSingleHudocDocument === 20872, 'AYM disambiguation total mismatch');
for (const lm of aym.topDisambiguatedLandmarks) {
  assert(lm.distinctAymDecisions >= 5, `Small-cell violation in AYM landmarks: ${lm.hudocItemId}`);
}
assert(emp.historicalSnapshot.documentPopulations.ecthr_judgments === 23562, 'Empirical judgment denominator mismatch');
assert(emp.historicalSnapshot.parserValidation100.auditMismatches === 0, 'Parser audit mismatch');

console.log(
  `OK: 30/30 independent HUDOC pilot cases verified (${parametricEvalCount} parametric x16 + ${directEvalCount} direct reading-independent + ${outScopeCount} explicit scope boundaries; breakdown ${computedOutcomes.concordant_invariant}/${computedOutcomes.concordant_canonical_reading}/${computedOutcomes.outside_current_model_scope}; 54 disjoint HUDOC IDs).`,
);

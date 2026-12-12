#!/usr/bin/env node
/**
 * 100 bagimsiz pan-Avrupa HUDOC karar setini (`independent_hudoc_pilot_100.json`):
 *   1. Benzersiz pilotId ve resmi HUDOC provenance kaydina (`hudoc_provenance_registry.json`),
 *   2. Mevcut 24 kayitla sifir kesisime (`external_legal_cases.json`),
 *   3. Ayrik courtHoldingTr/En, leanNoteTr/En, encodingBasis ve dogrulanmis paragraf konumlarina,
 *   4. 5-yollu sonuc siniflandirmasina (concordant_invariant_16, concordant_direct_1,
 *      concordant_canonical_reading, evaluative_undetermined, outside_current_model_scope),
 *   5. `lake exe echr pilot100` canli Lean 4 ciktisinin tum alanlarina (hudocItemId, moduleCode,
 *      provision, evaluationMode, readingsEvaluated, canonicalStatus, invariant, counts,
 *      canonicalViolations, canonicalUncertain)
 * karsi deterministik olarak dogrular.
 */

import { existsSync, readFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const scriptDir = dirname(fileURLToPath(import.meta.url));
const isToolsLayout = existsSync(join(scriptDir, '..', 'results', 'independent_hudoc_pilot_100.json'));
const rootDir = isToolsLayout ? dirname(scriptDir) : scriptDir;
const outDir = isToolsLayout ? join(rootDir, 'results') : join(rootDir, 'out');

const pilot = JSON.parse(readFileSync(join(outDir, 'independent_hudoc_pilot_100.json'), 'utf8'));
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

const VALID_BASES = new Set([
  'objective_structural',
  'conditional_doctrinal_premise',
  'evaluative_open_texture',
  'outside_scope',
]);

const VALID_MODULES = new Set(['M1', 'M2', 'M3', 'M4', 'M5', 'M6', 'M7', 'M8', 'M9']);

const PARA_RE = /^(§§?\s*\d+(?:-\d+)?(?:\s*,\s*\d+(?:-\d+)?)*|THE LAW(?:\s*§\s*\d+(?:\([a-z0-9]+\))?)?)$/;

const ext24Ids = new Set(ext24.cases.map((c) => c.hudocItemId));
const pilotHudocIds = new Set();
const seenPilotIds = new Set();
const seenModules = new Set();
const respondentStates = new Set();
let inScopeCount = 0;
let outScopeCount = 0;
let directEvalCount = 0;
let parametricEvalCount = 0;
const computedOutcomes = {
  concordant_invariant_16: 0,
  concordant_direct_1: 0,
  concordant_canonical_reading: 0,
  evaluative_undetermined: 0,
  outside_current_model_scope: 0,
};
const computedBases = {
  objective_structural: 0,
  conditional_doctrinal_premise: 0,
  evaluative_open_texture: 0,
  outside_scope: 0,
};

for (const c of pilot.cases) {
  assert(typeof c.pilotId === 'string' && /^P(30|100)-\d+$/.test(c.pilotId), `invalid pilotId: ${c.pilotId}`);
  assert(!seenPilotIds.has(c.pilotId), `duplicate pilotId: ${c.pilotId}`);
  seenPilotIds.add(c.pilotId);

  assert(typeof c.hudocItemId === 'string' && /^001-\d+$/.test(c.hudocItemId), `${c.pilotId}: bad hudocItemId`);
  assert(!pilotHudocIds.has(c.hudocItemId), `${c.pilotId}: duplicate hudocItemId in pilot100`);
  assert(!ext24Ids.has(c.hudocItemId), `${c.pilotId}: overlaps with external_legal_cases.json (${c.hudocItemId})`);
  assert(VALID_MODULES.has(c.moduleCode), `${c.pilotId}: invalid moduleCode (${c.moduleCode})`);
  pilotHudocIds.add(c.hudocItemId);
  seenModules.add(c.moduleCode);
  for (const r of String(c.respondent || '').split(';')) {
    if (r.trim()) respondentStates.add(r.trim());
  }

  const reg = registry.documents?.[c.hudocItemId];
  assert(Boolean(reg), `${c.pilotId}: missing from hudoc_provenance_registry.json`);
  assert(c.hudocUrl === reg.hudocUrl, `${c.pilotId}: hudocUrl mismatch`);
  assert(c.appNo === reg.appno, `${c.pilotId}: appNo mismatch`);
  assert(c.judgmentDate === reg.kpdate, `${c.pilotId}: judgmentDate mismatch`);

  // Strict provenance and separated holding vs model note checks
  assert(
    typeof c.sourceParagraphs === 'string' && !c.sourceParagraphs.includes('?') && PARA_RE.test(c.sourceParagraphs.trim()),
    `${c.pilotId}: invalid sourceParagraphs (${c.sourceParagraphs})`,
  );
  assert(typeof c.evaluationSubject === 'string' && c.evaluationSubject.trim().length >= 8, `${c.pilotId}: missing evaluationSubject`);
  assert(typeof c.courtHoldingTr === 'string' && c.courtHoldingTr.trim().length >= 12, `${c.pilotId}: missing courtHoldingTr`);
  assert(typeof c.courtHoldingEn === 'string' && c.courtHoldingEn.trim().length >= 12, `${c.pilotId}: missing courtHoldingEn`);
  assert(typeof c.leanNoteTr === 'string' && c.leanNoteTr.trim().length >= 10, `${c.pilotId}: missing leanNoteTr`);
  assert(typeof c.leanNoteEn === 'string' && c.leanNoteEn.trim().length >= 10, `${c.pilotId}: missing leanNoteEn`);
  assert(VALID_BASES.has(c.encodingBasis), `${c.pilotId}: invalid encodingBasis (${c.encodingBasis})`);
  computedBases[c.encodingBasis] += 1;

  if (c.evaluationOutcome === 'outside_current_model_scope') {
    assert(c.leanEvaluation === null, `${c.pilotId}: out-of-scope case must have leanEvaluation=null`);
    assert(c.expectedCanonicalStatus === null, `${c.pilotId}: out-of-scope case must have expectedCanonicalStatus=null`);
    assert(c.encodingBasis === 'outside_scope', `${c.pilotId}: out-of-scope case must have encodingBasis=outside_scope`);
    outScopeCount += 1;
    computedOutcomes.outside_current_model_scope += 1;
  } else {
    assert(Boolean(c.leanEvaluation), `${c.pilotId}: missing leanEvaluation`);
    assert(c.encodingBasis !== 'outside_scope', `${c.pilotId}: evaluated case cannot have encodingBasis=outside_scope`);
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

    assert(
      c.expectedCanonicalStatus === 'sat' ||
        c.expectedCanonicalStatus === 'viol' ||
        c.expectedCanonicalStatus === 'undet',
      `${c.pilotId}: invalid expectedCanonicalStatus (${c.expectedCanonicalStatus})`,
    );
    assert(
      c.leanEvaluation.canonicalStatus === c.expectedCanonicalStatus,
      `${c.pilotId}: Lean canonicalStatus (${c.leanEvaluation.canonicalStatus}) != expectedCanonicalStatus (${c.expectedCanonicalStatus})`,
    );

    const expectedOutcome =
      c.expectedCanonicalStatus === 'undet'
        ? 'evaluative_undetermined'
        : mode === 'reading_independent_direct'
          ? 'concordant_direct_1'
          : c.leanEvaluation.invariant
            ? 'concordant_invariant_16'
            : 'concordant_canonical_reading';
    assert(
      c.evaluationOutcome === expectedOutcome,
      `${c.pilotId}: evaluationOutcome (${c.evaluationOutcome}) != derived (${expectedOutcome})`,
    );
    if (expectedOutcome === 'evaluative_undetermined') {
      assert(
        c.encodingBasis === 'evaluative_open_texture',
        `${c.pilotId}: .undet outcome must have encodingBasis=evaluative_open_texture`,
      );
    }
    computedOutcomes[expectedOutcome] += 1;
    if (mode === 'reading_independent_direct') directEvalCount += 1;
    else parametricEvalCount += 1;
    inScopeCount += 1;
  }
}

assert(pilot.cases.length === pilot.totalCases && pilot.totalCases === 100, 'expected 100 pilot cases');
assert(inScopeCount === pilot.inScopeLeanEvaluated, 'inScopeLeanEvaluated mismatch');
assert(outScopeCount === pilot.outsideCurrentModelScope, 'outsideCurrentModelScope mismatch');
assert(respondentStates.size === pilot.distinctRespondentStates, 'distinctRespondentStates mismatch');
assert(ext24Ids.size + pilotHudocIds.size === 124, 'expected 124 disjoint official HUDOC IDs');

for (const k of Object.keys(computedOutcomes)) {
  assert(
    pilot.outcomeBreakdown[k] === computedOutcomes[k],
    `outcomeBreakdown[${k}] mismatch (${pilot.outcomeBreakdown[k]} != ${computedOutcomes[k]})`,
  );
}
for (const k of Object.keys(computedBases)) {
  assert(
    pilot.encodingBasisBreakdown?.[k] === computedBases[k],
    `encodingBasisBreakdown[${k}] mismatch (${pilot.encodingBasisBreakdown?.[k]} != ${computedBases[k]})`,
  );
}
for (const mod of ['M1', 'M2', 'M3', 'M4', 'M5', 'M6', 'M7', 'M8', 'M9']) {
  assert(seenModules.has(mod), `Missing pilot100 coverage for ${mod}`);
}

if (process.argv.includes('--check-lean')) {
  const leanDir = join(rootDir, 'lean');
  const raw = execFileSync('lake', ['exe', 'echr', 'pilot100'], { cwd: leanDir, encoding: 'utf8' });
  const live = JSON.parse(raw);
  const liveMap = new Map();
  for (const r of live.results) {
    assert(!liveMap.has(r.pilotId), `duplicate pilotId in live lake exe echr pilot100: ${r.pilotId}`);
    liveMap.set(r.pilotId, r);
  }
  assert(live.inScopeEvaluatedCases === inScopeCount, `live inScopeEvaluatedCases (${live.inScopeEvaluatedCases}) != ${inScopeCount}`);
  assert(live.results.length === inScopeCount, `live results.length (${live.results.length}) != ${inScopeCount}`);
  for (const c of pilot.cases) {
    if (!c.leanEvaluation) {
      assert(!liveMap.has(c.pilotId), `${c.pilotId}: out-of-scope case unexpectedly present in live pilot100`);
      continue;
    }
    const lr = liveMap.get(c.pilotId);
    assert(Boolean(lr), `${c.pilotId}: missing from live lake exe echr pilot100`);
    assert(lr.hudocItemId === c.hudocItemId, `${c.pilotId}: live hudocItemId mismatch (${lr.hudocItemId} != ${c.hudocItemId})`);
    assert(lr.moduleCode === c.moduleCode, `${c.pilotId}: live moduleCode mismatch (${lr.moduleCode} != ${c.moduleCode})`);
    assert(lr.provision === c.provision, `${c.pilotId}: live provision mismatch (${lr.provision} != ${c.provision})`);
    assert(lr.evaluationMode === c.leanEvaluation.evaluationMode, `${c.pilotId}: live evaluationMode mismatch`);
    assert(lr.readingsEvaluated === c.leanEvaluation.readingsEvaluated, `${c.pilotId}: live readingsEvaluated mismatch`);
    assert(lr.canonicalStatus === c.expectedCanonicalStatus, `${c.pilotId}: live canonicalStatus != expected`);
    assert(lr.invariant === c.leanEvaluation.invariant, `${c.pilotId}: live invariant mismatch`);
    assert(JSON.stringify(lr.counts) === JSON.stringify(c.leanEvaluation.counts), `${c.pilotId}: live counts mismatch`);
    assert(
      JSON.stringify(lr.canonicalViolations) === JSON.stringify(c.leanEvaluation.canonicalViolations),
      `${c.pilotId}: live canonicalViolations mismatch`,
    );
    assert(
      JSON.stringify(lr.canonicalUncertain) === JSON.stringify(c.leanEvaluation.canonicalUncertain),
      `${c.pilotId}: live canonicalUncertain mismatch`,
    );
  }
}

assert(aym.disambiguation.totalResolvedToSingleHudocDocument === 20872, 'AYM disambiguation total mismatch');
for (const lm of aym.topDisambiguatedLandmarks) {
  assert(lm.distinctAymDecisions >= 5, `Small-cell violation in AYM landmarks: ${lm.hudocItemId}`);
}
assert(emp.historicalSnapshot.documentPopulations.ecthr_judgments === 23562, 'Empirical judgment denominator mismatch');
assert(emp.historicalSnapshot.parserValidation100.auditMismatches === 0, 'Parser audit mismatch');

console.log(
  `OK: 100/100 independent pan-European HUDOC cases verified across ${respondentStates.size} CoE States ` +
    `(inv16=${computedOutcomes.concordant_invariant_16}, direct1=${computedOutcomes.concordant_direct_1}, ` +
    `split=${computedOutcomes.concordant_canonical_reading}, undet=${computedOutcomes.evaluative_undetermined}, ` +
    `outOfScope=${computedOutcomes.outside_current_model_scope}; ` +
    `bases: obj=${computedBases.objective_structural}, cond=${computedBases.conditional_doctrinal_premise}, ` +
    `eval=${computedBases.evaluative_open_texture}, out=${computedBases.outside_scope}; 124 disjoint HUDOC IDs).`,
);

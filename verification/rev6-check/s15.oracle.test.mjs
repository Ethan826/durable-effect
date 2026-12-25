import { check as oracle, MSG } from './s15.oracle.mjs';
import { historyFailure } from './hschema.mjs';
import { predicates } from './predicates.mjs';
import { HISTORIES, SEEDS } from './predicates.test.mjs';
import * as model from './model.mjs';
import { explore } from './merged.mjs';
import { selected, limitsFor } from './tierlib.mjs';
import { PATHS, replay } from './causes.corpus.mjs';
import SET from './fixtures/s15-oracle/fixtures.json' with { type: 'json' };
import A13 from './fixtures/issue55/A-S13.json' with { type: 'json' };
import B13 from './fixtures/issue55/B-S13.json' with { type: 'json' };
import C13 from './fixtures/issue55/C-S13.json' with { type: 'json' };
import B15 from './fixtures/issue55/B-S15.json' with { type: 'json' };
import C15 from './fixtures/issue55/C-S15.json' with { type: 'json' };
// For inputs 4 and 5, use { index, mutant, leaf }, with null for input 4.
const KNOWN = [{
  history: 'review6:EXIT_CALL_CANCEL_IDX', list: 'failing',
  oracle: 'accept', predicate: MSG.missed,
  why: 'Trace events: "the executor issued this command". H3 checks ' +
    "the last issue's own cmd on mismatch. It records the owed cancel.",
}, {
  history: 'review6:B_S15_CALL_RENAMED', list: 'hRejected',
  oracle: MSG.held, predicate: 'accept',
  why: 'Owner and Releases: the fiber holds zz9, but the release names c1.',
}, {
  history: 'extra174:S23:CLOSING_SECOND_ID', list: 'message',
  oracle: MSG.held, predicate: MSG.missed,
  why: 'Recorded requires the first ID consume. Only the second appears.',
}];
const LISTS = ['failing', 'hRejected', 'message'];
const ARGS = process.argv.slice(2);
const FULL = ARGS[0] === '--full';
const LIMIT = ARGS.length === 3 ? Number(ARGS[2]) : Infinity;
const limitedFull = FULL && ARGS[1] === '--limit' && ARGS.length === 3
  && /^[1-9]\d*$/.test(ARGS[2]) && Number.isSafeInteger(LIMIT);
if (!(ARGS.length === 0 || (FULL && ARGS.length === 1) || limitedFull)) {
  console.error('Usage: s15.oracle.test.mjs [--full [--limit N]]');
  process.exit(1);
}
const CAP = FULL ? 2_000_000 : 3_000;
const BOUNDS = { fibers: 2, statements: 2, ops: 2 };
const FIXED_REPS = 15;
const SEGMENTS = new Map(Object.entries(SET.segments));
const PROGRAMS = new Map(Object.entries(SET.programs));
const expand = (x) => (typeof x === 'string' ? SEGMENTS.get(x) : [x]);
const cmdEntry = (e) => ({ e: 'cmd', idx: e.cmdIdx, cmd: e.cmd });
const ISSUES = new Set(['issue', 'sdkIssue']);
const entriesOf = (e) => {
  if (e.t === 'consume') return [e.entry];
  return ISSUES.has(e.t) ? [cmdEntry(e)] : [];
};
const byIdx = (a, b) => a.idx - b.idx;
const keyed = (x) => [x.idx, x];
// Explicit fixture entries override the entries inferred from the trace.
const journalAfter = (before, trace, own = []) => [...new Map(
  [...before, ...trace.flatMap(entriesOf), ...own].map(keyed)).values()]
  .sort(byIdx);
const extraId = (_, i) => ({ e: 'notif', idx: i + 5, of: 2,
  value: { invocationId: 'child:0' } });
const nextAttempt = (done, spec, n) => {
  const trace = spec.trace.flatMap(expand);
  for (let i = 0; i < spec.repeatLast; i += 1) trace.push(trace.at(-1));
  const journalIn = done.at(-1)?.journalOut ?? [];
  const own = spec.extraIds ? Array.from({ length: spec.extraIds }, extraId)
    : spec.journal;
  const journalOut = journalAfter(journalIn, trace, own);
  return [...done, { n, journalIn, journalOut, trace, effects: [],
    end: { kind: spec.end, at: trace.length - 1,
      ...(spec.detail ? { detail: spec.detail } : {}) } }];
};
const historyOf = (fx) => ({ program: PROGRAMS.get(fx.program),
  attempts: fx.attempts.reduce(nextAttempt, []), outcome: null,
  children: [] });
const verdictOf = (result) => (result === null ? 'accept' : result.msg);
const fixtureProblem = (fx) => {
  const history = historyOf(fx);
  const path = historyFailure(history);
  if (path !== null) return `${fx.name}: does not decode at ${path}`;
  const got = verdictOf(oracle(history));
  return got === fx.expect ? null
    : `${fx.name}: gave "${got}", expected "${fx.expect}"`;
};
const problems = SET.fixtures.map(fixtureProblem).filter(Boolean);
console.log(`fixtures: ${SET.fixtures.length}, failing: ${problems.length}`);
const byId = (id) => (p) => p.id === id;
const H = predicates.find(byId('H'));
const S15 = predicates.find(byId('S15'));
const total = { judged: 0, undecoded: 0, oracleRejects: 0,
  predicateRejects: 0, failing: [], hRejected: [], message: [] };
const searchName = ({ index, mutant }) => `${index}/${mutant ?? '-'}`;
const nameOf = (h) => (typeof h === 'string' ? h
  : `${searchName(h)}/${h.leaf}`);
const knownName = (k) => nameOf(k.history);
const listOf = (h, o, p) => o !== 'accept' && p !== 'accept' ? 'message'
  : h ? 'failing' : 'hRejected';
const judge = (id, history) => {
  if (historyFailure(history) !== null) {
    total.undecoded += 1;
    return;
  }
  total.judged += 1;
  const hAccepts = H.check(history) === null;
  const o = verdictOf(oracle(history));
  const p = verdictOf(S15.check(history));
  if (o !== 'accept') total.oracleRejects += 1;
  if (hAccepts && p !== 'accept') total.predicateRejects += 1;
  if (o === p) return;
  const list = listOf(hAccepts, o, p);
  total[list].push({ name: nameOf(id), tier: typeof id !== 'string',
    list, o, p });
};
const isObject = (v) => v !== null && typeof v === 'object';
const isHistory = (v) => isObject(v) && Object.hasOwn(v, 'attempts');
const joined = (prefix, k) => (prefix === '' ? k : `${prefix}:${k}`);
const isPair = (v) => Array.isArray(v) && v.length === 2
  && typeof v[0] === 'string';
const named = (prefix, value, top = prefix) => {
  if (isHistory(value)) return [[prefix, value]];
  if (isPair(value)) return [[joined(top, value[0]), value[1]]];
  const under = ([k, v]) => named(joined(prefix, k), v, top);
  return isObject(value) ? Object.entries(value).flatMap(under) : [];
};
const ISSUE55 = { 'A-S13': A13, 'B-S13': B13, 'C-S13': C13, 'B-S15': B15,
  'C-S15': C15 };
const issue55 = ([k, file]) => [`issue55/${k}`, file.history];
const replayed = ([name, program, path]) =>
  [`causes/${name}`, replay(model, program, path)];
const fixedInputs = () => [...named('', HISTORIES), ...named('SEEDS', SEEDS),
  ...Object.entries(ISSUE55).map(issue55), ...PATHS.map(replayed)];
const [malformed] = named('', [['malformed', {}]]);
if (malformed?.[0] !== 'malformed' || historyFailure(malformed[1]) === null) {
  console.error('FAIL malformed named corpus pair did not reach the decoder');
  process.exit(1);
}
const isRep = (entry) => entry.index === entry.rep;
const representatives = () => Iterator.from(selected(BOUNDS, 'main'))
  .filter(isRep);
const isCount = (n) => Number.isSafeInteger(n) && n >= 0;
const isMutant = (key) => typeof key === 'string'
  && Object.hasOwn(model.MUTANTS, key);
const validSearch = ({ index, mutant, leaf }) => {
  const atIndex = (entry) => entry.index === index;
  return isCount(index) && isCount(leaf)
    && (mutant === null || isMutant(mutant)) && representatives().some(atIndex);
};
for (const { history } of KNOWN) {
  if (typeof history === 'string') continue;
  if (isObject(history) && validSearch(history)) continue;
  console.error('FAIL invalid KNOWN search identity', history);
  process.exit(1);
}
const run = { programs: 0, leaves: 0, skipped: [], incomplete: [],
  coverage: new Map() };
const search = (entry, mutant) => {
  const pending = [];
  let leaf = 0;
  const judgeLeaf = (state) => {
    judge({ index: entry.index, mutant, leaf }, model.history(state));
    leaf += 1;
  };
  const bufferLeaf = (state) => pending.push(state);
  // A fixed-run search may be capped, so defer even decoding its leaves.
  const found = explore(entry.program, {
    limits: limitsFor(entry.program, 'main'),
    ...(mutant === null ? {} : { mutant }),
  }, CAP, FULL ? judgeLeaf : bufferLeaf);
  const label = mutant === null ? `${entry.index}` : `${entry.index}/${mutant}`;
  if (found.capped) (FULL ? run.incomplete : run.skipped).push(label);
  if (found.capped && !FULL) return false;
  pending.forEach(judgeLeaf);
  run.coverage.set(searchName({ index: entry.index, mutant }), found);
  run.leaves += leaf;
  return true;
};
const input4 = () => {
  const finished = [];
  for (const entry of representatives().take(LIMIT)) {
    run.programs += 1;
    if (search(entry, null)) finished.push(entry);
    if (!FULL && finished.length === FIXED_REPS) return finished;
  }
  if (!FULL) problems.push(`fixed run finished only ${finished.length}`);
  return finished;
};
const searchMutant = (entries) => (mutant) => {
  const { judged, oracleRejects } = total;
  for (const entry of entries) search(entry, mutant);
  return { mutant, judged: total.judged - judged,
    rejects: total.oracleRejects - oracleRejects };
};
const reportList = (list) => {
  console.log(`${list} list: ${total[list].length}`);
  for (const r of total[list])
    console.log(`  ${r.name}: oracle ${r.o}; S15 ${r.p}`);
};
const matches = (k, r) => knownName(k) === r.name && k.list === r.list
  && k.oracle === r.o && k.predicate === r.p;
const unlisted = (r) => {
  if (FULL && r.tier && r.list !== 'failing') return false;
  const listed = (k) => matches(k, r);
  return !KNOWN.some(listed);
};
// An uncapped search covers even a leaf number that no longer exists.
const covered = (history) => {
  if (typeof history === 'string') return true;
  const found = run.coverage.get(searchName(history));
  return found !== undefined && (!found.capped || history.leaf < found.leaves);
};
const checkKnown = (k) => {
  const name = knownName(k);
  if (!covered(k.history)) return [name];
  const stillMatches = (r) => matches(k, r);
  const why = `KNOWN ${name} is stale`;
  if (!total[k.list]?.some(stillMatches)) problems.push(why);
  return [];
};
const mutantLine = (m) => `  ${m.mutant}: ${m.judged} histories, ` +
  `oracle rejects ${m.rejects}`;
const report = (mutants) => {
  console.log(`programs ${run.programs}, leaves ${run.leaves}`);
  console.log(`skipped (capped): ${run.skipped.length} ${run.skipped}`);
  console.log(`incomplete (capped): ${run.incomplete.length}`, run.incomplete);
  console.log(`judged ${total.judged}, undecoded ${total.undecoded}, ` +
    `KNOWN ${KNOWN.length}`);
  LISTS.forEach(reportList);
  console.log(`input 5 (${mutants.length} mutants):`);
  for (const m of mutants) console.log(mutantLine(m));
  console.log(`H accepts, S15 rejects: ${total.predicateRejects}`);
};
const started = Date.now();
const fixed = fixedInputs();
for (const [name, history] of fixed) judge(name, history);
console.log(`inputs 1 to 3: ${fixed.length} histories`);
const finished = input4();
const mutantEntries = FULL ? representatives().take(25).toArray()
  : finished.slice(0, 5);
report(Object.keys(model.MUTANTS).map(searchMutant(mutantEntries)));
const outside = KNOWN.flatMap(checkKnown);
console.log(`KNOWN outside coverage: ${outside.length} ${outside}`);
const rowsOf = (list) => total[list];
for (const r of LISTS.flatMap(rowsOf).filter(unlisted)) {
  problems.push(`not in KNOWN: ${r.list} ${r.name}`);
}
if (total.predicateRejects === 0)
  problems.push('no history that H accepts is rejected by S15');
console.log(`time ${((Date.now() - started) / 1000).toFixed(1)} s`);
for (const p of problems) console.log(`FAIL ${p}`);
process.exitCode = Number(problems.length > 0);
console.log(process.exitCode === 0 ? 'all passed' : 'FAILED');

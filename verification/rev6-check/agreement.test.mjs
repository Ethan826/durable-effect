// Agreement test (de-21 ruling 4, widened by R17, narrowed by R19). Run:
// node agreement.test.mjs. On each hand-built history and each mutant of
// the valid seeds, H's halves give the same message; where H accepts, each
// statement's predicate and monitor accept or reject alike; where H
// rejects, each gives a verdict without throwing. A mutant inserts,
// deletes, moves or duplicates a trace event; changes a field to another
// value the format allows there (hschema.swaps.mjs); renames an op to an
// undeclared one; or changes the stream (an item copied in, duplicated or
// moved, one after invocationEnd, or one whose kind is no string). The
// statements judge every mutant that decodes (H0); H alone judges the
// rest. Differences that do not fail are listed.
//
// Provenance. Differential testing: two implementations of one
// specification, written apart, run on the same inputs, and any difference
// is a fault in one (W. M. McKeeman, "Differential Testing for Software",
// Digital Technical Journal 10(1), 1998). Inputs come from fast-check's
// seeded arbitraries, replayable and shrunk to a smallest counterexample
// (N. Dubien, fast-check; after K. Claessen and J. Hughes, "QuickCheck",
// ICFP 2000). Mutants are built valid by construction, not filtered.

import fc from 'fast-check';
import { predicates } from './predicates.mjs';
import { monitors } from './monitors.mjs';
import { historyFailure } from './hschema.mjs';
import { LISTED } from './hschema.values.mjs';
import { mutableFields, pick, setOther, COVER_LABELS, streamOf, historyOf }
  from './hschema.swaps.mjs';
import { SEEDS, HISTORIES } from './predicates.test.mjs';

// The fixed run: fast-check's seed, and the mutants per seed and kind.
const SEED = 20261219;
const RUNS = 20;

const msgOf = (run) => {
  try { return run()?.msg ?? null; } catch (e) { return `threw ${e.message}`; }
};
const byId = new Map(predicates.map((p) => [p.id, p]));
const H = monitors.find((m) => m.id === 'H');
const runStream = (m, s) => () => m.verdict(s.reduce(m.step, m.init()));

// R19: a throw fails any check; H's halves give the same message; a
// statement's halves accept or reject alike where H accepts the history
// (`strict`). Where H rejects it, a statement need only give a verdict.
const threw = (m) => `${m}`.startsWith('threw');
const fails = ([id, p, q, strict]) => threw(p) || threw(q)
  || (id === 'H' ? p !== q : strict && (p === null) !== (q === null));

// [id, predicate's message, monitor's, strict] for each check whose
// halves differ; a history that does not decode is judged by H alone.
const rowOf = (h, strict) => (m) => [m.id,
  msgOf(() => byId.get(m.id).check(h)), msgOf(runStream(m, streamOf(h))),
  strict];
const verdicts = (h, ms = monitors) => {
  const strict = msgOf(() => byId.get('H').check(h)) === null;
  return (historyFailure(h) ? [H] : ms).map(rowOf(h, strict))
    .filter(([, p, q]) => p !== q || threw(p));
};

const wordings = new Map();
const noteWording = (name) => ([id, p, q]) => {
  const key = `${id}: predicate "${p}", monitor "${q}"`;
  if (!wordings.has(key)) wordings.set(key, name);
};

// ---------------------------------------------- fields and their values

// The persisted journal is one list: each journalIn and journalOut is a
// prefix of the last journalOut (HISTORY.md, "Attempt"). An entry is
// changed there (mutableFields) and copied to each journal that held the
// same entry.
const sameEntry = (last) => ([j, i]) =>
  JSON.stringify(j[i]) === JSON.stringify(last[i]);
const sharedEntries = (h, last) => h.attempts.flatMap((a) =>
  [a.journalIn, a.journalOut].flatMap((j) => j.map((x, i) => [j, i])))
  .filter(sameEntry(last));
const changed = { what: '' };
// Changes the field `slot` names, and says how.
const applied = ([obj, k, values, at, then], n) => {
  const old = JSON.stringify(obj[k]);
  setOther(obj, k, values, n);
  then?.();
  return `${at}: ${old} -> ${JSON.stringify(obj[k])}`;
};
// The changes F2 asked for that the run made into a history that decodes.
const covered = new Set();
const changeOne = (h, a, r) => {
  const last = h.attempts.at(-1).journalOut;
  const shared = sharedEntries(h, last);
  const slot = pick(mutableFields(h), r.f);
  changed.what = applied(slot, r.v);
  shared.forEach(([j, i]) => { j[i] = structuredClone(last[i]); });
  if (slot[5] && !historyFailure(h)) covered.add(slot[5]);
};

// Renames the op an event names (its own, or its command's) to one the
// program does not declare; with none, the end kind changes instead.
const namesOp = (e) => typeof (e.op ?? e.cmd?.op) === 'string';
const renameOne = (h, a, r) => {
  const named = a.trace.filter(namesOp);
  if (!named.length) return setOther(a.end, 'kind', LISTED['end:kind'], r.v);
  const e = pick(named, r.p);
  (typeof e.op === 'string' ? e : e.cmd).op = pick(['undeclared', 'zz9'],
    r.v);
};

const MUTATE = {
  insert: (h, a, r) => {
    const donor = pick(h.attempts, r.f).trace;
    if (donor.length) {
      a.trace.splice(r.q % (a.trace.length + 1), 0,
        structuredClone(pick(donor, r.v)));
    }
  },
  delete: (h, a, r) => { a.trace.splice(r.p % a.trace.length, 1); },
  move: (h, a, r) => a.trace.splice(r.q % a.trace.length, 0,
    ...a.trace.splice(r.p % a.trace.length, 1)),
  duplicate: (h, a, r) => a.trace.splice(r.p % a.trace.length + 1, 0,
    structuredClone(a.trace[r.p % a.trace.length])),
  change: changeOne, rename: renameOne,
};
// An attempt with no trace gets its end kind changed instead.
const mutant = (h, kind, r) => {
  const c = structuredClone(h);
  const a = pick(c.attempts, r.k);
  if (a.trace.length || kind === 'change') MUTATE[kind](c, a, r);
  else setOther(a.end, 'kind', LISTED['end:kind'], r.v);
  return c;
};

// The stream's mutations, and its judging: a stream in the format's order
// is a history's stream, judged as any mutant; the H monitor rejects any
// other without throwing.
const BAD_KINDS = [5, null, { toString: null }, ['event'], 'constructor',
  'impossible'];
const copyOf = (s, n) => structuredClone(pick(s, n));
const STREAM = [(s, r) => s.splice(r.q % (s.length + 1), 0, copyOf(s, r.v)),
  (s, r) => s.splice(r.p % s.length + 1, 0, copyOf(s, r.p)),
  (s, r) => s.splice(r.q % s.length, 0, ...s.splice(r.p % s.length, 1)),
  (s, r) => s.splice(r.q % (s.length + 1), 0,
    { ...copyOf(s, r.v), s: pick(BAD_KINDS, r.f) }),
  (s, r) => s.push(copyOf(s, r.v))];
const LETTER = { program: 'p', attemptStart: 'a', event: 'e',
  attemptEnd: 'z', invocationEnd: 'f' };
const letterOf = (it) => (typeof it?.s === 'string'
  && Object.hasOwn(LETTER, it.s) ? LETTER[it.s] : 'x');
// Where a mutated stream first differs from the original, for a report.
const firstChange = (before, after) => {
  const k = after.findIndex((it, i) => it !== before[i]);
  return `item ${k} (was ${before.indexOf(after[k])}, length ${
    before.length}): ${JSON.stringify(after[k])}`;
};
const streamVerdicts = (h, r) => {
  const s = streamOf(h);
  const before = [...s];
  pick(STREAM, r.k)(s, r);
  changed.what = firstChange(before, s);
  if (/^p(ae*z)*f$/.test(s.map(letterOf).join(''))) {
    return verdicts(historyOf(s));
  }
  const got = msgOf(runStream(H, s));
  return got === null || threw(got) ? [['H', 'a verdict', got]] : [];
};

const judge = (h, kind, r) => (kind === 'stream' ? streamVerdicts(h, r)
  : verdicts(mutant(h, kind, r)));
const KINDS = [...Object.keys(MUTATE), 'stream'];
const params = fc.record({ k: fc.nat(), p: fc.nat(), q: fc.nat(),
  f: fc.nat(), v: fc.nat() });

// ------------------------------------------------------------- runner

let failures = 0;
const SHOWN = 20;
const report = (ok, label) => {
  if (ok) return;
  failures += 1;
  if (failures <= SHOWN) console.log(`FAIL ${label}`);
};
const shown = (ds) => ds.map(([id, p, q]) =>
  `${id}: predicate "${p}", monitor "${q}"`).join('; ');

const corpusStep = () => HISTORIES.forEach(([name, h]) => {
  const vs = verdicts(h);
  report(!vs.some(fails), `corpus ${name}: ${shown(vs.filter(fails))}`);
  vs.filter((d) => !fails(d)).forEach(noteWording(`corpus ${name}`));
});

// One seed and kind: fast-check's fixed run of RUNS mutants.
const mutantStep = (counts) => ([name, h]) => KINDS.forEach((kind) => {
  const holds = (r) => {
    counts.n += 1;
    const vs = judge(h, kind, r);
    vs.filter((d) => !fails(d)).forEach(noteWording(`${kind} of ${name}`));
    return !vs.some(fails);
  };
  const out = fc.check(fc.property(params, holds),
    { seed: SEED, numRuns: RUNS });
  const ce = out.counterexample?.[0];
  changed.what = '';
  const found = ce ? judge(h, kind, ce).filter(fails) : [];
  report(!out.failed, `${kind} of ${name}: ${ce ? `${shown(found)}, r ${
    JSON.stringify(ce)} ${changed.what}` : out.errorInstance}`);
});

// Gate integrity: a monitor that never sees trace events is caught.
const blinded = (m) => ({ ...m, step: (M, item) =>
  (item.s === 'event' ? M : m.step(M, item)) });
const blindStep = () => ['H', 'S7', 'S12'].forEach((id) => {
  const blind = blinded(monitors.find((m) => m.id === id));
  report(HISTORIES.some(([, x]) => verdicts(x, [blind]).some(fails)),
    `a blind ${id} monitor is caught`);
});
// R19: where H rejects a history that decodes, a statement monitor that
// throws is still caught.
const throwing = { ...monitors.find((m) => m.id === 'S7'),
  step: () => { throw new Error('control'); } };
const hRejects = ([, x]) => !historyFailure(x)
  && byId.get('H').check(x) !== null;
const throwCaught = ([, x]) => verdicts(x, [throwing]).some(fails);
const throwStep = () => report(HISTORIES.filter(hRejects).some(throwCaught),
  'a throwing S7 monitor is caught where H rejects');

const main = () => {
  const counts = { n: 0 };
  const started = performance.now();
  corpusStep();
  SEEDS.forEach(mutantStep(counts));
  blindStep();
  throwStep();
  const missed = COVER_LABELS.filter((c) => !covered.has(c));
  report(!missed.length, `the run decodes after a change of ${missed}`);
  const secs = ((performance.now() - started) / 1000).toFixed(1);
  console.log(`seed ${SEED}, ${RUNS} runs per seed and kind: ${SEEDS.length}`
    + ` seeds x ${KINDS.length} kinds, ${counts.n} mutants, ${secs} s`);
  console.log(`\nDifferences that do not fail (listed; R19):`);
  wordings.forEach((name, key) => console.log(`  ${key} (first: ${name})`));
  if (failures > SHOWN) console.log(`(${failures - SHOWN} more not shown)`);
  console.log(failures ? `\n${failures} failure(s)` : '\nall passed');
  process.exit(failures ? 1 : 0);
};

main();

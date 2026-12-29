// Self-test for merged.mjs. Run: node merged.test.mjs
// On small programs it builds, checks that:
// - the node cap counts only interior nodes explored: a search capped at
//   exactly its node count is not reported capped, one node fewer is;
// - leaves are tallied at every arrival, not merged: `leaves` exceeds the
//   number of distinct leaf keys on a program that reaches a leaf twice;
// - leaving the monitors' indexed program `P` out of the key changes no
//   node count: a search written here, keyed with `P`, explores as many
//   interior nodes as `explore`.
// Prints `all passed` and exits 0, or one FAIL line per failure, exit 1.
import * as model from './model.mjs';
import { monitors } from './monitors.mjs';
import { explore } from './merged.mjs';

let failures = 0;
const report = (ok, label, extra = '') => {
  if (!ok) failures += 1;
  if (!ok) console.log(`FAIL ${label}${extra}`);
};

const capProgram = { fibers: [{ id: 'f0', daemon: false, body: [
  { s: 'run', op: 'r1', behaviour: 'ok', deadline: 1 },
  { s: 'await', op: 'r1' },
] }] };
const limits = { attempts: 1, cancels: 1, ticks: 0, readings: [0] };
const options = { limits };

// The cap: N interior nodes fit under cap N and not under cap N - 1.
const checkCap = () => {
  const { nodes } = explore(capProgram, options);
  const atCap = explore(capProgram, options, nodes);
  const below = explore(capProgram, options, nodes - 1);
  console.log(`cap program: ${nodes} interior nodes`);
  report(!atCap.capped, `cap ${nodes} reports capped: false`);
  report(below.capped, `cap ${nodes - 1} reports capped: true`);
};

// Feeds a whole stream to each monitor from init(); returns its states.
const runMonitor = (m, items) => {
  let state = m.init();
  for (const item of items) state = m.step(state, item);
  return state;
};
const statesOf = (items) => monitors.map((m) => runMonitor(m, items));

const withoutP = (state) => ({ a: state.a, x: state.x,
  verdict: state.verdict });
const leafKey = (leaf) => model.stateKey(leaf) + '\u0000' +
  JSON.stringify(statesOf(model.streamOf(leaf)).map(withoutP));

// Leaf arrivals: `leaves` equals the number of onLeaf calls, counted
// before any deduplication, and exceeds the number of distinct leaves
// when a leaf is reached by two paths.
const checkArrivals = () => {
  const keys = new Set();
  let calls = 0;
  const collect = (leaf) => { calls += 1; keys.add(leafKey(leaf)); };
  const { leaves } = explore(capProgram, options, Infinity, collect);
  console.log(`cap program: ${leaves} leaf arrivals, ${calls} onLeaf ` +
    `calls, ${keys.size} distinct leaves`);
  report(leaves === calls, 'leaves equals onLeaf calls',
    `: ${leaves} leaves, ${calls} calls`);
  report(calls > keys.size, 'onLeaf is called at every arrival',
    `: ${calls} calls, ${keys.size} distinct`);
};

// A search of its own, keyed on the model key and the full monitor states
// with `P`; leaves are not stored and `nodes` counts interior nodes only.
const step = (states, item) => states.map((s, k) => monitors[k].step(s, item));
const advance = (states, items, from) => items.slice(from).reduce(step, states);
const fullKey = (state, states) =>
  model.stateKey(state) + '\u0000' + JSON.stringify(states);

const childOf = (state, states, fed) => (choice) => {
  const child = model.step(state, choice);
  const items = model.streamOf(child);
  return { state: child, states: advance(states, items, fed),
    fed: items.length };
};

const countWithP = (program) => {
  const seen = new Set();
  const start = model.initial(program, options);
  const items = model.streamOf(start);
  const initial = monitors.map((m) => m.init());
  const stack = [{ state: start, states: advance(initial, items, 0),
    fed: items.length }];
  while (stack.length > 0) {
    const { state, states, fed } = stack.pop();
    const next = model.choices(state);
    const key = next.length > 0 ? fullKey(state, states) : null;
    if (key === null || seen.has(key)) continue;
    seen.add(key);
    stack.push(...next.map(childOf(state, states, fed)));
  }
  return seen.size;
};

// Every 7th program at 1 fiber, 2 statements, 1 operation, and the cap one.
const everySeventh = (_, i) => i % 7 === 0;
const keyPrograms = () => [capProgram, ...[...model.programs(
  { fibers: 1, statements: 2, ops: 1 })].filter(everySeventh)];

const checkKey = () => {
  const programs = keyPrograms();
  for (const program of programs) {
    const want = countWithP(program);
    const { nodes } = explore(program, options);
    report(nodes === want, `nodes equal with P in the key`,
      `: ${JSON.stringify(program)} explore ${nodes}, with P ${want}`);
  }
  console.log(`key: ${programs.length} programs compared`);
};

checkCap();
checkArrivals();
checkKey();
console.log(failures ? `\n${failures} failure(s)` : '\nall passed');
process.exit(failures ? 1 : 0);

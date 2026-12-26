// Exhaustive exploration with sound state merging (issue #48, step 7).
// A node is a model state together with every monitor's state. Two nodes
// with the same model key (model.stateKey, checked by statekey.check.mjs)
// and the same monitor states have the same future and the same verdicts,
// because each monitor's verdict depends only on its state and the items
// still to come (monitors.mjs, checked against predicates.mjs by
// monitors.test.mjs). So an interior node already explored is skipped.
//
// Leaves (nodes with no choices) are never keyed or merged: every leaf
// arrival is judged, passed to onLeaf and counted. A path merged at an
// interior node is not followed to its leaves, so only one past's
// continuation is explored; merged.check.mjs measures what that hides.
//
// Pair predicates (S1 to S3 and S10 across two histories) compare whole
// histories and cannot be merged; they run in the sampled tier.
import { createHash } from "node:crypto";
import * as model from "./model.mjs";
import { monitors } from "./monitors.mjs";

const digest = (text) => createHash("sha256").update(text).digest("base64");

// With FREEZE=1 every monitor state is deep-frozen, so a step that writes
// in place to a state shared with another path throws instead of silently
// corrupting it (the monitors use copy-on-write).
const freezing = process.env.FREEZE === "1";
const deepFreeze = (value) => {
  if (value === null || typeof value !== "object") return value;
  if (Object.isFrozen(value)) return value;
  for (const key of Object.keys(value)) deepFreeze(value[key]);
  return Object.freeze(value);
};
const settle = freezing ? deepFreeze : (m) => m;

// Feeds the stream items after `from` to every monitor; returns new states.
const feed = (states, items, from) => {
  let next = states;
  for (let i = from; i < items.length; i += 1) {
    next = next.map((m, k) => settle(monitors[k].step(m, items[i])));
  }
  return next;
};

// Every monitor state holds P, the indexed program, which is the same
// for the whole search; the key leaves it out.
const keyPart = (m) => ({ a: m.a, x: m.x, verdict: m.verdict });
const monitorKey = (states) => JSON.stringify(states.map(keyPart));

// UNSOUND_KEY=1 is a control for merged.check.mjs: it merges on the
// monitor states alone, ignoring the model state, which can hide failures.
const unsound = process.env.UNSOUND_KEY === "1";
const nodeKey = (state, states) => unsound ? digest(monitorKey(states))
  : digest(model.stateKey(state) + "\u0000" + monitorKey(states));

const verdicts = (states) => states
  .map((m, k) => [monitors[k].id, monitors[k].verdict(m)])
  .filter(([, v]) => v !== null);

// The choice labels from the root to a node, for a witness.
const pathOf = (link) => {
  const labels = [];
  for (let at = link; at !== null; at = at.prev) labels.push(at.choice);
  return labels.reverse();
};

// Records a leaf's failing verdicts, keeping the first witness per id.
const judgeLeaf = (failures, states, link) => {
  for (const [id, verdict] of verdicts(states)) {
    if (!failures.has(id)) failures.set(id, { verdict, path: pathOf(link) });
  }
};

// The child of an interior node under one choice, with its monitor states.
const childAt = ({ state, states, fed, link }, choice) => {
  const child = model.step(state, choice);
  const items = model.streamOf(child);
  return { state: child, states: feed(states, items, fed),
    fed: items.length, link: { choice, prev: link } };
};

// The children of an interior node, one per choice.
const childrenOf = (node, next) =>
  next.map((choice) => childAt(node, choice));

const rootOf = (program, options) => {
  const start = model.initial(program, options);
  const items = model.streamOf(start);
  const fresh = monitors.map((m) => settle(m.init()));
  return { state: start, states: feed(fresh, items, 0),
    fed: items.length, link: null };
};

/**
 * Explores one program exhaustively under `options` (model options, e.g.
 * { mutant, limits }). Returns `nodes` (interior nodes explored), `leaves`
 * (leaf arrivals), the first witness per failing monitor, and whether a
 * new interior node was due after `cap` had been explored. `onLeaf(state)`
 * is called at every leaf arrival (each state still carries its history).
 */
export const explore = (program, options = {}, cap = Infinity,
  onLeaf = null) => {
  const seen = new Set();
  const failures = new Map();
  const stack = [rootOf(program, options)];
  let nodes = 0;
  let leaves = 0;
  while (stack.length > 0) {
    const node = stack.pop();
    const next = model.choices(node.state);
    if (next.length === 0) {
      leaves += 1;
      if (onLeaf !== null) onLeaf(node.state);
      judgeLeaf(failures, node.states, node.link);
      continue;
    }
    const key = nodeKey(node.state, node.states);
    if (seen.has(key)) continue;
    if (nodes >= cap) return { nodes, leaves, failures, capped: true };
    seen.add(key);
    nodes += 1;
    // One push per child: spreading 150,000 choices overflows the call.
    for (const child of childrenOf(node, next)) stack.push(child);
  }
  return { nodes, leaves, failures, capped: false };
};

// budget.mjs: the time budget of tier.mjs (issue #57). runShares runs
// each share of the work on a worker of its own. The run ends in one of
// three ways: every worker is done ("complete"), a worker fails before
// it is done ("error"), or the budget runs out ("stopped"). When it
// ends, every worker still running is terminated. Its clock, its timer
// and its workers are parameters, so budget.test.mjs can drive it with
// fakes and make the budget run out at a chosen point.
//
// deps = { budget, start, now, timer: { set, clear }, spawn, keep }:
// budget is in seconds, or null for no budget; start is the time, in
// now()'s milliseconds, at which the budget's clock started.
// spawn(share, on) starts a worker on a share and returns { terminate };
// the worker calls on.record(r), on.done(), on.error(cause) and
// on.exit(code). keep(r) takes each record accepted. Every callback runs
// on the caller's thread, one at a time, so the timer cannot fire in the
// middle of keep. Once the run has ended, callbacks change nothing: a
// record that arrives after the timer fired is not kept, and the exit a
// termination causes is not a crash.
//
// runShares resolves to { status, error, accepted, unfinished }: error
// is the failure's text or null, accepted the number of records kept,
// unfinished the indices left without a record, in ascending order.
// workerSpawner gives tier.mjs a spawn that starts real worker threads.
import { Worker } from "node:worker_threads";

const MAX_BUDGET = 86_400;

/** True when text is a budget in seconds: a decimal integer to 86400. */
export const isBudget = (text) =>
  /^[0-9]+$/.test(text) && Number(text) <= MAX_BUDGET;

const unfinishedLine = (index) => `unfinished ${index}`;

/** The lines tier.mjs prints when the budget stops a run. */
export const stoppedLines = (unfinished) =>
  [...unfinished.map(unfinishedLine), "TIER STOPPED"];

const numeric = (a, b) => a - b;

// Ends the run, once: clears the timer, terminates every worker still
// running and resolves. A terminated worker's exit then changes nothing.
const settle = (run, status, error = null) => {
  if (run.ended) return;
  run.ended = true;
  if (run.timer !== null) run.deps.timer.clear(run.timer);
  for (const slot of run.live) slot.worker.terminate();
  run.resolve({ status, error, accepted: run.accepted,
    unfinished: [...run.pending].sort(numeric) });
};

// The timer's callback. If every index already has a record (the last
// one came, its worker's done had not), the run is complete.
const expire = (run) =>
  settle(run, run.pending.size === 0 ? "complete" : "stopped");

const accept = (run, r) => {
  if (run.ended) return;
  run.deps.keep(r);
  run.pending.delete(r.index);
  run.accepted += 1;
};

const finishOne = (run, slot) => {
  slot.done = true;
  run.live.delete(slot);
  if (run.live.size === 0) settle(run, "complete");
};

// After done, an exit changes nothing; before it, the share is lost.
const crash = (run, slot, error) => {
  if (slot.done) return;
  run.live.delete(slot);
  settle(run, "error", error);
};

const handlersFor = (run, slot) => ({
  record: (r) => accept(run, r),
  done: () => finishOne(run, slot),
  error: (cause) => crash(run, slot, `a worker failed: ${cause.message}`),
  exit: (code) =>
    crash(run, slot, `a worker exited with code ${code} unfinished`),
});

const startSlot = (run, share) => {
  const slot = { done: false, worker: null };
  slot.worker = run.deps.spawn(share, handlersFor(run, slot));
  run.live.add(slot);
};

// The milliseconds of the budget left, or null without a budget. A clock
// set back must not lengthen the budget: a zero budget is settled before
// the clock is read, and time used is never taken as negative.
const timeLeft = (deps) => {
  if (deps.budget === null) return null;
  if (deps.budget === 0) return 0;
  const used = Math.max(0, deps.now() - deps.start);
  return deps.budget * 1000 - used;
};

/** A spawn for runShares: a worker thread running url on one share. */
export const workerSpawner = (url, job) => (indices, on) => {
  const worker = new Worker(url, { workerData: { ...job, indices },
    resourceLimits: { maxOldGenerationSizeMb: 6144 } });
  // A record comes as a message; only the main thread writes the file.
  const onMessage = (message) => message.done === true ? on.done()
    : on.record(message.record);
  worker.on("message", onMessage);
  worker.on("error", on.error);
  worker.on("exit", on.exit);
  const terminate = () => void worker.terminate();
  return { terminate };
};

/** Runs each share on a worker until the run ends; see the header. */
export const runShares = (deps, shares) => {
  const begin = (resolve) => {
    const run = { deps, resolve, ended: false, timer: null, accepted: 0,
      live: new Set(), pending: new Set(shares.flat()) };
    if (shares.length === 0) return settle(run, "complete");
    // Read just before any worker starts, after the record file.
    const left = timeLeft(deps);
    if (left !== null && left <= 0) return settle(run, "stopped");
    const fire = () => expire(run);
    if (left !== null) run.timer = deps.timer.set(fire, left);
    for (const share of shares) startSlot(run, share);
    return undefined;
  };
  return new Promise(begin);
};

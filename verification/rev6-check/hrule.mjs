// The check H (HISTORY.md, "Why each event happened", rules H1 to H7). H
// derives every recorded field again from the journal, the program text
// and the events that carry no new field, and fails on any difference.
// It is a checker for a written contract, not a new algorithm: each rule
// below names the part of the contract it checks. It shares no code with
// the model or the monitors.
//
// A rule returns its earliest failure in the attempt, or null; H reports
// the first rule, in the order below, that fails. Each rule has an id so
// that a test can remove it and show the verdict it decides flips (gate
// integrity); removing "H3" removes every H3 rule.

import { programIndex, attemptIndex } from './hrule.index.mjs';
import { decodedThen } from './hrule.h0.mjs';
import * as h1 from './hrule.h1.mjs';
import * as h2 from './hrule.h2.mjs';
import * as h3 from './hrule.h3.mjs';
import * as h45 from './hrule.h45.mjs';
import * as h67 from './hrule.h67.mjs';

// H's rules after H0, which decodes the whole history first (de-21), so
// every field the format lists is present and no rule checks that one is.
// They are reported in this order: placement and who issued what (H1,
// H2), then what is owed (H3, H7), then releases, interrupts and
// deliveries (H4 to H6).
const PLACEMENT = [
  ['H2.by', h2.by],                 // H2: the cause fits the command
  ['H1.foreign', h1.foreign],       // Terms: foreign resumes out of scope
  ['H1.afterEnd', h1.afterEnd],     // End: nothing after an output end
  ['H1.consume', h1.consume],       // H1: consumes carry journalOut's entry
  ['H1.sampleOwner', h1.sampleOwner], // H1: sample ownership (C19)
  ['H1.sample', h1.sample],         // H1: a turn's first issue, its sample
  ['H1.place', h1.place],           // H1: turn work, handler events
  ['H1.deadline', h1.deadline],     // H1: deadline right after its run
  ['H1.link', h1.link],             // H1: a link in its predecessor's turn
  ['H1.cause', h1.cause],           // Terms: journal turns' cause entries
  ['H1.latch', h1.latch],           // Terms: no turn once closing latched
  ['H1.local', h1.local],           // Terms, H1: closing's one local turn
  ['H1.mismatch', h1.mismatch],     // Terms, "Ends": a real mismatch
  ['H2.sample', h2.sample],         // H2: a sample for no fiber
  ['H2.stmt', h2.stmt],             // H2: a fiber's statement, once
  ['H2.link', h2.link],             // H2, Terms: one next link, its ms
  ['H2.deadline', h2.deadline],     // H2: one deadline sleep per run
];
const OWED = [
  ['H3.extra', h3.extra],           // H3: only owed (both directions)
  ['H3.id', h3.ids],                // H3: what a first id owes
  ['H3.release', h3.releases],      // H3: what a release owes
  ['H3.output', h3.output],         // H3: the output rule
  ['H3.sendResult', h3.sendResult], // H3: a send has no result notif
  ['H7', h67.order],                // H7: issue before use
];
const EFFECTS = [
  ['H4.holder', h45.holder],        // H4: a release names a holder
  ['H4.race', h45.race],            // H4: cause race
  ['H4.interrupt', h45.interrupt],  // H4: cause interrupt
  ['H4.exit', h45.exit],            // H4: cause exit
  ['H4.sameTurn', h45.sameTurn],    // H4: the same-turn release rule
  ['H4.output', h45.output],        // H4: nothing held at output
  ['H5.timeout', h45.timeout],      // H5: timeout never
  ['H5.cancel', h45.cancel],        // H5: cancel
  ['H5.exit', h45.exitCause],       // H5: exit
  ['H5.closing', h45.closing],      // H5: closing
  ['H5.race', h45.raceCause],       // H5: race
  ['H6.latch', h67.latched],        // Terms, H6: nothing after the latch
  ['H6.deliver', h67.deliver],      // H6: entry N, to its holder, once
  ['H6.link', h67.link],            // H6, Terms: no early link delivered
  ['H6.dropped', h67.dropped],      // H6 (M1): no turn for a released op
  ['H6.owed', h67.owed],            // H6: a result turn delivers
  ['H6.refused', h67.refused],      // H6: where a refused start lies
];

/** H's rules, in the order they are reported. */
export const H_RULES = [...PLACEMENT, ...OWED, ...EFFECTS];

const programs = new WeakMap();
const attempts = new WeakMap();

const indexed = (program, att) => {
  if (!programs.has(program)) programs.set(program, programIndex(program));
  if (!attempts.has(att)) {
    attempts.set(att, attemptIndex(programs.get(program), att));
  }
  return attempts.get(att);
};

const isOff = (off, id) => off.has(id) || off.has(id.split('.')[0]);

// The earlier of two failures by trace position; on the same position the
// one found first, by H's rule order (de-21 ruling 4: H's predicate and
// monitor report the earliest failure).
const earlier = (best, f) => (f && (!best || f.detail.pos < best.detail.pos)
  ? f : best);

/**
 * H on one decoded attempt, with the rules named in `off` removed: the
 * earliest failure of any rule, ties going to the rule listed first, or
 * null.
 */
export const hAttempt = (off = new Set()) => (program, att) => {
  const I = indexed(program, att);
  const judge = ([id, rule]) => (isOff(off, id) ? null : rule(I));
  return H_RULES.map(judge).reduce(earlier, null);
};

/**
 * H on a whole history, with the rules named in `off` removed. H0
 * checks the whole history first. If decoding succeeds, H checks the
 * attempts in order. Otherwise H reports H0 (owner ruling R9).
 */
export const hCheck = (off = new Set()) =>
  decodedThen(hAttempt(off), !off.has('H0'));

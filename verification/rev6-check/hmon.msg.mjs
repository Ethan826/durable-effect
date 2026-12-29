// The H monitor's messages, each naming the invariant it breaks (H1 to
// H7, de-18 ruling 3), as H's predicate words them. H0's message, which
// names the path that failed to decode, is hschema.mjs's.

const M_H1 = {
  foreign: 'H1: a violation of kind foreign',
  afterEnd: 'H1: event after an output or suspended end',
  consume: 'H1: consumed entry differs from the journal',
  place: 'H1: event outside the work of the turn it names',
  handler: "H1: handler event outside every turn's work",
  firstIssue: "H1: a turn's first issue is not its own sample",
  owner: 'H1: sample applied for a turn that did not issue it',
  deadlinePlace: 'H1: deadline sleep is not the next issue after its run',
  linkPlace:
    "H1: next link outside the turn of the previous link's completion",
  cause: 'H1: journal turn caused by an entry that is no cause',
  latch: 'H1: turn taken after closing latched',
  local: "H1: local turn other than closing's one",
  noLocal: "H1: output without closing's local turn",
  unclosed: 'H1: closing latched without its local turn',
  mismatch: 'H1: end marked mismatch matches the journal',
};
const M_H23 = {
  by: 'H2: cause does not fit the command',
  sample: 'H2: sample issue is not a sample for no fiber',
  stmt: 'H2: command matches no statement of its fiber',
  twice: 'H2: statement issued twice',
  link: 'H2: link does not continue its sleep',
  linkTwice: 'H2: two next links for one completion',
  linkMissing: 'H2: next link not issued',
  deadline: 'H2: deadline sleep does not fit its run',
  deadlineMissing: 'H2: run issued without its deadline sleep',
  missing: 'H3: owed command not issued',
  unowed: 'H3: command issued that nothing owes',
  output: 'H3: output with a released call not cancelled',
  sendResult: 'H3: result notification of a send',
};
const M_H45 = {
  early: 'H7: operation used before its first issue',
  holder: 'H4: release of an operation the fiber does not hold',
  race: "H4: race release without the race's winner",
  interrupt: 'H4: interrupt release the fiber could not make',
  exit: 'H4: event of a fiber after its exit release',
  sameTurn: 'H4: interrupted fiber kept an operation past the turn',
  held: 'H4: output with an operation still held',
  timeout: 'H5: timeout interrupt',
  cancel: "H5: cancel interrupt not of the root in K1's work",
  cancelTwice: 'H5: two cancel interrupts',
  cancelAfterExit: 'H5: cancel interrupt after an exit interrupt',
  exitFiber: 'H5: exit interrupt of the root or a daemon',
  exitTwice: 'H5: two exit interrupts of a fiber',
  rootAfterExit: 'H5: root event after an exit interrupt',
  closing: 'H5: closing interrupt closing may not make',
  closingTwice: 'H5: fiber interrupted twice at closing',
  closingMissing:
    'H5: fiber holding an operation not interrupted at closing',
  raceWon: 'H5: race interrupt without a race won',
  racePair: 'H5: race interrupts and releases do not pair',
  raceLoser:
    'H5: race release names no loser of a race won before its interrupt',
};
const M_H6 = {
  latched: 'H6: delivery or start after closing latched',
  deliverTurn: 'H6: delivery outside a journal turn',
  deliverEntry: "H6: delivery does not match its turn's entry",
  deliverHolder: 'H6: delivery to a fiber that does not hold the operation',
  deliverTwice: 'H6: two deliveries in one turn',
  deliverLink: 'H6: delivery of a sleep link before the last',
  deliverMissing: 'H6: journal turn did not deliver its entry',
  refused: 'H6: refused start outside closing',
  dropped: 'H6: journal turn for a result its holder had released',
};

/** H's messages; each names the invariant it breaks (H1 to H7). */
export const M = { ...M_H1, ...M_H23, ...M_H45, ...M_H6 };

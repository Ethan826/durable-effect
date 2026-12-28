// Bounded model of B3: what happens to sibling closures around a B1a violation, over ATT attempts. No executor code.
// Grammar (fixed before the run): the charge A is lost and already journaled when its record is taken. Two siblings B and C, issued with A.
//   when A is taken in attempt 1, each sibling is: notEntered | executing | settled-and-journaled
//   each sibling's closure, whenever it is entered, ends: ok | retryable
//   on every later attempt the SDK asks for each unjournaled sibling's closure before the attempt ends (seen live, retryPoll).
//   settle order of B and C: both orders.
// Readings of the design (it does not choose): gate = open (the violation counts as "acted on", M7) | closed; interrupt = closing aborts the
//   interrupted fibers' runs (rule 7 + 7.2) | spare; order = settle order (B3 to the letter) | M2 (journaled outcomes first).
// Judge: executions of each sibling's closure; entries after the violation; records the fixed handler would read that no cause in the journal explains.
const ATT = 70, W = ["notEntered", "executing", "settled"], OUT = ["ok", "retryable"]
const run = (r, sib, first) => { const J = {}, exec = { B: 0, C: 0 }; let late = 0
  for (let a = 1; a <= ATT; a++) { const live = []
    for (const s of first) { if (J[s]) continue; const w = a === 1 ? sib[s].when : "notEntered"
      if (w === "settled") { exec[s]++; if (sib[s].out === "ok") J[s] = "ok"; continue }
      if (w === "executing") { exec[s]++; live.push(s); continue }
      if (r.interrupt) { J[s] = "aborted"; continue }        // refused by the wrapper's check, terminal abort journaled (7.1)
      if (r.gate === "open") { exec[s]++; late++; live.push(s) } }
    let ended = false; const give = (s) => { if (ended) return; const o = r.interrupt ? "aborted" : sib[s].out; if (o === "retryable") ended = true; else J[s] = o }
    if (r.wait) (r.order === "M2" ? [...live].sort((x, y) => (sib[x].out === "retryable") - (sib[y].out === "retryable")) : live).forEach(give) }
  return { exec, late, unexplained: Object.values(J).filter((o) => o === "aborted").length } }
const rows = []
for (const wait of [true, false]) for (const gate of ["open", "closed"]) for (const interrupt of [true, false]) for (const order of ["settle", "M2"]) { let n = 0, max = 0, late = 0, unexplained = 0, okTwice = 0
  for (const bw of W) for (const bo of OUT) for (const cw of W) for (const co of OUT) for (const first of [["B", "C"], ["C", "B"]]) { n++
    const sib = { B: { when: bw, out: bo }, C: { when: cw, out: co } }, r = run({ wait, gate, interrupt, order }, sib, first)
    max = Math.max(max, r.exec.B, r.exec.C); late += r.late > 0; unexplained += r.unexplained > 0; okTwice += ["B", "C"].some((s) => sib[s].out === "ok" && r.exec[s] > 1) }
  rows.push({ wait, gate, interrupt, order, histories: n, maxExecutionsOfOneSibling: max, entersAfterViolation: late, okSiblingRunTwice: okTwice, unexplainedAbortRecord: unexplained }) }
console.table(rows)

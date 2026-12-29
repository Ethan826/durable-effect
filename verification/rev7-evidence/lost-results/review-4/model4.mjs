// B3's ending: executions of the sibling closures around a B1a violation, three old attempts then up to three fixed ones. See GRAMMAR.txt.
const OUT = ["ok", "terminal", "retryable"], sibs = []; for (const at of ["notEntered", "executing"]) for (const out of OUT) for (const max of [0, 1]) sibs.push({ at, out, max })
const final = (s) => s.out !== "retryable" || s.max === 1
const run = (r, S) => { const J = S.map(() => false), n = S.map(() => 0)
  for (let a = 1; a <= 3; a++) { const live = S.map((s, i) => i).filter((i) => !J[i] && (a === 1 && S[i].at === "executing" || r.gate === "open" && !(a === 1 && S[i].at === "executing"))); live.forEach((i) => n[i]++)
    if (r.wait === "no" || r.end === "atSettlement") { if (r.wait === "yes") live.slice(0, -1).forEach((i) => { if (S[i].out !== "retryable") J[i] = true }); continue } // the last outcome arrives after the error
    const hard = live.filter((i) => S[i].out !== "retryable"), soft = live.filter((i) => S[i].out === "retryable")
    const order = r.retryable === "giveAll" ? live : r.retryable === "giveLimitedLast" ? [...hard, ...soft.filter((i) => S[i].max)] : hard
    for (const i of order) { if (S[i].out === "retryable" && !S[i].max) break; J[i] = true } }
  const inAttempts = [...n]
  for (let a = 1; a <= 3 && !S.every((s, i) => J[i]); a++) { const live = S.map((s, i) => i).filter((i) => !J[i]); live.forEach((i) => n[i]++); live.filter((i) => final(S[i])).forEach((i) => { J[i] = true }) }
  return { n, inAttempts } }
const rows = []
for (const end of ["afterProposal", "atSettlement"]) for (const retryable of ["discard", "giveLimitedLast", "giveAll"]) for (const gate of ["closed", "open"]) for (const wait of ["yes", "no"]) { let h = 0, okTwice = 0, limitTwice = 0, late = 0
  for (const x of sibs) for (const S of [[x], ...sibs.map((y) => [x, y])]) { h++; const { n, inAttempts } = run({ end, retryable, gate, wait }, S)
    if (S.some((s, i) => s.out !== "retryable" && n[i] > 1)) okTwice++; if (S.some((s, i) => s.out === "retryable" && s.max && n[i] > 1)) limitTwice++; if (S.some((s, i) => s.at === "notEntered" && inAttempts[i] > 0)) late++ }
  rows.push({ end, retryable, gate, wait, histories: h, settledRunAgain: okTwice, limitOneExceeded: limitTwice, enteredAfterViolation: late }) }
console.table(rows)

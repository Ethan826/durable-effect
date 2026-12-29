// node oracle.mjs --rec=literal|fixed [--mutant=ackOnStart|ackOnFail|catchAcks] [--b2=deliver|consume]
import { createRequire } from "node:module"; import { pathToFileURL } from "node:url"
const req = createRequire(new URL("../../../../package.json", import.meta.url))
const { Effect, Exit, Cause, Fiber } = await import(pathToFileURL(req.resolve("effect")).href)
const arg = (k, d) => (process.argv.find((a) => a.startsWith(`--${k}=`)) ?? `=${d}`).split("=")[1]
const REC = arg("rec", "literal"), MUT = arg("mutant", "none"), B2 = arg("b2", "deliver")
class Lost { constructor(run) { this._tag = "Lost"; this.run = run } }
const isLost = (r) => r._tag === "Die" && r.defect instanceof Lost
const FS = ["ok", "fail", "refund"]
const ARMS = [["run"], ...FS.map((f) => ["rec", ["run"], f]), ["unint", ["run"]], ...FS.map((f) => ["unint", ["rec", ["run"], f]]), ...FS.map((f) => ["rec", ["unint", ["run"]], f]), ["catch", ["run"]]]
const OPS = ["all", "race", "seq", "ens", "shared"]
const TOPS = [(b) => b, ...FS.map((f) => (b) => ["rec", b, f]), (b) => ["catch", b], (b) => ["unint", b]]
const text = (p) => p[0] === "run" ? p[1] ?? "run" : p[0] === "rec" ? `rec(${text(p[1])},${p[2]})` : p.length === 2 ? `${p[0]}(${text(p[1])})` : `${p[0]}(${text(p[1])},${text(p[2])})`
const label = (a, id) => a[0] === "run" ? ["run", id] : a[0] === "rec" ? ["rec", label(a[1], id), a[2]] : [a[0], label(a[1], id)]

const execute = (prog, path) => { // one attempt over a journal = path; returns state at the end
  const set = new Set(), open = new Map(), retained = new Set(), judge = { delivered: new Set(), acked: new Map(), undelivered: new Set(), given: new Map() }
  let n = 0, shared
  const durable = (id) => Effect.suspend(() => Effect.onExit(Effect.callback((resume) => { open.set(id, resume); return Effect.sync(() => { open.delete(id); retained.add(id) }) }),
    (x) => { if (Exit.isFailure(x) && x.cause.reasons.some(isLost)) judge.delivered.add(id); return Effect.void }))
  const handler = (f, runs) => Effect.suspend(() => { runs.forEach((r) => judge.given.set(r, (judge.given.get(r) ?? 0) + 1))
    const body = f === "ok" ? Effect.succeed("rec") : f === "fail" ? Effect.fail("ftyped") : durable(`f${++n}`)
    return Effect.tap(body, () => Effect.sync(() => runs.forEach((r) => judge.acked.set(r, (judge.acked.get(r) ?? 0) + 1)))) })
  const ack = (runs) => Effect.sync(() => runs.forEach((r) => set.delete(r)))
  const literal = (e, f) => Effect.catchCause(e, (c) => { if (!(c.reasons.length && c.reasons.every(isLost))) return Effect.failCause(c)
    const runs = [...new Set(c.reasons.map((r) => r.defect.run))]
    if (MUT === "ackOnStart") return Effect.andThen(ack(runs), handler(f, runs))
    if (MUT === "ackOnFail") return Effect.onExit(handler(f, runs), () => ack(runs))
    return Effect.tap(handler(f, runs), () => ack(runs)) })
  // proposed: observe the exit under a mask, run f masked over the still-unacknowledged runs, one claim per run, re-raise the rest, keep f's cause beside the original
  const claimed = new Set()
  const fixed = (e, f) => Effect.uninterruptibleMask((restore) => Effect.flatMap(Effect.exit(restore(e)), (x) => { if (Exit.isSuccess(x)) return x
    const mine = [...new Set(x.cause.reasons.filter(isLost).map((r) => r.defect.run))].filter((r) => set.has(r) && !claimed.has(r)); if (!mine.length) return x
    mine.forEach((r) => claimed.add(r)); const rest = x.cause.reasons.filter((r) => !(isLost(r) && mine.includes(r.defect.run)))
    return Effect.matchCauseEffect(handler(f, mine), { onSuccess: (v) => Effect.andThen(ack(mine), rest.length ? Effect.failCause(Cause.fromReasons(rest)) : Effect.succeed(v)),
      onFailure: (c) => { mine.forEach((r) => claimed.delete(r)); return Effect.failCause(Cause.fromReasons([...x.cause.reasons, ...c.reasons])) } }) }))
  const recover = REC === "literal" ? literal : fixed
  const build = (p) => { switch (p[0]) {
    case "run": return p[1] === "S" ? Effect.suspend(() => Fiber.join(shared)) : durable(p[1])
    case "rec": return recover(build(p[1]), p[2])
    case "unint": return Effect.uninterruptible(build(p[1]))
    case "catch": return Effect.catchCause(build(p[1]), (c) => MUT === "catchAcks" ? Effect.as(ack(c.reasons.filter(isLost).map((r) => r.defect.run)), "caught") : Effect.succeed("caught"))
    case "all": return Effect.all([build(p[1]), build(p[2])], { concurrency: 2 })
    case "race": return Effect.race(build(p[1]), build(p[2]))
    case "seq": return Effect.andThen(build(p[1]), build(p[2]))
    case "ens": return Effect.ensuring(build(p[1]), build(p[2]))
    case "shared": return Effect.suspend(() => { shared = Effect.runFork(durable("a")); return Effect.all([build(p[1]), build(p[2])], { concurrency: 2 }) }) } }
  const root = Effect.runFork(build(prog)); const sets = [[...set].join()]
  const turn = ([id, how]) => { if (id === "CANCEL") return root.interruptUnsafe(); const k = open.get(id)
    if (!k) { retained.delete(id); if (how === "lost") judge.undelivered.add(id); return }
    open.delete(id); if (how === "lost") set.add(id)
    k(how === "ok" ? Effect.succeed(id) : how === "fail" ? Effect.fail("typed") : Effect.die(new Lost(id))) }
  for (let i = 0; i < path.length; i++) {
    if (B2 === "consume" && path[i + 1]?.[1] === "lost" && open.has(path[i + 1][0])) set.add(path[i + 1][0]) // consumed while entry i waits for its sample
    turn(path[i]); sets.push([...set].sort().join()) }
  const exit = root.pollUnsafe() // the shared fiber is a detached fiber: closing would interrupt it, its run is retained
  return { exit, set, sets, judge, open: [...open.keys()], retained: [...retained] } }

const stats = { programs: 0, histories: 0, N4: 0, stuck: 0, converse: 0, doubleF: 0, silent: 0, N5: 0, strandedRecoverable: 0 }, ex = {}
const note = (k, p, path, extra = "") => { stats[k]++; (ex[k] ??= []); const s = `${text(p)}  <= ${path.map((e) => e.join("=")).join(", ")} ${extra}`; ex[k].push(s); ex[k].sort((a, b) => a.length - b.length); ex[k].length = Math.min(ex[k].length, 6) }
const covered = (p, under = false) => p[0] === "run" ? under : p[0] === "rec" ? covered(p[1], under || p[2] === "ok") : p.length === 2 ? covered(p[1], under) : covered(p[1], under) && covered(p[2], under)
const finish = (p, path, s) => { stats.histories++; const { judge } = s
  const unacked = [...judge.delivered].filter((r) => !judge.acked.has(r))
  const otherDefect = Exit.isFailure(s.exit) && s.exit.cause.reasons.some((r) => r._tag === "Die")
  const pauses = s.set.size > 0 || otherDefect // B5 and section 9
  if (unacked.length && !pauses) note("N4", p, path, `unacked=${unacked}`)
  if (s.set.size > 0 && !unacked.length) note("converse", p, path, `set=${[...s.set]}`)
  if ([...judge.acked.values()].some((k) => k > 1)) note("doubleF", p, path, `pauses=${pauses}`)
  if (!pauses && judge.undelivered.size) note("silent", p, path, `lost, told to nobody: ${[...judge.undelivered]}`)
  if (s.set.size && covered(p) && ![...judge.delivered].some((r) => r.startsWith("f"))) note("strandedRecoverable", p, path, `set=${[...s.set]}`)
  const again = execute(p, path.slice(0, -1)); if (again.sets.some((x, i) => x !== s.sets[i])) note("N5", p, path) }
const explore = (p, path, cancelled) => { const s = execute(p, path)
  if (s.exit && !s.retained.length && !(s.open.length)) return finish(p, path, s)
  const ids = [...new Set([...s.open, ...s.retained])]
  if (!ids.length && !s.exit) { note("stuck", p, path); return }
  for (const id of ids) for (const how of id.startsWith("f") ? ["lost", "ok"] : ["lost", "ok", "fail"]) explore(p, [...path, [id, how]], cancelled)
  if (!cancelled && !s.exit) explore(p, [...path, ["CANCEL"]], true) }
const only = arg("op", "")
for (const op of OPS.filter((o) => !only || only === o)) for (const a of ARMS) for (const b of ARMS) for (const top of TOPS) { stats.programs++
  explore(top([op, label(a, op === "shared" ? "S" : "a"), label(b, op === "shared" ? "S" : "b")]), [], false) }
console.log(`rec=${REC} mutant=${MUT} b2=${B2} op=${only || "all ops"}`, JSON.stringify(stats)); for (const [k, v] of Object.entries(ex)) { console.log(`-- ${k}`); v.forEach((x) => console.log("   " + x)) }

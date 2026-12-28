// A1 on effect 4.1.5's real exits: what cause does each way of failing or being aborted give?
import { createRequire } from "node:module"; import { pathToFileURL } from "node:url"
const req = createRequire(new URL("../../../../package.json", import.meta.url))
const { Effect, Exit } = await import(pathToFileURL(req.resolve("effect")).href)
const { TerminalError, CancelledError, PauseError, TimeoutError } = await import("../../../../spike/node_modules/@restatedev/restate-sdk/dist/index.js")
const term = () => new TerminalError("card declined"), R = (x) => x.cause.reasons.map((r) => `${r._tag}(${(r.error ?? r.defect)?.constructor?.name ?? ""})`).join("+")
const a1 = (x, aborted) => { if (Exit.isSuccess(x)) return "success"; const r = x.cause.reasons
  if (aborted && r.every((q) => q._tag === "Interrupt")) return "abort"; if (r.some((q) => q._tag !== "Fail")) return "RETRYABLE"
  if (r.some((q) => q.error instanceof TerminalError)) return r.length > 1 ? "terminal? (several reasons, text silent)" : "terminal"; return r.length === 1 ? "declared (if a Schema is given)" : "RETRYABLE" }
const show = async (n, e, opt = {}) => { const ac = new AbortController(); if (opt.abortAt !== undefined) setTimeout(() => ac.abort(), opt.abortAt); const x = await Effect.runPromiseExit(e, { signal: ac.signal }); console.log(n.padEnd(58), (Exit.isSuccess(x) ? "Success" : R(x)).padEnd(40), a1(x, opt.abortAt !== undefined)) }
await show("Effect.fail(TerminalError)", Effect.fail(term()))
await show("Effect.promise rejecting with TerminalError", Effect.promise(() => Promise.reject(term())))
await show("Effect.sync throwing TerminalError", Effect.sync(() => { throw term() }))
await show("Effect.fail(TerminalError) then orDie", Effect.orDie(Effect.fail(term())))
await show("fail(TerminalError), finalizer dies", Effect.ensuring(Effect.fail(term()), Effect.die("log failed")))
await show("declared failure, sibling interrupted (all, unbounded)", Effect.all([Effect.fail("declined"), Effect.never], { concurrency: "unbounded" }))
await show("two declared failures (all, unbounded)", Effect.all([Effect.fail("a"), Effect.delay(Effect.fail("b"), 0)], { concurrency: "unbounded" }))
await show("charge ok, then abort during release", Effect.acquireUseRelease(Effect.void, () => Effect.succeed("ch_1"), () => Effect.sleep(20)), { abortAt: 5 })
await show("charge ok at 1 ms, abort at 20 ms (after settling)", Effect.as(Effect.sleep(1), "ch_1"), { abortAt: 20 })
await show("charge ok, then a sleep, abort during the sleep", Effect.andThen(Effect.succeed("ch_1"), Effect.sleep(20)), { abortAt: 5 })
console.log("CancelledError is a TerminalError:", new CancelledError() instanceof TerminalError, "| TimeoutError:", new TimeoutError() instanceof TerminalError, "| PauseError:", (() => { try { return new PauseError("x") instanceof TerminalError } catch (e) { return e.message } })())

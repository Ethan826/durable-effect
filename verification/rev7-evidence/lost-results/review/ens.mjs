import { createRequire } from "node:module"
import { pathToFileURL } from "node:url"
const req = createRequire(new URL("../../../../package.json", import.meta.url))
const { Effect } = await import(pathToFileURL(req.resolve("effect")).href)
for (const [n, e] of [["fail+die", Effect.ensuring(Effect.fail("typed"), Effect.die(new Error("lost")))], ["caught", Effect.catch(Effect.ensuring(Effect.fail("typed"), Effect.die(new Error("lost"))), () => Effect.succeed("sw"))], ["fail obj+die", Effect.ensuring(Effect.fail(new Error("typed")), Effect.die(new Error("lost")))]]) {
  const x = await Effect.runPromiseExit(e); console.log(n, x._tag, x._tag === "Failure" ? x.cause.reasons.map((r) => [r._tag, r.error ?? r.defect]) : x.value) }

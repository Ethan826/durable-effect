import { expect, test } from "bun:test";
import { Deferred, Effect } from "effect";

// Effect 4.0.0 to 4.2.1 could start an item twice, which would send a
// refund twice. It took three things: `first` waits, `third` starts when
// `first` ends, and `third` wakes `second` in its first step. Effect 4.2.2
// fixed it (Effect-TS/effect#12054); this test keeps it fixed for us.
type Name = "first" | "second" | "third" | "fourth";
const names: ReadonlyArray<Name> = ["first", "second", "third", "fourth"];

/** Runs the four items at this concurrency and lists each start. */
const startsAt = (concurrency: number) => Effect.gen(function* () {
  const started: Array<Name> = [];
  const gate = yield* Deferred.make<void>();
  const steps: Record<Name, Effect.Effect<unknown>> = {
    first: Effect.yieldNow,
    second: Deferred.await(gate),
    third: Deferred.succeed(gate, undefined),
    fourth: Effect.void,
  };
  const start = (name: Name) => Effect.suspend(() => {
    started.push(name);
    return steps[name];
  });
  yield* Effect.forEach(names, start, { concurrency });
  return started;
});

test("a concurrent forEach starts each item once", async () => {
  for (const concurrency of [2, 3, 4]) {
    const started = await Effect.runPromise(startsAt(concurrency));
    expect(started).toEqual([...names]);
  }
});

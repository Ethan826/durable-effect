// Serves pairs of services that differ only in the level that declares the
// timeouts: the service alone, or the service and its handler.
import http2 from "node:http2";
import { appendFileSync } from "node:fs";
import * as sdk from "@restatedev/restate-sdk";

const long = { inactivityTimeout: 5000, abortTimeout: 5000 };
const short = { inactivityTimeout: 300, abortTimeout: 300 };
const pause = (ms) => new Promise((resolve) => setTimeout(resolve, ms));
const record = (key, what) =>
  appendFileSync(process.env.LOG, `${key} ${what}\n`);

// A step longer than the short timeouts and shorter than the long ones.
const longStep = (ctx, key) => ctx.run("step", async () => {
  record(key, "step");
  await pause(1500);
  return "ok";
});
const once = (ctx, key) => longStep(ctx, key);

// The first attempt fails after 1 s, so a later attempt runs the long step
// under whatever timeouts the server holds by then.
const attempts = new Map();
const retried = async (ctx, key) => {
  const attempt = (attempts.get(key) ?? 0) + 1;
  attempts.set(key, attempt);
  record(key, `attempt${attempt}`);
  if (attempt === 1) {
    await pause(1000);
    throw new Error("planned failure of the first attempt");
  }
  return longStep(ctx, key);
};

const service = (name, body, onService, onHandler) => sdk.service({
  name, options: onService,
  handlers: { go: sdk.handlers.handler(onHandler, body) }
});
const services = [
  service("ServiceControl", once, long, {}),
  service("ServicePatched", once, long, {}),
  service("HandlerPatched", once, long, long),
  service("HandlerShort", once, long, short),
  service("InflightControl", retried, long, {}),
  service("InflightService", retried, long, {}),
  service("InflightHandler", retried, long, long)
];
const handler = services
  .reduce((endpoint, each) => endpoint.bind(each), sdk.endpoint())
  .http2Handler();
http2.createServer(handler).listen(19982, "127.0.0.1");

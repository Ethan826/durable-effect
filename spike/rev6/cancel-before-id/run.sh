#!/bin/bash
# Premise A5 (env audit F-1): a cancel signal journaled before a call's
# invocation id. Live, a result journaled between them is taken first and the
# cancel comes at the next await; on replay the cancel comes first, so every
# retry fails with journal mismatch 570. "main" issues the call after a busy
# wait, so the cancel can land first; "control" issues it before. Ports:
# admin 19960, ingress 19961, SDK 19962, server node 19963. Run from anywhere;
# needs spike/node_modules (npm ci in spike/). Output: run-out.txt, out/.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
spike=$(cd "$here/../.." && pwd)
server="$spike/node_modules/@restatedev/restate-server-darwin-arm64/bin/restate-server"
state="$here/state"; rm -rf "$state" "$here/out"; mkdir -p "$state" "$here/out"
cleanup() { kill "${sdk_pid:-}" "${server_pid:-}" 2>/dev/null; wait 2>/dev/null; rm -rf "$state"; }
trap cleanup EXIT
SDK_DIR="$spike/node_modules/@restatedev/restate-sdk" A5_LOG="$here/out/handler.log" node "$here/serve.mjs" > "$here/out/sdk.log" 2>&1 & sdk_pid=$!
(cd "$state" && exec env RESTATE_ADMIN__BIND_ADDRESS=127.0.0.1:19960 \
  RESTATE_INGRESS__BIND_ADDRESS=127.0.0.1:19961 \
  "$server" --no-logo --listen-mode tcp --bind-ip 127.0.0.1 --bind-port 19963) \
  > "$here/out/server.log" 2>&1 & server_pid=$!
for _ in $(seq 1 80); do curl -fsS http://127.0.0.1:19960/health >/dev/null 2>&1 && break; sleep .25; done
curl -fsS -H 'Content-Type: application/json' -d '{"uri":"http://127.0.0.1:19962"}' \
  http://127.0.0.1:19960/deployments > /dev/null || echo "register failed"
touch "$here/out/handler.log"
echo "server: $("$server" --version)"; echo "node $(node --version)"
node "$here/drive.mjs"
echo "== handler log"; cat "$here/out/handler.log"
echo "== sdk log (mismatch lines)"; grep -i -m 12 'mismatch\|570\|571\|572\|journal' "$here/out/sdk.log" | cut -c1-400

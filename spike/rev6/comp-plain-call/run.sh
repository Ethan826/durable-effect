#!/bin/bash
# Compensation as a plain call under explicitCancellation. Usage: N=8 ./run.sh
# Needs spike/node_modules (npm ci in spike/). Ports 19970 to 19976. Output: out/.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); spike=$(cd "$here/../.." && pwd)
server="$spike/node_modules/@restatedev/restate-server-darwin-arm64/bin/restate-server"
out="$here/out"; state=$(mktemp -d); rm -rf "$out"; mkdir -p "$out"; touch "$out/handler.log"
cleanup() { kill "${a:-}" "${b:-}" "${c:-}" "${d:-}" "${s:-}" 2>/dev/null; wait 2>/dev/null; rm -rf "${state:?}"; }
trap cleanup EXIT
# The 570 check must find exactly the invocations the F-1 baseline recorded.
node "$here/mismatch.check.mjs" || exit 1
export LOG="$out/handler.log"
ROLE=main SDK_PORT=19972 node "$here/serve.mjs" > "$out/sdk-main.log" 2>&1 & a=$!
ROLE=early SDK_PORT=19974 node "$here/serve.mjs" > "$out/sdk-early.log" 2>&1 & b=$!
ROLE=earlyControl SDK_PORT=19976 node "$here/serve.mjs" > "$out/sdk-early-control.log" 2>&1 & d=$!
# The crash service kills its own process, so a loop restarts it.
(trap 'kill "$!" 2>/dev/null; exit' TERM; while :; do ROLE=crash SDK_PORT=19975 node "$here/serve.mjs" >> "$out/sdk-crash.log" 2>&1 & wait $!; echo "crashed: exit $?" >> "$out/crashes.txt"; done) & c=$!
(cd "$state" && exec env RESTATE_ADMIN__BIND_ADDRESS=127.0.0.1:19970 RESTATE_INGRESS__BIND_ADDRESS=127.0.0.1:19971 \
  "$server" --no-logo --listen-mode tcp --bind-ip 127.0.0.1 --bind-port 19973) > "$out/server.log" 2>&1 & s=$!
for _ in $(seq 1 100); do curl -fsS http://127.0.0.1:19970/health >/dev/null 2>&1 && break; sleep .2; done
for p in 19972 19974 19975 19976; do curl -fsS -H 'Content-Type: application/json' -d "{\"uri\":\"http://127.0.0.1:$p\"}" http://127.0.0.1:19970/deployments >/dev/null || echo "register $p failed"; done
echo "server $("$server" --version); sdk $(jq -r .version "$spike/node_modules/@restatedev/restate-sdk/package.json"); node $(node --version); $(date -u +%FT%TZ)"
ADMIN_PORT=19970 INGRESS_PORT=19971 SDK_LOGS="$out/sdk-main.log,$out/sdk-early.log,$out/sdk-early-control.log,$out/sdk-crash.log" OUT="$out" node "$here/drive.mjs"; code=$?
echo "real process crashes: $(wc -l < "$out/crashes.txt" 2>/dev/null || echo 0)"; exit $code

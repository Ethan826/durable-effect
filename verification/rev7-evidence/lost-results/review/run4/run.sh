#!/bin/bash
# Ports 20970 to 20973. Usage: ./run.sh
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
server="$(cd "$(dirname "$0")/../../../../.." && pwd)"/spike/node_modules/@restatedev/restate-server-darwin-arm64/bin/restate-server
state=$(mktemp -d); export LOG="$here/effects.log" FLAG="$state/v2" LIMIT=1048576; : > "$LOG"
cleanup() { kill "${a:-}" "${s:-}" 2>/dev/null; wait 2>/dev/null; rm -rf "${state:?}"; }
trap cleanup EXIT
(trap 'kill "$!" 2>/dev/null; exit' TERM; while :; do SDK_PORT=20972 node "$here/../serve.mjs" >> "$here/sdk.log" 2>&1 & wait $!; echo "sdk process exit $?" >> "$here/exits.txt"; sleep .1; done) & a=$!
(cd "$state" && exec env RESTATE_ADMIN__BIND_ADDRESS=127.0.0.1:20970 RESTATE_INGRESS__BIND_ADDRESS=127.0.0.1:20971 \
  RESTATE_WORKER__INVOKER__INACTIVITY_TIMEOUT=2s RESTATE_WORKER__INVOKER__ABORT_TIMEOUT=2s RESTATE_WORKER__INVOKER__MESSAGE_SIZE_LIMIT=1MiB RESTATE_WORKER__INVOKER__MESSAGE_SIZE_WARNING=512KiB RESTATE_WORKER__INVOKER__PER_INVOCATION_MEMORY_LIMIT=${MEM:-32MiB} \
  "$server" --no-logo --listen-mode tcp --bind-ip 127.0.0.1 --bind-port 20973) > "$here/server.log" 2>&1 & s=$!
for _ in $(seq 1 100); do curl -fsS http://127.0.0.1:20970/health >/dev/null 2>&1 && break; sleep .2; done
curl -fsS -H 'Content-Type: application/json' -d '{"uri":"http://127.0.0.1:20972"}' http://127.0.0.1:20970/deployments >/dev/null || echo "register failed"
node "$here/drive.mjs"

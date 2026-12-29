#!/bin/bash
# Ports 20980 to 20984. Stops only what it starts.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
server="$(cd "$(dirname "$0")/../../../../.." && pwd)"/spike/node_modules/@restatedev/restate-server-darwin-arm64/bin/restate-server
state=$(mktemp -d); export LOG="$here/effects.log"; : > "$LOG"
cleanup() { kill "${a:-}" "${b:-}" "${s:-}" 2>/dev/null; wait 2>/dev/null; rm -rf "${state:?}"; }
trap cleanup EXIT
V=1 PORT=20982 node "$here/serve.mjs" > "$here/sdk1.log" 2>&1 & a=$!
V=2 PORT=20984 node "$here/serve.mjs" > "$here/sdk2.log" 2>&1 & b=$!
(cd "$state" && exec env RESTATE_ADMIN__BIND_ADDRESS=127.0.0.1:20980 RESTATE_INGRESS__BIND_ADDRESS=127.0.0.1:20981 \
  "$server" --no-logo --listen-mode tcp --bind-ip 127.0.0.1 --bind-port 20983) > "$here/server.log" 2>&1 & s=$!
for _ in $(seq 1 100); do curl -fsS http://127.0.0.1:20980/health >/dev/null 2>&1 && break; sleep .2; done
node "$here/drive.mjs"

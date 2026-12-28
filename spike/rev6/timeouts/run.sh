#!/bin/bash
# Which declared timeouts an admin PATCH can change (#68). Usage: N=5 ./run.sh
# Needs spike/node_modules (npm ci in spike/). Ports 19980 to 19983. Output: out/.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); spike=$(cd "$here/../.." && pwd)
server="$spike/node_modules/@restatedev/restate-server-darwin-arm64/bin/restate-server"
out="$here/out"; state=$(mktemp -d); mkdir -p "$out"
export LOG="$out/exec.log"; : > "$LOG"
trap 'kill ${a:-} ${s:-} 2>/dev/null; wait 2>/dev/null; rm -rf "${state:?}"' EXIT
node "$here/serve.mjs" > "$out/sdk.log" 2>&1 & a=$!
(cd "$state" && exec env RESTATE_ADMIN__BIND_ADDRESS=127.0.0.1:19980 RESTATE_INGRESS__BIND_ADDRESS=127.0.0.1:19981 \
  "$server" --no-logo --listen-mode tcp --bind-ip 127.0.0.1 --bind-port 19983) > "$out/server.log" 2>&1 & s=$!
for _ in $(seq 1 80); do curl -fsS http://127.0.0.1:19980/health >/dev/null 2>&1 && break; sleep .2; done
curl -fsS -H 'Content-Type: application/json' -d '{"uri":"http://127.0.0.1:19982"}' \
  http://127.0.0.1:19980/deployments >/dev/null || exit 1
echo "$("$server" --version); sdk $(jq -r .version "$spike/node_modules/@restatedev/restate-sdk/package.json"); node $(node --version)"
node "$here/drive.mjs"

#!/bin/bash
# Usage: probe.sh <b|c> [suffix]. Ports: admin 19984, ingress 19985, SDK 19986, node 19987.
# Set RESTATE_WORKER__CLEANUP_INTERVAL to shorten the server's purge scan.
set -uo pipefail
name=${1:?probe}; suffix=${2:-}
here=$(cd "$(dirname "$0")" && pwd)
spike=$(cd "$here/../../.." && pwd)
server="$spike/node_modules/@restatedev/restate-server-darwin-arm64/bin/restate-server"
out="$here/out-probe-$name$suffix"; state="$here/state-probe-$name$suffix"
rm -rf "$state" "$out"; mkdir -p "$state" "$out"; touch "$out/handler.log"
cleanup() { kill "${sdk_pid:-}" "${server_pid:-}" 2>/dev/null; wait 2>/dev/null; rm -rf "$state"; }
trap cleanup EXIT
(cd "$here" && SDK_PORT=19986 F1_LOG="$out/handler.log" exec node "$here/probe-$name-serve.mjs") > "$out/sdk.log" 2>&1 & sdk_pid=$!
(cd "$state" && exec env RESTATE_ADMIN__BIND_ADDRESS=127.0.0.1:19984 RESTATE_INGRESS__BIND_ADDRESS=127.0.0.1:19985 \
  "$server" --no-logo --listen-mode tcp --bind-ip 127.0.0.1 --bind-port 19987) > "$out/server.log" 2>&1 & server_pid=$!
for _ in $(seq 1 80); do curl -fsS http://127.0.0.1:19984/health >/dev/null 2>&1 && break; sleep .25; done
curl -fsS -H 'Content-Type: application/json' -d '{"uri":"http://127.0.0.1:19986"}' http://127.0.0.1:19984/deployments > /dev/null || echo "register failed"
echo "probe $name; server: $("$server" --version); sdk $(jq -r .version "$spike/node_modules/@restatedev/restate-sdk/package.json"); node $(node --version); started $(date -u +%FT%TZ)"
ADMIN_PORT=19984 INGRESS_PORT=19985 node "$here/probe-$name-drive.mjs"
echo; echo "== handler log"; cat "$out/handler.log"
echo "== sdk log WARN/ERROR head lines"; grep -E 'WARN|ERROR|xperimental' "$out/sdk.log" | sed -E 's/\[restate\]\[[^]]*\]//; s/inv_[A-Za-z0-9]+/inv/g' | cut -c1-200 | sort | uniq -c
echo "== server log WARN/ERROR"; grep -E ' WARN | ERROR ' "$out/server.log" | cut -c1-260 | head -12

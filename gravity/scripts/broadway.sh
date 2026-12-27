#!/usr/bin/env bash
# Run the native GTK application in a web browser via the GTK3 Broadway
# backend. The application itself is unchanged; broadwayd serves the
# window over a local WebSocket/HTTP connection.
set -euo pipefail

display="${BROADWAY_DISPLAY:-:5}"
port="${BROADWAY_PORT:-8085}"
dir="$(cd "$(dirname "$0")/.." && pwd)"
cd "$dir"

if ! command -v broadwayd >/dev/null 2>&1; then
  echo "broadwayd not found. Install the GTK3 Broadway tools (e.g. libgtk-3-bin on Debian/Ubuntu)." >&2
  exit 1
fi

dune build @install

daemon_pid=""
cleanup() {
  if [[ -n "$daemon_pid" ]] && kill -0 "$daemon_pid" 2>/dev/null; then
    kill "$daemon_pid" 2>/dev/null || true
    wait "$daemon_pid" 2>/dev/null || true
  fi
}
trap cleanup EXIT

broadwayd -a 127.0.0.1 -p "$port" "$display" &
daemon_pid=$!

for _ in {1..50}; do
  if (echo > "/dev/tcp/127.0.0.1/$port") 2>/dev/null; then
    break
  fi
  if ! kill -0 "$daemon_pid" 2>/dev/null; then
    echo "broadwayd failed to start on display $display (port $port)." >&2
    exit 1
  fi
  sleep 0.1
done

echo "Broadway display ready at http://127.0.0.1:$port/"
echo "Press Ctrl-C or press Q in the browser to stop."
GDK_BACKEND=broadway BROADWAY_DISPLAY="$display" \
  ./_build/install/default/bin/gravity "$@"

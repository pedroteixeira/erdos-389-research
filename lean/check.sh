#!/usr/bin/env bash
# Re-check every proof module with Lean's kernel, in a separate process (leanchecker).
#
# One module at a time, on purpose: `leanchecker Erdos389` would replay all matching
# modules in parallel, each importing Mathlib on its own (~5 GB each, ~60 GB total).
# Run it under a memory cap: `just check` (or scripts/capped.sh lean/check.sh).
# LEAN_WORKSPACE: the Lake workspace that builds Erdos389 (default: this folder).
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "${LEAN_WORKSPACE:-$here}"
export PATH="$HOME/.elan/bin:$PATH"
for m in $(cd "$here" && ls Erdos389/*.lean | sed 's|/|.|; s|\.lean$||') Erdos389Upstream; do
  start=$(date +%s)
  lake env leanchecker "$m"
  echo "ok $m ($(( $(date +%s) - start ))s)"
done
echo "all modules replayed by the kernel"

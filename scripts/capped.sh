#!/usr/bin/env bash
# Run a command under a memory cap (a systemd --user cgroup), so a runaway Lean process
# is killed on its own instead of freezing the machine. Cap: $MEM (default 20G).
# Heavy Lean jobs need ~7-10 GB each: run them one at a time.
set -euo pipefail
args=(--user --wait --collect --pipe --quiet
      -p "MemoryMax=${MEM:-20G}" -p MemorySwapMax=0
      --working-directory="$PWD" -E "PATH=$HOME/.elan/bin:$PATH")
for v in MATHLEAN_LEAN_PROJECT LEAN_WORKSPACE MATHLEAN_MAX_OUTPUT_TOKENS; do
  [ -n "${!v:-}" ] && args+=(-E "$v=${!v}")
done
exec systemd-run "${args[@]}" "$@"

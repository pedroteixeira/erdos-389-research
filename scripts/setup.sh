#!/usr/bin/env bash
# Lean toolchain + formal-conjectures (pinned) + Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")/.."
command -v elan >/dev/null || curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
REV="${FC_REV:-$(cat FC_REV)}"
mkdir -p external
[ -d external/formal-conjectures ] || git clone https://github.com/google-deepmind/formal-conjectures external/formal-conjectures
cd external/formal-conjectures
git fetch -q origin && git checkout -q "$REV"
lake exe cache get
lake build FormalConjectures.ErdosProblems.«389»

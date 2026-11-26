# Erdős #389: proofs, harness and eval. Works inside lab (shared Lean workspace at ..)
# and on its own (erdos-389-research: lean/ and external/formal-conjectures).
# Every Lean-heavy recipe runs under scripts/capped.sh (memory cap, one job at a time).

set shell := ["bash", "-euo", "pipefail", "-c"]

lab := if path_exists(source_directory() / ".." / "lakefile.toml") == "true" { "1" } else { "" }
ws := if lab == "1" { source_directory() / ".." } else { source_directory() / "lean" }
fc := if lab == "1" { source_directory() / ".." } else { source_directory() / "external/formal-conjectures" }
capped := source_directory() / "scripts/capped.sh"

default:
    @just --list

# Toolchain, Mathlib cache and formal-conjectures (standalone: scripts/setup.sh)
setup:
    {{ if lab == "1" { "cd .. && just setup" } else { "scripts/setup.sh && cd lean && lake exe cache get" } }}

# Compile the #389 proofs (n = 11 takes ~11 min)
build:
    cd {{ws}} && {{capped}} lake build Erdos389 Erdos389Upstream

# Replay every proof module through the kernel with leanchecker, one at a time
check:
    cd {{ws}} && LEAN_WORKSPACE={{ws}} {{capped}} {{source_directory()}}/lean/check.sh

# Adversarial tests of the harness checker (cheats must fail)
test:
    cd {{source_directory()}} && MATHLEAN_LEAN_PROJECT={{fc}} {{capped}} python3 harness/test_checker.py

# Run the harness on task files, e.g. `just prove tasks/erdos-389/mehta_two.lean`
prove +tasks:
    cd {{source_directory()}} && MATHLEAN_LEAN_PROJECT={{fc}} {{capped}} python3 harness/prove.py {{tasks}}

# The 19-task eval on already-proved formal-conjectures theorems
eval label="eval":
    cd {{source_directory()}} && MATHLEAN_LEAN_PROJECT={{fc}} {{capped}} python3 harness/prove.py tasks/eval/*.lean --max-attempts 4 --budget 25 --label {{label}}

# Re-verify accepted proofs in run logs with the current checker
recheck +logs:
    cd {{source_directory()}} && MATHLEAN_LEAN_PROJECT={{fc}} {{capped}} python3 harness/recheck.py --timeout 2400 {{logs}}

# Markdown summary of run logs
report +logs:
    cd {{source_directory()}} && python3 harness/report.py {{logs}}

# Build the PDFs (lay history and technical report)
docs:
    cd {{source_directory()}} && python3 scripts/build-docs.py
    cd {{source_directory()}} && cd paper && typst compile main.typ main.pdf

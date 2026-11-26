# Verification logs

Outputs behind the numbers quoted in README.md, RESULTS.md and the report.

| file | what | checker / code version |
|---|---|---|
| `recheck_29.txt` | every accepted proof (eval + Erdős #389) re-run through the checker: 29/29 | checker at math-lean `d0cc0b4` (root-qualified final check). The last change after it, `1a3d2b4`, only removed `norm_num` from the attribute allowlist and forbade `meta`; no accepted proof uses either (checked by grep over the logs) |
| `test_checker.txt` | adversarial checker tests: 28/28 runs as expected | this commit |
| `selftest_refs.txt` | every eval task's reference proof passes the checker: 19/19 | this commit |
| `build_and_leanchecker.txt` | `just erdos389 build` (all modules) and `just erdos389 check` (`leanchecker`, 14 modules: 11 proofs + `Defs`, `Table`, `Erdos389Upstream`) | lab commit `1a3ebde` |
| `exists_le_35.txt` | `problems/erdos-389/certs.py` (35/35 witnesses divide, two ways; the forum values and the shift counterexample), the build of `Erdos389.Exists` / `Erdos389Upstream`, `just erdos389 check` on all 16 modules, and `#print axioms` for the new theorems | Lean files and `certs.py` at lab commit `7f17186` (named in the log) |
| `../proofs/governors/` | the harness's two accepted proofs of the governor criterion (run `20261126-152914-governors`), saved by `prove.py` at acceptance | this commit |
| `recheck_governors.txt` | those two proofs through the current checker: 2/2 | lab commit `a83ee84` |

All runs used the shared lab workspace (formal-conjectures `5bd8bfb9`, its pinned Mathlib),
Lean jobs one at a time under a 20 GB memory cap.

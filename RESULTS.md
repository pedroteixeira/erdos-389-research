# Results

All runs: Claude Opus 5.5 (`claude-opus-5-5`, effort high) through the `claude` CLI
on a Claude subscription; "$" is the API list-price equivalent of the tokens used,
kept as a cost metric. Lean 4.33.1, Mathlib as pinned by formal-conjectures
5bd8bfb9. Every ✓ is a proof Lean accepted against the task's own statement,
with axioms limited to propext / Classical.choice / Quot.sound / native_decide.

## Eval — 19 theorems already proved in formal-conjectures

Sampled (seed 389) across proof lengths 1–30 lines, plus `mehta_four`; the
reference proof of every task passes the same checker. Up to 4 attempts.
Caveat: these proofs are public, so training-data contamination is possible —
the Erdős 389 cases below are the uncontaminated part.

**18/19 proved, 11/19 on the first attempt, 18/19 by the second.** The one
miss (1169, ordinal Ramsey monotonicity) spent its whole budget on one 14-min,
130k-token answer. Two of the eight first-attempt failures (643, 792) were the harness's own
splice leaving a docstring and attribute dangling before the helpers' `end`, not the model's
proof; the model's first attempts there were never checked.

## Erdős #389 — minimal k for n ≠ 4 (new statements)

| n | k_min | attempts | model s | Lean s |
|---|---|---|---|---|
| 1 | 1 | 1 | 10 | 4 |
| 2 | 5 | 1 | 14 | 3 |
| 3 | 4 | 1 | 13 | 3 |
| 5 | 206 | 1 | 15 | 3 |
| 6 | 2475 | 1 | 24 | 5 |
| 7 | 984 | 1 | 21 | 3 |

6/6 on the first attempt, $0.24 total.

### Hard tier — n = 8..12, no hints

| n | k_min | attempts | proof shape | Lean s |
|---|---|---|---|---|
| 8 | 8171 | 3 | brute force (bounded `∀ k`, products) | 49 |
| 9 | 8170 | 3 | brute force | 49 |
| 10 | 45144 | 1 | **p-adic certificate** for minimality (Legendre's formula, proved sound in Lean; prime witness per k via `native_decide`) | 20 |
| 11 | 45143 | 1 | p-adic certificate | 576 |
| 12 | 3648830 | 2 | p-adic certificate **both ways**: a witness for each of 3.6M k, and divisibility at k by checking every prime ≤ 7.3M (no big products) | 217 |

5/5 proved, $6.68. Brute force stops scaling at n = 10 (a separate, unlogged run did not
finish in 20 min for k = 45144); the model switched to the valuation certificate on its own —
no hint in the task. Two attempts were lost to runaway answers (~13–14 min each), as was one
eval task; a 32k output-token cap was added afterwards and applied to none of the runs here.
One n = 8 attempt failed on the harness's splice (a trailing `set_option … in`).

All 29 accepted proofs (eval and #389) were re-verified with the hardened checker
after the codex review (`harness/recheck.py`): 29/29 pass, including with the final
nonce-tagged checker.

The #389 proofs are also a standalone Lean project (`lean/`, Mathlib only): `lake build`
compiles all eleven (n = 11 is the slowest, ~11 min), and `lean/check.sh` replays each module
through the kernel with `leanchecker` in a separate process — 11/11 proof modules pass
(`runs/verification/`).

## Statements

The eleven new statements are ours (formal-conjectures' `mehta_four` shape, changing n and
k). `lean/Erdos389/Defs.lean` defines `Good n k` and `LeastK n K` once;
`Erdos389.table` checks that each statement is exactly `LeastK n K`, and
`Erdos389Upstream` checks `LeastK` against upstream (`mehta_four` is `LeastK 4 207`;
`LeastK` yields upstream's `erdos_389`). `leanchecker` replays all 14 modules (11 proofs + 3);
log in `runs/verification/build_and_leanchecker.txt`.

## Full tables

### 20261126-084501-eval-opus55-high

| task | proved | attempts | model s | lean s | output tok | list-price $ | failures |
|---|---|---|---|---|---|---|---|
| 1064-erdos_1064_variants_k2 | ✓ | 1 | 45 | 3 | 4871 | 0.114 | — |
| 1169-ordinalRamsey_mono_blue | ✗ | 1 | 833 | 6 | 129958 | 3.609 | lean error |
| 162-erdos_162_variants_half | ✓ | 1 | 67 | 5 | 7275 | 0.170 | — |
| 231-erdos_231_variants_two_pow_small | ✓ | 2 | 33 | 130 | 2856 | 0.135 | lean error |
| 30-erdos_30_variants_distinct_sums_card | ✓ | 1 | 98 | 4 | 11335 | 0.266 | — |
| 30-erdos_30_variants_lindstrom_weak | ✓ | 1 | 11 | 4 | 851 | 0.069 | — |
| 366-exists_three_full_then_two_full | ✓ | 2 | 47 | 7 | 4431 | 0.132 | lean error |
| 389-erdos_389_variants_mehta_four | ✓ | 1 | 16 | 3 | 1267 | 0.030 | — |
| 422-erdos_422_test_f3 | ✓ | 1 | 14 | 3 | 1226 | 0.042 | — |
| 42-maximal_sidon_contains_zero | ✓ | 2 | 37 | 7 | 3338 | 0.135 | lean error |
| 483-forces_one_two | ✓ | 1 | 8 | 3 | 423 | 0.025 | — |
| 643-forcingThreshold_eq_one_of_lt | ✓ | 2 | 23 | 8 | 1821 | 0.106 | lean error |
| 686-erdos_686_variants_nine | ✓ | 1 | 86 | 3 | 8799 | 0.203 | — |
| 792-not_isSumFree_one_two | ✓ | 2 | 23 | 6 | 1745 | 0.087 | lean error |
| 825-erdos_825_variants_necessary_cond | ✓ | 2 | 38 | 7 | 3289 | 0.107 | lean error |
| 876-not_isSubsetSumFree_one_two_three | ✓ | 1 | 25 | 4 | 2523 | 0.076 | — |
| 937-not_isCoprimePowerfulAP4_zero_one | ✓ | 2 | 35 | 8 | 3264 | 0.113 | lean error |
| 955-s_twenty_eight | ✓ | 1 | 7 | 4 | 360 | 0.027 | — |
| 961-erdos_961_variants_sylvester_schur_1_1 | ✓ | 1 | 10 | 3 | 895 | 0.035 | — |

**18/19 proved** (pass@1 11/19) · model claude-opus-5-5 effort high · 24.3 min of model time · 190527 output tokens · $5.48 at API list price (run on the Claude subscription)

### 20261126-084604-erdos389-new

| task | proved | attempts | model s | lean s | output tok | list-price $ | failures |
|---|---|---|---|---|---|---|---|
| mehta_one | ✓ | 1 | 10 | 4 | 495 | 0.022 | — |
| mehta_two | ✓ | 1 | 14 | 3 | 1229 | 0.037 | — |
| mehta_three | ✓ | 1 | 13 | 3 | 910 | 0.031 | — |
| mehta_five | ✓ | 1 | 15 | 3 | 1278 | 0.038 | — |
| mehta_seven | ✓ | 1 | 21 | 3 | 2043 | 0.053 | — |
| mehta_six | ✓ | 1 | 24 | 5 | 2221 | 0.057 | — |

**6/6 proved** (pass@1 6/6) · model claude-opus-5-5 effort high · 1.6 min of model time · 8176 output tokens · $0.24 at API list price (run on the Claude subscription)


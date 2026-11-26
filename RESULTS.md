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
log in `runs/verification/build_and_leanchecker.txt`. With `Governors` and `Exists` (below)
there are 16, all replayed again: `runs/verification/exists_le_35.txt`.

## Erdős #389 — a witness for every n ≤ 35, kernel-checked

`lean/Erdos389/Exists.lean` proves

```lean
theorem exists_of_le_35 : ∀ n, 1 ≤ n → n ≤ 35 →
    ∃ k ≥ 1, ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i)
```

the body of formal-conjectures' `erdos_389` for n ≤ 35 (`Erdos389Upstream.upstream_main_of_ge_36`
checks this against the upstream statement: with it, upstream `erdos_389` follows from its cases
n ≥ 36 alone). The witnesses go up to k = 20,021,368,432,952,066 (n = 34).

**The general lemma** (`lean/Erdos389/Governors.lean`, for every n and k, no computation). With
a = n − 1 and N = n + k − 1:

- `good_iff_choose`: the divisibility is C(2N, a) ∣ C(2N, N); `good_iff_padic`: prime by prime,
  2 v_p(N!) ≤ v_p(a!) + v_p((2N − a)!).
- `good_iff_governors`: it is enough to check that inequality at the primes dividing one of the
  ⌈a/2⌉ *governors* N, N − 1, …, N − ⌈a/2⌉ + 1, with no condition on p: a prime that divides no
  governor never needs checking. Proof: in Legendre's sums
  the term for q = p^j satisfies 2⌊N/q⌋ ≤ ⌊(2N − a)/q⌋ unless 2 (N mod q) < a, and then q divides
  the governor N − (N mod q).
- `cond_iff_carries` (the form used by the sieves): for an odd prime p > a dividing a governor
  x, the inequality at p holds iff v_p(x) ≤ the number of carries when x / p^{v_p(x)} is added to
  itself in base p (Kummer, via Mathlib's `padicValNat_choose`). Not needed by the certificates.
- `good_shift`: for even n, a witness (n, k+1) passes to (n+1, k), with the same N, unless a
  prime p ≤ n breaks it (at p > n the condition does not depend on n). The shift and this
  statement are from Patrick White's post on Erdős Problem a Day
  ([389-shift-lemma-refuted](https://erdosproblemaday.com/day/389-shift-lemma-refuted),
  2026-07-24), which refutes the unconditional shift with (4, 987) → (5, 986) (it fails at p = 3;
  rechecked by `certs.py`), calls the small-primes statement a theorem and checks it on the 13
  known even minimal witnesses; its proof is in a linked ChatGPT write-up we did not read. The
  same post also describes the large-prime reduction to N, …, N − 14 for n = 30, i.e. the
  governors. Here it is a two-step corollary of `good_iff_governors` and `cond_iff_carries`.

The governor reduction is the one behind the searches that computed A375071's larger terms, as
described in Leandre Jack's `erdos-computations` (`e389/README.md`, "Method", which says Sharvil
Kesarwani's published solver uses the same design); there it is stated through Kummer's theorem
for primes p > a + 1 (smaller primes go to an exact valuation check). Here it is a Lean theorem
for every prime, proved from Legendre's formula. The name "governor" follows the #396 searches
("Governor Set", n ∣ C(2n, n), OEIS A014847; e.g. Justin Dehorty's `erdos396`). Related Lean work: Justin Dehorty's
[`erdos396`](https://github.com/jdehorty/erdos396) (linked from OEIS A375077) formalizes carry
facts of the same kind for problem #396 (the "Small Prime Barrier Theorem", used to make a sieve
complete); its `formal/` folder has neither this criterion nor proofs of specific witnesses.

**The certificates.** For each n, `good_of_certOK` reduces `Good n k` to a Boolean check: the
prime factorization of each governor (products recomputed), primality of each factor (trial
division up to its square root; the largest factor is 171,687,979, for n = 34, 35), and the
inequality at each factor (Legendre's sums). `problems/erdos-389/certs.py` writes the
factorizations (sympy); Lean trusts none of it. The check runs in the kernel (`decide +kernel`),
**not** `native_decide`: `#print axioms` for `exists_of_le_35`, `good_iff_governors`,
`cond_iff_carries`, `good_shift` and `upstream_main_of_ge_36` lists only `propext`, `Classical.choice`,
`Quot.sound`, so the Lean compiler is not in the trusted base, and `leanchecker` re-runs the
whole computation (82–85 s for `Erdos389.Exists` in three runs). `lake build` of the module: 84–86 s.

**The witnesses** k (all checked by the kernel; whether they are least is not proved here):

| n | k | source |
|---|---|---|
| 1–29 | A375071's a(n − 1) | [OEIS A375071](https://oeis.org/A375071) b-file, read 2026-11-26 (least k per the OEIS; least in Lean only for n ≤ 12: n = 4 upstream's `mehta_four`, the others in the `Mehta*` modules, n = 5–12 with `native_decide`) |
| 30, 31 | 359503904702161, 359503904702160 | upper bounds, Leandre Jack's `e389/README.md` (first posted on the erdosproblems.com forum by KentaKitamura, as recorded there) |
| 32, 33 | 2394789405254690, 2394789405254689 | same (KentaKitamura) |
| 34, 35 | 20021368432952066, 20021368432952065 | same, the values corrected there: those Sharvil Kesarwani first posted on the forum fail, the smallest failing prime being 67 (rechecked by `certs.py`) |

**What this adds, and what it doesn't.** That each of these k works was already established by
computation: prime-valuation checks (Leandre Jack's `e389_check.py pair`, and the exhaustive
searches behind the OEIS terms) settle it quickly. What is new here is a machine-checked proof
with no trusted compiler, and the governor criterion as a general Lean theorem. As far as we
found (formal-conjectures `5bd8bfb9` and upstream `main` on 2026-11-26, which have only
`mehta_four`; Dehorty's `formal/`), no earlier formal proof covers n ≥ 13 or proves n = 4–12
without `native_decide`. Trusted: Lean's kernel, including its built-in big-number arithmetic
(GMP), as for any `decide +kernel` proof. Like everything
here, it says nothing about n ≥ 36.

**Authorship.** The two modules and `certs.py` were written by Claude Opus 5.5 in an interactive
Claude Code session (not inside the harness); the number of compile rounds was not logged.

**The criterion in the harness.** Afterwards the propose–check harness got `good_iff_governors`
as a task, stated self-contained with Mathlib only (`tasks/erdos-389/governors.lean`), once
without hints and once with a proof sketch (`governors_hints.lean`: factorial form, Legendre,
the term-by-term comparison). Run `20261126-152914-governors`, `--max-attempts 4 --budget 10`
(command line from the session; the harness does not log it):

| task | proved | attempts | model s | output tok | list-price $ | failures |
|---|---|---|---|---|---|---|
| no hints | ✓ | 2 | 163 | 19526 | 0.434 | Lean error (an unsolved goal) |
| with hints | ✓ | 3 | 401 | 47834 | 1.570 | attempt 1 ended in a CLI error with no answer (295 s, $1.26, 34,485 output tokens, above both the $1 per-call budget and the 32k per-answer cap; the CLI's message was not logged); Lean error (`omega`) |

Both proofs use only `propext`, `Classical.choice`, `Quot.sound`; they were accepted and saved
in `runs/proofs/governors/`, and pass the current checker again
(`runs/verification/recheck_governors.txt`). One task, one sample each: the hint did not help
here, and nothing more should be read into it.

Not independent: the same model wrote `Governors.lean` an hour earlier, and the accepted no-hints
proof follows its structure (same factorial lemma, same Legendre bound a + 2k + 1,
`Nat.dvd_sub_mod`). The model had no tools and ran in `/tmp`, so it could not read the file, but
the task's `@source` line, which is part of the prompt, named its path (and wrongly called it
"proved by hand"; the task file is kept as run); the hint is a summary of that proof. Read the
result as the same model reproducing its own argument.

Logs: `runs/verification/exists_le_35.txt` (`certs.py`, build, `just erdos389 check` on all 16
modules, `#print axioms`).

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


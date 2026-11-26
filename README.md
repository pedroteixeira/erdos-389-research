# erdos-389-research

Part of [research](https://github.com/pedroteixeira/research).

Claude writes Lean 4 proofs; Lean checks them. A small harness that runs the
loop (propose → check → feed back the errors → retry) under a budget, logs every
attempt, and is measured first on theorems that are already proved before it is
pointed at new ones.

First target: [Erdős problem #389](https://www.erdosproblems.com/389) —
is there, for every n ≥ 1, a k with n(n+1)…(n+k−1) | (n+k)…(n+2k−1)? The
problem is open; the smallest k is known numerically for small n
(Bhavik Mehta, per [erdosproblems.com/389](https://www.erdosproblems.com/389); now
[OEIS A375071](https://oeis.org/A375071)), and
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/389.lean)
has the n = 4 case (k = 207) proved in Lean.

## Results

- **Lean proofs of the least k for n = 1, 2, 3 and 5–12** (`IsLeast`, same statement as
  formal-conjectures' `mehta_four`), up to k = 3,648,830. From n = 10 on, the model replaced
  brute force with a p-adic certificate (Legendre's formula, proved sound in Lean). The proof
  modules import Mathlib only and build on their own (`lean/`); `leanchecker` replays them
  through the kernel (now 16 modules: these 11, `Governors` and `Exists` below, and the
  definition/table/upstream modules). **Trust:** each `Mehta*` proof for n ≥ 5 (8 of these 11) rests on `native_decide`, so the Lean compiler is trusted;
  the kernel replay does not re-run those computations.
- **A witness for every n ≤ 35, kernel-checked** (`exists_of_le_35`: the body of
  formal-conjectures' `erdos_389` for n ≤ 35; k up to 2·10^16). It rests on a general Lean
  theorem, the *governor criterion*: n(n+1)⋯(n+k−1) ∣ (n+k)⋯(n+2k−1) iff Legendre's inequality
  holds at the primes dividing the ⌈(n−1)/2⌉ numbers N, N−1, … (N = n+k−1), plus its Kummer
  form, and the corollary that a witness for even n passes to n+1 unless a prime p ≤ n breaks
  it (stated in an Erdős Problem a Day post); then per n a certificate (factorizations of those numbers) checked by the kernel. **No
  `native_decide`**: only `propext`, `Classical.choice`, `Quot.sound`. Minimality is not
  claimed (the k are A375071's terms for n ≤ 29 and published upper bounds for n = 30–35), and
  that each k works was already known by computation; what's new is the formal proof (as far as
  we found, no earlier one covers n ≥ 13). Written by Claude in an interactive session; given
  afterwards to the harness as a task, the criterion was proved in 2 attempts without hints
  (3 with a proof sketch), reproducing its own earlier argument. See RESULTS.md.
- **Eval on 19 theorems already proved in formal-conjectures:** 18/19, 11 on the first attempt
  (two of the eight first-attempt failures were the harness's own splicing, not the model's
  proof; see RESULTS.md).
- **Checker:** hardened through five automated review rounds *after* the runs above; 15
  adversarial cases (14 cheats), all rejected; every accepted proof (29) then re-verified with
  the final version. The model's code still runs in the checking process (see "Known limit").
- **Cost:** about 12 USD of model tokens at API list prices, run on a Claude subscription.

Details in [`RESULTS.md`](RESULTS.md), the technical report [`paper/main.pdf`](paper/main.pdf),
and, for a non-technical introduction to the problem,
[`docs/erdos-389-for-everyone.md`](docs/erdos-389-for-everyone.md)
([PDF](docs/erdos-389-for-everyone.pdf)).

This does not settle the open problem: one n at a time can never show that k exists for
every n.

## Provenance of each result

Lean checks a proof of the Lean statement, not that the statement is the problem. So, per n:

| n | least k | statement | k cross-checked outside Lean | proof | upstream |
|---|---|---|---|---|---|
| 1, 2, 3 | 1, 5, 4 | ours | exhaustive search (`min_k.py`) | harness, `interval_cases` + `decide`/`norm_num` | [PR #8335](https://github.com/google-deepmind/formal-conjectures/pull/8335), under review (see below) |
| 5, 6, 7 | 206, 2475, 984 | ours | exhaustive search (`min_k.py`) | harness, bounded `native_decide` | [PR #8335](https://github.com/google-deepmind/formal-conjectures/pull/8335), under review (see below) |
| 4 | 207 | formal-conjectures | — | formal-conjectures (PR #4131) | merged |
| 8, 9 | 8171, 8170 | ours | exhaustive search | harness, bounded `native_decide` | too long for the repo |
| 10, 11 | 45144, 45143 | ours | exhaustive search | harness, p-adic certificate | too long for the repo |
| 12 | 3648830 | ours | divisibility at k only (`check_oeis.py`); minimality only in Lean | harness, p-adic certificate | too long for the repo |
| 1–35 (existence only) | A375071 (n ≤ 29), upper bounds (n = 30–35) | upstream `erdos_389`'s body, n ≤ 35 | valuation check at every relevant prime (`certs.py`) | interactive session, governor criterion + kernel-checked certificates | not proposed |

- **"ours"** means written by us in the shape of upstream's `mehta_four`, changing only n
  and k; these statements have not been reviewed upstream (n ≤ 7 are in the open PR).
- **The PR's proofs are not the harness's.** For the upstream PR, the n ≤ 7 proofs were
  rewritten (outside the harness, by Claude in an interactive session) into one template, as
  `mehta_four`, with bounded `native_decide`, and rebuilt on upstream `main`; for n = 1, 2, 3
  and 6 they differ from the harness proofs in `lean/`.
- **One definition.** `lean/Erdos389/Defs.lean` defines `Good n k` (the divisibility, as in
  upstream's `erdos_389`) and `LeastK n K`. `Erdos389.Table` makes Lean check that every
  hand-written statement is exactly `LeastK n K`, so a drifted copy would not compile.
- **Against upstream.** `lean/Erdos389Upstream.lean` imports formal-conjectures and checks
  that upstream's `mehta_four` *is* `LeastK 4 207`, and that `LeastK` yields the upstream main
  statement `erdos_389` (its type is read with `type_of%`, so an upstream change breaks the
  build).
- **k values** are OEIS A375071's a(n−1) (the sequence has offset 0); for n = 30–35, the
  upper-bound witnesses tabulated in Leandre Jack's
  [`erdos-computations`](https://github.com/leandrejack-afk/erdos-computations/tree/main/e389)
  (with its corrected n = 34, 35).
- **Existence for n ≤ 35.** `Erdos389Upstream.upstream_main_of_ge_36` derives upstream
  `erdos_389` (its type read with `type_of%`) from the cases n ≥ 36 plus `exists_of_le_35`, so
  the latter's statement is upstream's body.
- **Trust:** every `Mehta*` proof for n ≥ 5 uses `native_decide` (the Lean compiler is trusted;
  `leanchecker` accepts its auxiliary axioms and does not redo the computation); n = 1–3 use
  only `propext`, `Classical.choice`, `Quot.sound`.

## Layout

| path | what |
|---|---|
| `harness/prove.py` | the loop: model call, splice, Lean check, retries, JSONL log |
| `harness/make_tasks.py` | builds eval tasks from already-proved theorems of formal-conjectures, and self-tests that each reference proof passes the same checker |
| `harness/report.py` | JSONL log → Markdown table |
| `tasks/eval/` | eval tasks (reference proofs in `tasks/eval/ref/`, never shown to the model) |
| `tasks/erdos-389/` | new cases: minimal k for n ≠ 4 |
| `problems/erdos-389/` | minimal-k computation, notes, and `certs.py` (the n ≤ 35 certificates) |
| `runs/` | one JSONL per run: prompt, response, Lean output, verdict, time, tokens |
| `paper/` | technical report (Typst source + PDF) |
| `docs/` | the problem's history for a general audience (Markdown + PDF) |
| `lean/` | the Erdős #389 proofs as a standalone Lean project (Mathlib only): `lake build`, then `./check.sh` for a kernel replay with `leanchecker`; `Erdos389/Governors.lean` (the general criterion) and `Erdos389/Exists.lean` (n ≤ 35) |

## The checker

A proof only counts if Lean accepts it *and* it proves the task's statement:

- the model returns helpers + the target theorem; the harness keeps only the
  helpers and the proof and re-emits the **statement from the task**;
- a copy of the statement is elaborated **before** any model text, and
  `example : type_of% @ref := @target` checks the target against it — so helper
  lemmas can't shadow names or change how the statement reads;
- no `sorry`/`admit`/`axiom`/`implemented_by`/`extern`/`unsafe`/`instance`/
  notation/macros in model text; helpers live in their own `section`;
- no `#` commands, meta commands (`run_cmd`, …) or elaboration-time code (`by_elab`,
  `simproc`, `IO`) in model text, and `@[...]` limited to a short allowlist (codex review);
- the axiom report is printed by trusted Lean at the end of the file, tagged with a nonce
  drawn per check, and accepted only if Lean exits cleanly;
- the axioms must be only `propext`, `Classical.choice`, `Quot.sound` and
  the compiler-trust axioms that `native_decide` adds (formal-conjectures accepts
  `native_decide`; a proof that uses it is flagged in the log).

**Known limit.** The model's code is elaborated in the same Lean process that checks it.
Code that would run during elaboration (`by_elab`, `simproc`, elaborator or `norm_num`
attributes, `meta def`, `IO`) is kept out by the token filter and the attribute allowlist
alone; codex review found three such routes, all closed, and more may exist. The robust fix is
to check in a second, trusted process (compile the model's file, then replay its declarations
through the kernel and compare the target's type there). For the published Erdős #389 proofs
this independent check already exists: `lean/` builds without the harness and `lean/check.sh`
replays every module with `leanchecker`.

## Running

Recipes are in the `justfile` (`just` lists them); every Lean-heavy one runs under
`scripts/capped.sh`, a memory cap via systemd, one job at a time (~7–10 GB each).

```bash
just setup      # elan, formal-conjectures at FC_REV, Mathlib cache
just build      # compile the #389 proofs in lean/ (n = 11 takes ~11 min)
just check      # replay every proof module through the kernel with leanchecker
just test       # adversarial tests of the checker
just eval       # the 19-task eval (model calls on a Claude subscription)
just prove tasks/erdos-389/mehta_two.lean
just recheck runs/<run>.jsonl
just report runs/<run>.jsonl
just docs       # PDFs of docs/ and paper/
```

Model calls go through the `claude` CLI in print mode, on a Claude subscription
(`ANTHROPIC_API_KEY` is stripped from the child environment). The log still
records tokens and the API list-price equivalent, as a comparable cost metric.

`leanchecker` on the whole project at once would replay every module in parallel, each
loading Mathlib (~60 GB); `lean/check.sh` goes module by module.

## AI use

Claude (Anthropic; Claude Opus 5.5) wrote the harness, the checker, the texts and every proof:
the minimality proofs inside the harness; the governor criterion and the n ≤ 35 certificates
(`Governors.lean`, `Exists.lean`, `certs.py`) in an interactive Claude Code session. The harness
proofs were accepted by Lean through the checker, re-verified with its final version, built
standalone and replayed by `leanchecker`. The n ≤ 35 modules were built in the private lab
workspace this repository is exported from (same Lean, Mathlib and formal-conjectures pins) and
replayed by `leanchecker`; their standalone build here was not run. The checker and the n ≤ 35
change were reviewed by OpenAI's Codex; the claims were reviewed adversarially by fresh-context
Claude reviewers (`REVIEW.md`); the harness proofs were partially reviewed by hand, the n ≤ 35
modules were not.

## License

Apache-2.0 (`LICENSE`). The eval tasks are derived from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(Apache-2.0); see `NOTICE`.

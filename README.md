# erdos-389-research

Part of [research](https://github.com/pedroteixeira/research).

Claude writes Lean 4 proofs; Lean checks them. A small harness that runs the
loop (propose → check → feed back the errors → retry) under a budget, logs every
attempt, and is measured first on theorems that are already proved before it is
pointed at new ones.

First target: [Erdős problem #389](https://www.erdosproblems.com/389) —
is there, for every n ≥ 1, a k with n(n+1)…(n+k−1) | (n+k)…(n+2k−1)? The
problem is open; the smallest k is known numerically for small n
([OEIS A375071](https://oeis.org/A375071), Bhavik Mehta), and
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/389.lean)
has the n = 4 case (k = 207) proved in Lean.

## Results

- **Lean proofs of the least k for n = 1, 2, 3 and 5–12** (`IsLeast`, same statement as
  formal-conjectures' `mehta_four`), up to k = 3,648,830. From n = 10 on, the model replaced
  brute force with a p-adic certificate (Legendre's formula, proved sound in Lean). The proofs
  build on their own (`lean/`, Mathlib only) and `leanchecker` replays all 11 modules through
  the kernel.
- **Eval on 19 theorems already proved in formal-conjectures:** 18/19, 11 on the first attempt.
- **Checker:** hardened through five review rounds; 15 adversarial cases (14 cheats), all
  rejected; every accepted proof (29) re-verified with the final version.
- **Cost:** about 12 USD of model tokens at API list prices, run on a Claude subscription.

Details in [`RESULTS.md`](RESULTS.md), the technical report [`paper/main.pdf`](paper/main.pdf),
and, for a non-technical introduction to the problem,
[`docs/erdos-389-for-everyone.md`](docs/erdos-389-for-everyone.md)
([PDF](docs/erdos-389-for-everyone.pdf)).

This does not settle the open problem: one n at a time can never show that k exists for
every n.

## Layout

| path | what |
|---|---|
| `harness/prove.py` | the loop: model call, splice, Lean check, retries, JSONL log |
| `harness/make_tasks.py` | builds eval tasks from already-proved theorems of formal-conjectures, and self-tests that each reference proof passes the same checker |
| `harness/report.py` | JSONL log → Markdown table |
| `tasks/eval/` | eval tasks (reference proofs in `tasks/eval/ref/`, never shown to the model) |
| `tasks/erdos-389/` | new cases: minimal k for n ≠ 4 |
| `problems/erdos-389/` | minimal-k computation and notes |
| `runs/` | one JSONL per run: prompt, response, Lean output, verdict, time, tokens |
| `paper/` | technical report (Typst source + PDF) |
| `docs/` | the problem's history for a general audience (Markdown + PDF) |
| `lean/` | the Erdős #389 proofs as a standalone Lean project (Mathlib only): `lake build`, then `./check.sh` for a kernel replay with `leanchecker` |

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

Claude (Anthropic) wrote the harness, the checker, the texts and, inside the harness, every
proof (Claude Opus 5.5). Each proof was accepted by Lean through the checker, re-verified with
its final version, built standalone and replayed by `leanchecker`; the checker was reviewed by
OpenAI's Codex, and everything by hand.

## License

Apache-2.0 (`LICENSE`). The eval tasks are derived from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(Apache-2.0); see `NOTICE`.

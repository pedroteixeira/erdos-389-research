#set document(
  title: "Machine-checked minimal witnesses for Erdős problem #389, written by an LLM in a Lean loop",
  author: "Pedro Teixeira",
)
#set page(paper: "a4", margin: (x: 2.3cm, y: 2.4cm), numbering: "1")
#set text(font: "New Computer Modern", size: 10.5pt, lang: "en")
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.1")
#show heading: set block(above: 1.3em, below: 0.7em)
#show raw.where(block: true): set text(size: 8.4pt)
#show raw.where(block: true): block.with(fill: luma(246), inset: 7pt, radius: 3pt, width: 100%)
#show link: set text(fill: rgb("#1a4d8f"))

#align(center)[
  #text(size: 15pt, weight: "bold")[Machine-checked minimal witnesses for Erdős problem \#389,\ written by an LLM in a Lean loop]
  #v(0.6em)
  Pedro Teixeira \
  #text(size: 9pt)[#link("https://github.com/pedroteixeira/erdos-389-research")[github.com/pedroteixeira/erdos-389-research] · November 2026]
]

#v(0.8em)
#block(inset: (x: 1.2cm))[
  #set text(size: 9.5pt)
  *Abstract.* Erdős problem \#389 asks whether for every $n >= 1$ there is a $k$ with
  $n(n+1) dots.c (n+k-1) | (n+k) dots.c (n+2k-1)$. It is open; the least such $k$ is known
  numerically for $n <= 29$. We built a small harness in which an LLM (Claude Opus 5.5) proposes
  Lean 4 proofs and Lean checks them, with retries on the checker's errors and a per-attempt log.
  The checker is the part that matters: it re-emits the task's statement, compares it with a copy
  elaborated before any model text, reads only the target's axiom report, and re-evaluates every
  `native_decide` axiom; an adversarial suite of 14 cheats is rejected, 12 of them even with
  its token filter switched off. On 19 theorems already proved in Google DeepMind's formal-conjectures the harness
  proves 18 (11 on the first attempt). It then proves, for every $n <= 12$ except the known $n = 4$,
  that the tabulated $k$ is the least: 11 statements not in formal-conjectures, up to
  $k = 3","648","830$. From $n = 10$ on, multiplying the blocks out is too slow, and the model
  switched, unprompted, to a certificate based on Legendre's formula, proved sound in Lean and
  checked by `native_decide`. Every harness proof for $n >= 5$ rests on `native_decide`, so the Lean
  compiler is trusted, and the model's code runs in the checking process (Section 3). Outside
  the harness, a general criterion proved in Lean reduces the divisibility to the primes of
  $ceil((n-1) slash 2)$ numbers, and gives a kernel-checked proof, without `native_decide`,
  that a $k$ exists for every $n <= 35$ (minimality not claimed). Total
  model cost: about 12 USD at API list prices. This settles
  nothing about the open problem; it is a measured account of what an LLM-in-the-loop setup does
  on a narrow, checkable task.
]

= Introduction

The statement of Erdős problem \#389 @Bloom389 @ErdosGraham1980 fits on one line:

$ forall n >= 1, quad exists k >= 1, quad product_(i=0)^(k-1) (n+i) divides product_(i=0)^(k-1) (n+k+i). $

Let $k_"min" (n)$ be the least such $k$ when it exists. Bhavik Mehta computed $k_"min" (n)$ for
$n <= 18$; the values are OEIS A375071 @OEISA375071, since extended to $n <= 29$ by community
searches @LeandreJack. They grow quickly and irregularly: $k_"min" (4) = 207$,
$k_"min" (12) = 3","648","830$, $k_"min" (25) approx 1.07 dot 10^12$.

Google DeepMind's formal-conjectures @FormalConjectures states the problem in Lean 4
@Lean4 with Mathlib @Mathlib, together with one solved special case: `mehta_four`, the
`IsLeast` statement for $n = 4$, proved in May 2026 @FC4131. This report describes a harness
that asks an LLM for proofs of the same kind, the checker that decides whether to believe them,
and the results.

*Contributions.*
+ A propose--check--retry harness (about 400 lines of Python) with per-call, per-task and
  per-run budgets and a JSONL log of every attempt (prompt, answer, Lean output, time, tokens).
+ A checker designed against a model that might game it, with an adversarial test suite run
  with and without its cheapest layer (Section 3). Its holes were found by an automated code
  review (five rounds) after the runs below; every accepted proof was then re-run through the
  final checker.
+ An evaluation on 19 already-proved theorems (Section 4) and Lean proofs that the tabulated
  $k_"min" (n)$ is minimal for $n in {1, 2, 3, 5, dots, 12}$ (Section 5), including the
  certificate-based proofs for $n >= 10$.

= The harness

A _task_ is a Lean file whose target theorem is proved by `sorry`. For each attempt the harness
sends the task file (and, after a failure, the previous answer with the checker's output) to the
model, extracts a Lean code block from the answer, and hands it to the checker. It stops at the
first verified proof, after a fixed number of attempts, or when a budget runs out.

The model is called through the Claude Code CLI in non-interactive mode with no tools and a
short system prompt of our own, at effort `high`. Three answers ran for about 13--14 minutes
each (one eval task, $n = 9$, $n = 12$); a 32k output-token cap was added afterwards and
applied to none of the runs reported here. Each call reports its token usage, which
the log converts to an API list-price cost; that figure is used as a comparable metric
throughout. Lean 4.33.1 and Mathlib are pinned to the formal-conjectures commit
`5bd8bfb9`, and each check is one `lake env lean` run with a time limit (600--900 s).

= The checker

The threat model is a model that, under pressure to pass, produces something Lean accepts that
does not prove the task's statement. Lean's kernel rules out false proofs, but not proofs of a
_different_ statement, proofs resting on a new axiom, or a misread report. The checker has five
layers.

+ *Splice, don't trust.* The model returns helper declarations plus the target theorem. The
  harness keeps the helpers and the proof term, discards the model's copy of the statement after
  checking it matches the task's text, and re-emits the statement from the task. Helpers go in
  their own `section`, so an `open` cannot leak into the statement.
+ *Reference copy.* Before any model text, the assembled file declares
  `theorem __mathlean_ref : <statement> := by sorry`, elaborated in the task's original context.
  After the target, `example : type_of% @__mathlean_ref := @target` must type-check. A helper
  that shadows a name the statement uses (for instance a local `IsLeast := True`) changes how
  the re-emitted statement elaborates; this line catches it.
+ *Token filter on the raw text.* `sorry`, `axiom`, `implemented_by`, `extern`, `unsafe`,
  `instance`, `attribute`, notation and macro commands, `#` commands, meta commands
  (`run_cmd`, `run_tac`, ...) and code that runs during elaboration (`by_elab`, `simproc`,
  `meta def`, `IO`) are rejected anywhere in the answer, comments and strings included, as is
  any `sorry`-prefixed name (`sorryAx`); `@[...]` may only use attributes that register no
  code (`simp`, `reducible`, `inline`, ...; not `norm_num`, whose extensions are executable).
  An earlier version stripped comments first, and a `"/-"` inside a string literal could hide a
  real `axiom`.
+ *A report the model cannot forge.* The file ends with trusted Lean that collects the target's
  axioms and prints them on a line tagged with a nonce drawn for this check alone; the checker
  accepts only that line, and only if Lean exits cleanly. Every name in that trusted code is
  `_root_`-qualified, so a helper such as a stub `collectAxioms` in the task's namespace cannot
  shadow it. Earlier versions parsed
  `#print axioms`, which a model-written `#print axioms`, or elaboration-time code that prints a
  fake report and calls `IO.Process.exit 0`, could imitate. Allowed: `propext`,
  `Classical.choice`, `Quot.sound`, and the auxiliary axioms `native_decide` creates.
+ *Re-evaluating `native_decide`.* A genuine auxiliary axiom states $b = "true"$ for the boolean
  $b$ the compiler evaluated. Trusted Lean code appended to the file collects the target's
  axioms, requires that form for each one whose name contains `._native.`, and evaluates $b$
  again. A forged axiom (stating `False`, or `decide (1 = 2) = true`) fails.

`harness/test_checker.py` holds 15 cases: the real proof of `mehta_four`, plus `sorry`, use of
the admitted reference, a fake axiom report, an axiom added with `run_cmd`, the `axiom` keyword,
a shadowed `IsLeast`, an axiom hidden behind a string literal, a forged `b = true` axiom, a
`by_elab` block that prints a fake report and exits, an elaborator registered through an
attribute, a `norm_num` extension, a stub `collectAxioms` with `sorryAx`, a changed statement,
and `implemented_by`. Each case runs with the token filter on and off (except the two below);
all 28 runs behave as expected. Twelve of the fourteen cheats are stopped by a layer other
than the token filter. The exceptions are the registered elaborator and the `norm_num`
extension: both would run code inside the checking process, so only the filter stops them (see
Limitations). The holes described above were found by OpenAI's Codex over five review rounds of
the pull request, *after* the runs in Sections 4 and 5, so those runs used earlier versions of
the checker; after the last fix, every accepted proof (29) was re-run through the final checker
(`harness/recheck.py`) and still passes.

*Outside the harness.* The eleven \#389 proofs also live in a standalone Lean project
(`lean/`; the proof modules import Mathlib only, and no harness code) that builds with
`lake build`, and Lean's `leanchecker` replays each module's declarations through the kernel in
a separate process: all eleven proof modules pass, and so do the three modules of Section 5's
statement checks. A reader can therefore check the results without trusting the harness at all;
`native_decide` computations enter that replay as their auxiliary axioms, as in Section 3.

*What the checker trusts.* The Lean kernel, and, for `native_decide`, the Lean compiler and
runtime: the computation is not replayed in the kernel. formal-conjectures accepts
`native_decide` (it is how `mehta_four` is proved); a reader who does not can treat every result
below that uses it as a verified computation rather than a kernel proof.

= Evaluation on known theorems

`harness/make_tasks.py` turns already-proved theorems of `FormalConjectures/ErdosProblems` into
tasks: it copies the file up to the theorem and replaces the proof with `sorry`. We sampled 6
theorems from each of three proof-length bands (1--3, 4--10 and 11--30 lines; categories `test`,
`textbook` and `research solved`), seed 389, and added `mehta_four`. Every task's reference proof
passes the same checker the model faces (19/19). These proofs are public, so training-data
contamination is possible; Section 5 is the part without that caveat.

#figure(
  table(
    columns: 4, align: (left, center, center, center), stroke: 0.4pt,
    [*Run*], [*Proved*], [*First attempt*], [*List-price cost*],
    [Eval, 19 known theorems, $<=$ 4 attempts], [18/19], [11/19], [5.48 USD],
    [\#389, $n in {1,2,3,5,6,7}$], [6/6], [6/6], [0.24 USD],
    [\#389, $n = 8, dots, 12$, $<=$ 6 attempts], [5/5], [2/5], [6.68 USD],
  ),
  caption: [Claude Opus 5.5, effort `high`. Model time: 24 min (eval), 2 min, 44 min.],
)

The seven eval tasks not solved at once were solved on the second attempt from the checker's
error message. Two of those first-attempt failures were the harness's own fault, not the
model's: the splice left the model's docstring and attribute dangling before the helpers'
`end` (likewise one $n = 8$ attempt with a trailing `set_option … in`); counted as the
model's, they make first-attempt success look lower than the model's (it could be up to 13/19; the model's first-attempt proofs for those two were never checked). The one failure, an ordinal Ramsey monotonicity lemma, produced a single
130k-token answer that did not compile and exhausted the task's budget.

= Erdős \#389: minimal $k$ for $n <= 12$

Each task states, for one $n$, the same thing as `mehta_four`:

```lean
theorem erdos_389.variants.mehta_twelve :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (12 + i) ∣ ∏ i ∈ Finset.range k, (12 + k + i) }
      3648830
```

None of the tasks contains a hint about how to prove it.

*Where the statements come from.* Lean checks a proof of the Lean statement, not that the
statement is the problem; statement drift is a measured failure mode of AI claims on Erdős
problems @Olagoke2026. Only `mehta_four` comes from formal-conjectures; the other eleven
statements were written by us, copying its shape and changing $n$ and $K$. Three checks keep
them honest. A single definition, `LeastK n K := IsLeast {k | 1 ≤ k ∧ Good n k} K` with `Good`
the divisibility exactly as in upstream's `erdos_389`, and a theorem `Erdos389.table` that
Lean accepts only if each hand-written statement is literally `LeastK n K`. A module that
imports formal-conjectures and checks that upstream's `mehta_four` is `LeastK 4 207` and that
`LeastK` yields witnesses of upstream's main statement, whose type it reads with `type_of%`,
so an upstream change breaks the build. And $K$ cross-checked outside Lean by an exhaustive
search for $n <= 11$ (for $n = 12$, only divisibility at $K$).

#figure(
  table(
    columns: 5, align: (center, right, center, left, right), stroke: 0.4pt,
    [$n$], [$k_"min"$], [*Attempts*], [*Proof shape*], [*Lean time*],
    [1, 2, 3], [1, 5, 4], [1 each], [case analysis (`interval_cases`)], [3--4 s],
    [5], [206], [1], [bounded $forall k$ by `native_decide`], [3 s],
    [6], [2,475], [1], [bounded $forall k$], [5 s],
    [7], [984], [1], [bounded $forall k$], [3 s],
    [8], [8,171], [3], [bounded $forall k$], [49 s],
    [9], [8,170], [3], [bounded $forall k$], [49 s],
    [10], [45,144], [1], [valuation certificate (minimality)], [20 s],
    [11], [45,143], [1], [valuation certificate (minimality)], [576 s],
    [12], [3,648,830], [2], [valuation certificate (both directions)], [217 s],
  ),
  caption: [Lean proofs of $"IsLeast"$ for each $n$. $n = 4$ is already in formal-conjectures.],
)

*Brute force.* For $5 <= n <= 9$ the model's proofs decide, with `native_decide`
$forall k < K, 1 <= k -> not (A_k | B_k)$ and $A_K | B_K$, where $A_k$ and $B_k$ are the two
products. This replaces the 206 `interval_cases` goals of `mehta_four` with a single bounded
quantifier, but it still multiplies out every product. In separate, unlogged measurements
of that pattern it took about 2 s at $K = 2475$, 47 s at $K = 8171$, and did not finish in
20 minutes at $K = 45","144$ (so very roughly $K^(2.5)$, from two points). For $n <= 3$ the
proofs are a small case analysis (`interval_cases` with `decide`/`norm_num`).

*Valuation certificate.* From $n = 10$ the model wrote a different proof. Since
$A_k = (n+k-1)! slash (n-1)!$ and $B_k = (n+2k-1)! slash (n+k-1)!$,

$ A_k | B_k quad <==> quad forall p "prime", quad 2 nu_p ((n+k-1)!) <= nu_p ((n-1)!) + nu_p ((n+2k-1)!), $

and Legendre's formula $nu_p (m!) = sum_(i >= 1) floor(m slash p^i)$ makes each side a few
divisions. The $n = 12$ proof (197 lines) has three parts:

- Soundness lemmas proved in Lean: Legendre's formula for a truncated sum (`legS`), the
  factorial identities above, and the criterion as an `↔` (`crit`).
- Minimality: a function `failsK` searches for a prime witness for $k$: the primes up to 11,
  then the prime factors of the numbers just past the second block. `lowCheck` runs it for every
  $k < 3","648","830$; `native_decide` evaluates `lowCheck`, and a lemma lifts the result to
  $forall k$.
- Divisibility at $K$: `upCheck` checks the valuation inequality for every prime below
  $n + 2K = 7","297","672$, so the products, with millions of digits, are never formed.

For $n = 10, 11$ only the minimality half uses the certificate; divisibility at $K$ is decided
directly. All three proofs were re-verified after the checker was hardened. The time is the
compiled search, not the kernel; the trust caveat of Section 3 applies.

= Existence for $n <= 35$, without `native_decide`

After the harness runs, Claude (same model, in an interactive Claude Code session rather than
inside the harness) generalized the valuation certificate into one theorem for all $n$ and $k$.
With $a = n - 1$ and $N = n + k - 1$ the divisibility is $binom(2N, a) | binom(2N, N)$, and
prime by prime $2 nu_p (N!) <= nu_p (a!) + nu_p ((2N-a)!)$. The *governor criterion*
(`good_iff_governors`) says that only the primes dividing one of the $ceil(a slash 2)$ numbers
$N, N-1, dots, N - ceil(a slash 2) + 1$ need checking: in Legendre's sums the term for $q = p^j$
satisfies $2 floor(N slash q) <= floor((2N-a) slash q)$ unless $2 (N mod q) < a$, and then $q$
divides $N - (N mod q)$. This is the reduction behind the searches that found the larger terms
of A375071 @LeandreJack, where it is stated through Kummer's theorem for primes $p > a + 1$ (smaller
primes go to an exact check); the Lean theorem covers every prime. The Lean development also
proves that form (`cond_iff_carries`: for an odd prime $p > a$ dividing a governor $x$, the
inequality holds iff $nu_p (x)$ is at most the number of carries when $x slash p^(nu_p (x))$ is
added to itself in base $p$). A corollary (`good_shift`): for even $n$ a witness $(n, k+1)$ passes
to $(n+1, k)$, with the same $N$, unless a prime $p <= n$ breaks it, as stated, with the
counterexample $(4, 987) -> (5, 986)$ to the unconditional shift, in @White389.

A certificate for one $n$ is then the factorization of each governor; a Boolean checker,
proved sound, recomputes the products, tests each factor for primality by trial division and
evaluates the inequality there. The data is small (at most 17 governors, the largest prime factor
$171","687","979$), so the kernel itself runs the check (`decide +kernel`), and
`exists_of_le_35` — upstream's `erdos_389` restricted to $n <= 35$, with $k$ up to
$2.0 dot 10^16$ — depends only on `propext`, `Classical.choice` and `Quot.sound`; `leanchecker`
replays it in about 80 s. The witnesses are A375071's terms for $n <= 29$ and published upper bounds
for $n = 30, dots, 35$ @LeandreJack (KentaKitamura first posted $n = 30, dots, 33$ on the
erdosproblems.com forum; Sharvil Kesarwani's forum values for $n = 34, 35$ fail, and @LeandreJack
corrected them). That each of them works was already known from
valuation checks; what the proof adds is that no computation outside the kernel is trusted (the
compiler is not; the kernel's built-in big-number arithmetic is, as for any `decide +kernel`
proof), and the criterion as a theorem. Minimality is not claimed. Related Lean work: Justin Dehorty's search
for problem \#396 @Dehorty396 formalizes carry facts of the same kind (the "Small Prime
Barrier": in a witness block, governor failures at primes $q >= 2h + 1$ are impossible, $h + 1$ being the block length), used
there to make a sieve complete; it does not contain the criterion above or per-witness proofs.

Given afterwards to the harness as a task (statement only, Mathlib only), the criterion was proved
in 2 attempts without hints and in 3 with a proof sketch (one attempt ended in a CLI error with
no answer): one sample each, 2.00 USD in all at list price. The same model had written the proof
in the module an hour earlier, and the accepted proof follows it closely, so this measures the
model reproducing its own argument, not an independent proof.

= Limitations

- The statements for $n != 4$ are author-formalized: checked against one definition and
  against upstream as above, but not yet reviewed by anyone else (those for $n <= 7$ are in an
  open formal-conjectures pull request).
- One model, one effort level, one prompt, small samples: 19 eval tasks and 11 new
  statements. The numbers describe this setup, not LLM theorem proving in general.
- The eval tasks are public and may be in the training data; the \#389 statements for
  $n != 4$ are not in formal-conjectures (as of `5bd8bfb9`), but the idea of the certificate
  (Legendre's formula) is textbook material.
- `native_decide` puts the Lean compiler in the trusted base (for the harness proofs with $n >= 5$; the
  existence proof for $n <= 35$ does not use it).
- The model's code is elaborated in the same Lean process that checks it. Code that runs during
  elaboration is kept out by the token filter alone; the robust fix is to compile the model's
  file and replay its declarations through the kernel in a separate process, as
  `lean4checker`-style tools do.
- Nothing here bears on the open question. A computation for one $n$ at a time, however far it
  goes, cannot show that $k$ exists for every $n$.

= Related work

formal-conjectures @FormalConjectures collects Lean statements of open problems and accepts
short proofs of solved variants. OpenAI @OpenAIMath and Google DeepMind @AlphaProofNexus
publish AI-produced results with Lean artifacts. Ulas @Ulas2013 showed by computation in 2013
that a witness exists for every $n <= 20$, and noted connections with a similar Erdős–Graham
problem (we read only the abstract; Kripner et al. @Kripner2026 confirm it is the same question). Community searches on erdosproblems.com
determined $k_"min" (n)$ for $n <= 29$ and upper bounds up to $n = 35$, several with AI
assistance @Bloom389 @LeandreJack; the sibling problem \#396 @Bloom396 @OEISA375077 has a
closely related sequence and supplied the search code behind the record values @Kesarwani. In Lean,
an agent-driven project reduces \#389 to finding, for each $n$, a $k$ satisfying a prime-factor
bound (a statement at least as strong as \#389) and has proved in Lean that this bound implies
the divisibility @OpenMathAgents5292; the existence step stays open. An October 2026 preprint
answers a neighbouring Erdős–Straus question on binomial coefficients @Kripner2026, and notes
that it does not resolve \#389. This report adds Lean proofs of
minimality, and the measured setup that produced them.

= Next steps

Given a witness $k$, the governor criterion reduces existence for a further $n$ to one
certificate (kernel trial division limits how large its prime factors can be), but neither
A375071, A375077 nor @LeandreJack lists a witness beyond $n = 35$. For minimality, the criterion
offers a refutation of each $k < K$ by a prime factor of a governor (its cost not measured), but
the number of $k$ grows with $K$: $n = 13, 14$ ($K approx 3.6 dot 10^6$, $8.0 dot 10^6$) look reachable, $n = 18$
($K approx 2.6 dot 10^8$) is a stretch. A second backend running an
open Lean prover model locally would give a direct comparison on the same eval and checker. The
short proofs ($n <= 7$) fit formal-conjectures' guidelines; the longer ones would be linked from
there.

#v(0.6em)
#text(size: 9pt)[*Disclosure.* The proofs in Section 5 were written by Claude Opus 5.5 inside the
harness, those in Section 6 by Claude Opus 5.5 in an interactive Claude Code session; the harness, checker and this report were written by the author with Claude Code
(Anthropic). Code, tasks, logs and proofs are in the repository.]

#bibliography("refs.bib", style: "ieee")

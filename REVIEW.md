# Adversarial review of the claims

Format borrowed from Leandre Jack's `erdos-computations` (REVIEW.md for Erdős 389, n = 28, 29):
a reviewer with a fresh context checks every claim in the written texts against the logs and
sources, and returns a verdict with numbered edits.

- **Reviewer:** Claude (fresh context, no access to the session that produced the work), with
  read access to the repository, the run logs and public sources; it ran Python
  recomputations, not Lean. 2026-11-26.
- **Pinned inputs (md5), lab commit `1a3ebde`:** README.md `d80bfadee6f6943f5458ea3c5974a873`,
  RESULTS.md `be01c7b2f7a94cbd2ee99c625361f705`, paper/main.typ
  `5fe9037a6965259d8dbcc9af87fbc0e5`, docs/erdos-389-for-everyone.md
  `f1ed744e160f4f55a1a03d62f5a26271`, problems/erdos-389/NOTES.md
  `8340d8ba30370761bb3b69963a0cd8e3`, lean/Erdos389/Defs.lean
  `f7ac967c4ae8f21ec00afc2ff16c563b`, lean/Erdos389/Table.lean
  `c34f5640dfb81bd423ca207473a6e177`, lean/Erdos389Upstream.lean
  `5755cd7688bb208c331f9ea69c69ebf9`.

**Verdict: SAFE WITH EDITS.** Pass rates, costs, times and k values match the logs and a
recomputation; no text claims progress on the open problem. One false mathematical statement in
the lay article, one false timeline claim in the report, and several overclaims about
provenance, verification and trust placement. All items below were addressed in the commit that
adds this file.

| # | severity | finding | resolution |
|---|---|---|---|
| E1 | major | Lay article: at n = 4, k = 206 "every prime balances except 2". False: 13 also falls short (17 vs 16). | Corrected (recomputed). Also corrected in the public erdos-389-research. |
| E2 | major | Report: checker holes "closed before any result below was counted". The checker fixes came after all runs. | Rewritten: holes found after the runs; all 29 accepted proofs then re-run through the final checker. |
| E3 | major | README: n = 1–3 listed as `native_decide` (they use only propext, Classical.choice, Quot.sound); "every proof uses native_decide". The upstream PR's n ≤ 7 proofs are a template rewrite, not the harness's. | Table split; trust line scoped to n ≥ 5; PR rewrite disclosed. |
| E4 | major | "…and everything by hand" overclaims manual review. | "The proofs were partially reviewed by hand." |
| E5 | major | Module counts (11 vs 14) inconsistent, no committed evidence for Table/Upstream/14-module replay; "Mathlib only" no longer true for `lean/`. | Counts made explicit; logs committed in `runs/verification/`; "proof modules import Mathlib only". |
| E6 | major | `native_decide` trust and the same-process checker limit not stated where readers look (README Results, abstract). | Added to the README Results and the abstract. |
| E7 | minor | Runaway-answer story inaccurate: three runaways; the 32k cap was added after, applied to no reported run. | Corrected in RESULTS and the report. |
| E8 | minor | Three counted failures were the harness's own splicing (643, 792 first attempts; one n = 8 attempt). | Disclosed in RESULTS and the report. |
| E9 | minor | Brute-force timings (2 s, 47 s, > 20 min) are not in any log; "n ≤ 9" omits that n ≤ 3 differ. | Marked as separate unlogged measurements; n ≤ 3 described. |
| E10 | minor | "Stopped by a Lean-level layer" loose (one case is the Python statement comparison). | "By a layer other than the token filter." |
| E11 | minor | Mehta attributed via OEIS (the entry doesn't name him); the #389–#396 link credited to Tao alone. | Mehta via erdosproblems.com; Kesarwani credited for the link, Tao for writing it out. |
| E12 | minor | Olagoke citation has no identifier; "not previously formalized" uncheckable. | Citation notes where it was announced; "not in formal-conjectures as of 5bd8bfb9". |
| E13 | minor | 29/29, 28/28, 19/19 claims had no committed output. | Logs in `runs/verification/` (tests and self-test re-run for this). |

## Review 2: existence for n ≤ 35 and the governor criterion

- **Reviewer:** Claude (fresh context, no access to the session that produced the work), with
  read access to the repository, the logs and public sources (OEIS A375071, A375077, Leandre
  Jack's `erdos-computations`, Sharvil Kesarwani's `ErdosProblems`, Justin Dehorty's `erdos396`);
  Python recomputations with sympy, no Lean. 2026-11-26.
- **Pinned inputs (md5), lab commit `a7e16b1`:** README.md `40e102788fb5177791f2a547aa60a4c4`,
  RESULTS.md `3b4677586cffecf93c15d1a6fdbec27c`, paper/main.typ
  `fcf9269f42087d253e3341716dbeb029`, paper/refs.bib `2096e4939ba453d4e37ac936a809aae7`,
  lean/Erdos389/Governors.lean `f1348deb5a87b3dbdab07a04d4d6d149`, lean/Erdos389/Exists.lean
  `aaa97a24fbf559af8069a051bdfbd00e`, lean/Erdos389Upstream.lean
  `9317a1541a6ca4a3f0ceb029ec8f7f3f`, problems/erdos-389/certs.py
  `97d02cc259f34822ca954d1b6f021423`, runs/verification/exists_le_35.txt
  `5b3a946ed2e85c4048b2630ce065eaaa`, runs/verification/README.md
  `dc0ef9a15d21fe56ce5d0d64333144dd`. The harness eval of the criterion was not yet written
  and was not reviewed.
- **Verified:** no `native_decide`/`sorry`/`axiom` in the new Lean files (only in docstrings);
  `certs.py` reproduces `Exists.lean` byte for byte; all 35 witnesses pass Legendre's inequality
  at every prime of C(2N, a); n ≤ 7 witnesses minimal; at most 17 governors; largest governor
  prime 171,687,979 (n = 34, 35); largest k 20,021,368,432,952,066; the forum's n = 34, 35 values
  fail (smallest prime 67); the b-file equals `certs.py`'s list; `exists_of_le_35`'s statement is
  upstream `erdos_389`'s body at `5bd8bfb9`; the prose matches the Lean hypotheses; build,
  replay and axiom numbers match the log; Dehorty's `formal/` has no sufficiency criterion and no
  per-witness proof; Kesarwani's repository never uses the word "governor".

**Verdict: SAFE WITH EDITS.** All numbers check; no claim about the open problem; minimality for
n ≥ 13 not claimed. All items below were addressed in the commit that adds this section.

| # | severity | finding | resolution |
|---|---|---|---|
| E1 | major | `Governors.lean` credited the governor idea *and name* to Kesarwani's solver, which never uses the word; the name comes from the #396 searches ("Governor Set", A014847). | Docstring and RESULTS attribute the name to the #396 searches and the reduction to Jack's README (which credits Kesarwani's solver with the design). |
| E2 | major | Report abstract still said every proof for n ≥ 5 rests on `native_decide`, contradicted by the new section; the limitations line was wrong for n = 1–3. | "Every harness proof for n ≥ 5"; limitations scoped to the harness proofs. |
| E3 | minor | Jack states the reduction only for p > a + 1; the Lean theorem has no condition on p. "small primes included" ambiguous. | Both stated; "with no condition on p". |
| E4 | minor | "least in Lean for n ≤ 12, in the `Mehta*` modules, with `native_decide`": n = 4 is upstream; n = 1–3 don't use it. | Corrected in RESULTS and `Exists.lean`. |
| E5 | minor | README: "each of these 11 proofs for n ≥ 5". | "8 of these 11". |
| E6 | minor | "removal of every trusted computation" overclaims: the kernel's GMP arithmetic is trusted. | Reworded in the report; trust line added to RESULTS. |
| E7 | minor | The p = 67 recheck had no committed evidence. | `certs.py` checks the forum values; output in the log. |
| E8 | minor | "what's new" unscoped. | Scoped to what was searched (formal-conjectures, Dehorty's `formal/`). |
| E9 | minor | Report reused k for #396's block parameter. | Written with h. |
| E10 | minor | Next steps presumed a witness and small certificates; "cheaper" unmeasured. | Reworded; marked not measured. |
| E11 | minor | `Dehorty396` bib entry: invented title, URL lost in the PDF. | Title from the README, `url` field, commit noted. |
| E12 | minor | n = 30–35 first posted on the forum (KentaKitamura; Kesarwani for 34, 35). | Credited in RESULTS and the report. |
| E13 | minor | Log provenance by "see git log"; compile-round counts unlogged. | Log names the commit; round counts dropped. |
| E14 | minor | `Erdos389Upstream` docstring: "settles … for n ≤ 35". | "proves the n ≤ 35 cases". |

### Follow-up (same reviewer, lab commit `a83ee84`)

Pinned: README.md `ceebde33d2b795f81febfbbb0ede36e8`, RESULTS.md `4e3a1877e71359e1819bf9ba3c03307b`,
paper/main.typ `89aace71ab8b7e4a0fe22979b25ef397`, runs/verification/README.md
`ec2a43666410be4cd1bb2cea5fce399e`, exists_le_35.txt `09108376b702d69deba8d8a36e482496`,
REVIEW.md `cb4f9655b9ac18215e97034fbec862bb`. Checked the E1–E14 fixes against the diff and the
new harness subsection against `runs/20261126-152914-governors.jsonl`, the saved proofs and the
task files. **Verdict: SAFE WITH EDITS**; all addressed in the commit that adds this subsection.

| # | severity | finding | resolution |
|---|---|---|---|
| F1 | major | Report credited the n = 34, 35 correction to Kesarwani (he posted the failing values; Jack corrected them). | Rewritten. |
| F2 | minor | The task's `@source` line (in the prompt) said "proved by hand" and named the proof's path. | Disclosed in RESULTS; the task file is kept as it was run. |
| F3 | minor | The no-hints proof mirrors `Governors.lean` (same model, an hour earlier); hint = summary of it; undisclosed. No channel to the file found (`--tools ""`, cwd `/tmp`, no settings, no memory). | Disclosed in RESULTS and the report: not an independent proof. |
| F4 | minor | "the $1 cap stopped attempt 1" was an inference; the log only has an error and no answer. | States what was logged. |
| F5 | minor | "re-checked before saving" unlogged. | Re-check run and committed (`recheck_governors.txt`, 2/2). |
| F6 | minor | "4 attempts allowed" not logged. | Command line given, marked as not logged by the harness. |
| F7 | nit | Name credit without a source. | Dehorty's `erdos396` named. |

## Review 3: references added 2026-11-27

- **Reviewer:** Claude (fresh context), with read access to the diff and public sources (Crossref,
  the Kripner et al. PDF, erdosproblems.com /389 and /396, OEIS A375071/A375077, open-math-agents
  PR #5292 and lefttosolve.com, sharky564/ErdosProblems). 2026-11-27.
- **Pinned after the edits (md5):** paper/main.typ `7b3d4adc70e7ca9d34063b90ed7c6c89`, paper/refs.bib `d7ef620023f8d7690638cbc04d57ca2c`, docs/erdos-389-for-everyone.md `395af8e8bac69584efc87cbf255dcbcb`.
- **Verified:** Ulas 2013 is #389 (Kripner et al. §1 identify it and give witnesses through n = 20);
  Kripner et al. title, authors, date and "does not resolve Problem 389"; the lay doc's n ≤ 35 line
  matches `exists_of_le_35`; A375077 and the Kesarwani repository as cited.

**Verdict: SAFE WITH EDITS.** All items addressed in the commit that adds this section.

| # | severity | finding | resolution |
|---|---|---|---|
| G1 | minor | "The first computer results are older: 2013" unsupported; history skipped Mehta 2024. | "go back at least to 2013"; Mehta 2024 added. |
| G2 | minor | Kesarwani credited with the #389–#396 link; Ulas 2013 notes connections with a similar Erdős–Graham problem. | Ulas noted, "apparently #396". |
| G3 | minor | open-math-agents "reduces to smoothness and valuation conditions" overstated; the open leaf is at least as strong as #389. | Reworded. |
| G4 | minor | Kripner et al. is a preprint, not "answered". | "a preprint answers". |
| G5 | nit | Identification of Ulas's problem with #389 unsourced. | Cites Kripner et al. |
| G6 | nit | Schinzel as co-author and in the title. | Author Ulas; appendix in the note. |
| G7 | nit | "fastest search code" unsourced. | "search code behind the record values". |
| G8 | nit | Jack credited with bounds KentaKitamura first posted. | "collected (with corrections)". |

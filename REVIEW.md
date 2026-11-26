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

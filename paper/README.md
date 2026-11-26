# Technical report

**Machine-checked minimal witnesses for Erdős problem #389, written by an LLM in a Lean loop** — [`main.pdf`](main.pdf) (5 pages).

A propose–check–retry harness in which Claude Opus 5.5 writes Lean 4 proofs and a
hardened checker decides whether to believe them. 18/19 on already-proved
formal-conjectures theorems; Lean proofs that the tabulated least k is minimal for
every n ≤ 12 except the known n = 4, up to k = 3,648,830, with a Legendre-formula
certificate the model chose on its own from n = 10.

Source: [`main.typ`](main.typ) ([Typst](https://typst.app) 0.15), references in
[`refs.bib`](refs.bib). Build: `typst compile main.typ main.pdf`.

For a non-technical introduction to the problem, see
[`docs/erdos-389-for-everyone.md`](../docs/erdos-389-for-everyone.md)
([PDF](../docs/erdos-389-for-everyone.pdf), built with `scripts/build-docs.py`).

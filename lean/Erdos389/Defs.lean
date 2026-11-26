import Mathlib

/-!
# Erdős problem #389: the one definition every result here is about

`Good n k` is the divisibility in Erdős #389, written exactly as in the body of
google-deepmind/formal-conjectures' `Erdos389.erdos_389`
(`FormalConjectures/ErdosProblems/389.lean`):

  `n (n+1) ⋯ (n+k-1) ∣ (n+k) ⋯ (n+2k-1)`.

`LeastK n K` says `K` is the least `k ≥ 1` with `Good n k`, the shape of formal-conjectures'
`erdos_389.variants.mehta_four`. The per-`n` files state their theorems literally (as they
would appear upstream); `Erdos389.Table` checks that each of them is `LeastK n K`, and
`Erdos389Upstream` checks `LeastK` against the upstream statements themselves.
-/

namespace Erdos389

/-- The divisibility in Erdős #389 for given `n` and `k`. -/
def Good (n k : ℕ) : Prop :=
  ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i)

/-- `K` is the least `k ≥ 1` with `Good n k`. -/
def LeastK (n K : ℕ) : Prop :=
  IsLeast { k | 1 ≤ k ∧ Good n k } K

/-- A least witness is in particular a witness, in the form of the main problem. -/
theorem LeastK.exists {n K : ℕ} (h : LeastK n K) :
    ∃ k ≥ 1, ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) :=
  ⟨K, h.1.1, h.1.2⟩

/-- The same divisibility with ascending factorials:
`n.ascFactorial k = n (n+1) ⋯ (n+k-1)`. -/
theorem good_iff_ascFactorial (n k : ℕ) :
    Good n k ↔ n.ascFactorial k ∣ (n + k).ascFactorial k := by
  simp only [Good, Nat.ascFactorial_eq_prod_range]

end Erdos389

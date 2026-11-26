import Mathlib

/-!
# Erdős problem #389, minimal k for n = 2

`5` is the least `k ≥ 1` with `n (n+1) ⋯ (n+k-1) ∣ (n+k) ⋯ (n+2k-1)` for `n = 2`
(OEIS A375071, term a(n-1)). The statement was written by us in the shape of
formal-conjectures' `erdos_389.variants.mehta_four`, changing only `n` and `K`; it is not
in formal-conjectures. `Erdos389.Table` checks that it is exactly `LeastK n K`
(`Erdos389/Defs.lean`).

Proof written by Claude Opus 5.5 in the propose–check harness of this repository
(run `20261126-084604-erdos389-new`, attempt 1) and accepted by its checker; helpers are
kept in their own namespace so all cases can be imported together.
-/

namespace Erdos389

/-- The minimal $k$ for $n = 2$ is $5$. -/
theorem erdos_389.variants.mehta_two :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (2 + i) ∣ ∏ i ∈ Finset.range k, (2 + k + i) }
      5 := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    first
      | (simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
      | decide
  · intro k hk
    obtain ⟨hk, hd⟩ := hk
    by_contra h
    push_neg at h
    interval_cases k <;>
      first
        | (simp only [Finset.prod_range_succ, Finset.prod_range_zero] at hd; norm_num at hd)
        | (revert hd; decide)

end Erdos389

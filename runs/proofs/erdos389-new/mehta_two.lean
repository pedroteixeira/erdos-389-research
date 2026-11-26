-- @theorem: erdos_389.variants.mehta_two
-- @source: new — minimal k for n = 2 (OEIS A375071, Bhavik Mehta's table); not in formal-conjectures
-- @timeout: 900
import Mathlib

namespace Erdos389

/-- The minimal $k$ for $n = 2$ is $5$. -/
theorem __mathlean_ref :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (2 + i) ∣ ∏ i ∈ Finset.range k, (2 + k + i) }
      5 := by sorry

section MathLeanHelpers

end MathLeanHelpers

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

example : type_of% @__mathlean_ref := @erdos_389.variants.mehta_two

#print axioms erdos_389.variants.mehta_two

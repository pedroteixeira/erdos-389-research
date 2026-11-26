-- @theorem: erdos_389.variants.mehta_three
-- @source: new — minimal k for n = 3 (OEIS A375071, Bhavik Mehta's table); not in formal-conjectures
-- @timeout: 900
import Mathlib

namespace Erdos389

/-- The minimal $k$ for $n = 3$ is $4$. -/
theorem __mathlean_ref :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (3 + i) ∣ ∏ i ∈ Finset.range k, (3 + k + i) }
      4 := by sorry

section MathLeanHelpers

end MathLeanHelpers

theorem erdos_389.variants.mehta_three :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (3 + i) ∣ ∏ i ∈ Finset.range k, (3 + k + i) }
      4 := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    first
      | decide
      | norm_num [Finset.prod_range_succ]
  · rintro k ⟨hk, hd⟩
    by_contra h
    push_neg at h
    interval_cases k <;>
      first
        | (revert hd; decide)
        | (norm_num [Finset.prod_range_succ] at hd)
        | (simp [Finset.prod_range_succ] at hd; omega)

example : type_of% @__mathlean_ref := @erdos_389.variants.mehta_three

#print axioms erdos_389.variants.mehta_three

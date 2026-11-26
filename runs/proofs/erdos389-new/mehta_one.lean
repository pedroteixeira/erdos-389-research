-- @theorem: erdos_389.variants.mehta_one
-- @source: new — minimal k for n = 1 (OEIS A375071, Bhavik Mehta's table); not in formal-conjectures
-- @timeout: 900
import Mathlib

namespace Erdos389

/-- The minimal $k$ for $n = 1$ is $1$. -/
theorem __mathlean_ref :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (1 + i) ∣ ∏ i ∈ Finset.range k, (1 + k + i) }
      1 := by sorry

section MathLeanHelpers

end MathLeanHelpers

theorem erdos_389.variants.mehta_one :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (1 + i) ∣ ∏ i ∈ Finset.range k, (1 + k + i) }
      1 := by
  constructor
  · refine ⟨le_rfl, ?_⟩
    simp [Finset.prod_range_one]
  · intro k hk
    exact hk.1

example : type_of% @__mathlean_ref := @erdos_389.variants.mehta_one

#print axioms erdos_389.variants.mehta_one

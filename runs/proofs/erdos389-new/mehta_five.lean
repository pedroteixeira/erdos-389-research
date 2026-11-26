-- @theorem: erdos_389.variants.mehta_five
-- @source: new — minimal k for n = 5 (OEIS A375071, Bhavik Mehta's table); not in formal-conjectures
-- @timeout: 900
import Mathlib

namespace Erdos389

/-- The minimal $k$ for $n = 5$ is $206$. -/
theorem __mathlean_ref :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (5 + i) ∣ ∏ i ∈ Finset.range k, (5 + k + i) }
      206 := by sorry

section MathLeanHelpers

end MathLeanHelpers

theorem erdos_389.variants.mehta_five :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (5 + i) ∣ ∏ i ∈ Finset.range k, (5 + k + i) }
      206 := by
  constructor
  · rw [Set.mem_setOf_eq]
    refine ⟨by norm_num, ?_⟩
    native_decide
  · intro k hk
    rw [Set.mem_setOf_eq] at hk
    obtain ⟨hk1, hk⟩ := hk
    by_contra h
    push_neg at h
    have key : ∀ k < 206, 1 ≤ k →
        ¬ (∏ i ∈ Finset.range k, (5 + i) ∣ ∏ i ∈ Finset.range k, (5 + k + i)) := by
      native_decide
    exact key k h hk1 hk

example : type_of% @__mathlean_ref := @erdos_389.variants.mehta_five

#print axioms erdos_389.variants.mehta_five

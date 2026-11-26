-- @theorem: erdos_389.variants.mehta_seven
-- @source: new — minimal k for n = 7 (OEIS A375071, Bhavik Mehta's table); not in formal-conjectures
-- @timeout: 900
import Mathlib

namespace Erdos389

/-- The minimal $k$ for $n = 7$ is $984$. -/
theorem __mathlean_ref :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (7 + i) ∣ ∏ i ∈ Finset.range k, (7 + k + i) }
      984 := by sorry

section MathLeanHelpers

end MathLeanHelpers

theorem erdos_389.variants.mehta_seven :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (7 + i) ∣ ∏ i ∈ Finset.range k, (7 + k + i) }
      984 := by
  have h1 : ∀ k, k < 984 → 1 ≤ k →
      ¬ (∏ i ∈ Finset.range k, (7 + i) ∣ ∏ i ∈ Finset.range k, (7 + k + i)) := by
    native_decide
  have h2 : ∏ i ∈ Finset.range 984, (7 + i) ∣ ∏ i ∈ Finset.range 984, (7 + 984 + i) := by
    native_decide
  constructor
  · rw [Set.mem_setOf_eq]
    exact ⟨by norm_num, h2⟩
  · rw [mem_lowerBounds]
    intro k hk
    rw [Set.mem_setOf_eq] at hk
    obtain ⟨hk1, hk⟩ := hk
    by_contra h
    push_neg at h
    exact h1 k h hk1 hk

example : type_of% @__mathlean_ref := @erdos_389.variants.mehta_seven

#print axioms erdos_389.variants.mehta_seven

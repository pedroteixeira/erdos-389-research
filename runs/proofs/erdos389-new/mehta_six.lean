-- @theorem: erdos_389.variants.mehta_six
-- @source: new — minimal k for n = 6 (OEIS A375071, Bhavik Mehta's table); not in formal-conjectures
-- @timeout: 900
import Mathlib

namespace Erdos389

/-- The minimal $k$ for $n = 6$ is $2475$. -/
theorem __mathlean_ref :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (6 + i) ∣ ∏ i ∈ Finset.range k, (6 + k + i) }
      2475 := by sorry

section MathLeanHelpers
theorem erdos389_mehta_six_helper_lt :
    ∀ k < 2475, 1 ≤ k →
      ¬ (∏ i ∈ Finset.range k, (6 + i) ∣ ∏ i ∈ Finset.range k, (6 + k + i)) := by
  native_decide

theorem erdos389_mehta_six_helper_mem :
    ∏ i ∈ Finset.range 2475, (6 + i) ∣ ∏ i ∈ Finset.range 2475, (6 + 2475 + i) := by
  native_decide
end MathLeanHelpers

theorem erdos_389.variants.mehta_six :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (6 + i) ∣ ∏ i ∈ Finset.range k, (6 + k + i) }
      2475 := by
  constructor
  · simp only [Set.mem_setOf_eq]
    exact ⟨by norm_num, erdos389_mehta_six_helper_mem⟩
  · intro k hk
    simp only [Set.mem_setOf_eq] at hk
    obtain ⟨hk1, hk⟩ := hk
    by_contra h
    push_neg at h
    exact erdos389_mehta_six_helper_lt k h hk1 hk

example : type_of% @__mathlean_ref := @erdos_389.variants.mehta_six

#print axioms erdos_389.variants.mehta_six

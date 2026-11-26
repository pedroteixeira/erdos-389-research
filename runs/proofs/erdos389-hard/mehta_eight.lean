-- @theorem: erdos_389.variants.mehta_eight
-- @source: new — minimal k for n = 8 (OEIS A375071, Bhavik Mehta's table); not in formal-conjectures
-- @timeout: 900
import Mathlib

namespace Erdos389

/-- The minimal $k$ for $n = 8$ is $8171$. -/
theorem __mathlean_ref :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (8 + i) ∣ ∏ i ∈ Finset.range k, (8 + k + i) }
      8171 := by sorry

section MathLeanHelpers
set_option maxHeartbeats 0 in
theorem erdos389_mehta_eight_below :
    ∀ k < 8171, 1 ≤ k →
      ¬ (∏ i ∈ Finset.range k, (8 + i) ∣ ∏ i ∈ Finset.range k, (8 + k + i)) := by
  native_decide

set_option maxHeartbeats 0 in
theorem erdos389_mehta_eight_at :
    ∏ i ∈ Finset.range 8171, (8 + i) ∣ ∏ i ∈ Finset.range 8171, (8 + 8171 + i) := by
  native_decide
end MathLeanHelpers

theorem erdos_389.variants.mehta_eight :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (8 + i) ∣ ∏ i ∈ Finset.range k, (8 + k + i) }
      8171 := by
  constructor
  · exact ⟨by norm_num, erdos389_mehta_eight_at⟩
  · intro k hk
    obtain ⟨hk1, hk⟩ := hk
    by_contra h
    exact erdos389_mehta_eight_below k (Nat.lt_of_not_le h) hk1 hk

example : type_of% @__mathlean_ref := @erdos_389.variants.mehta_eight

#print axioms erdos_389.variants.mehta_eight

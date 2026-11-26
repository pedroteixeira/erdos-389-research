import Mathlib

/-!
# Erdős problem #389, minimal k for n = 8

`8171` is the least `k ≥ 1` with `n (n+1) ⋯ (n+k-1) ∣ (n+k) ⋯ (n+2k-1)` for `n = 8`
(OEIS A375071, term a(n-1)). The statement was written by us in the shape of
formal-conjectures' `erdos_389.variants.mehta_four`, changing only `n` and `K`; it is not
in formal-conjectures. `Erdos389.Table` checks that it is exactly `LeastK n K`
(`Erdos389/Defs.lean`).

Proof written by Claude Opus 5.5 in the propose–check harness of this repository
(run `20261126-091303-erdos389-hard`, attempt 3) and accepted by its checker; helpers are
kept in their own namespace so all cases can be imported together.
-/

namespace Erdos389.Aux8

set_option maxHeartbeats 0 in
theorem erdos389_mehta_eight_below :
    ∀ k < 8171, 1 ≤ k →
      ¬ (∏ i ∈ Finset.range k, (8 + i) ∣ ∏ i ∈ Finset.range k, (8 + k + i)) := by
  native_decide

set_option maxHeartbeats 0 in
theorem erdos389_mehta_eight_at :
    ∏ i ∈ Finset.range 8171, (8 + i) ∣ ∏ i ∈ Finset.range 8171, (8 + 8171 + i) := by
  native_decide

end Erdos389.Aux8

namespace Erdos389

open Erdos389.Aux8 in
/-- The minimal $k$ for $n = 8$ is $8171$. -/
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

end Erdos389

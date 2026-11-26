import Mathlib

/-!
# Erdős problem #389, minimal k for n = 6

`2475` is the least `k ≥ 1` with `n (n+1) ⋯ (n+k-1) ∣ (n+k) ⋯ (n+2k-1)` for `n = 6`
(OEIS A375071). Statement as in google-deepmind/formal-conjectures
(`FormalConjectures/ErdosProblems/389.lean`, cf. `erdos_389.variants.mehta_four`).

Proof written by Claude Opus 5.5 in the propose–check harness of this repository
(run `20261126-084604-erdos389-new`, attempt 1) and accepted by its checker; helpers are
kept in their own namespace so all cases can be imported together.
-/

namespace Erdos389.Aux6

theorem erdos389_mehta_six_helper_lt :
    ∀ k < 2475, 1 ≤ k →
      ¬ (∏ i ∈ Finset.range k, (6 + i) ∣ ∏ i ∈ Finset.range k, (6 + k + i)) := by
  native_decide

theorem erdos389_mehta_six_helper_mem :
    ∏ i ∈ Finset.range 2475, (6 + i) ∣ ∏ i ∈ Finset.range 2475, (6 + 2475 + i) := by
  native_decide

end Erdos389.Aux6

namespace Erdos389

open Erdos389.Aux6 in
/-- The minimal $k$ for $n = 6$ is $2475$. -/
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

end Erdos389

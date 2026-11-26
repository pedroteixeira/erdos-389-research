import Mathlib

/-!
# Erdős problem #389, minimal k for n = 5

`206` is the least `k ≥ 1` with `n (n+1) ⋯ (n+k-1) ∣ (n+k) ⋯ (n+2k-1)` for `n = 5`
(OEIS A375071). Statement as in google-deepmind/formal-conjectures
(`FormalConjectures/ErdosProblems/389.lean`, cf. `erdos_389.variants.mehta_four`).

Proof written by Claude Opus 5.5 in the propose–check harness of this repository
(run `20261126-084604-erdos389-new`, attempt 1) and accepted by its checker; helpers are
kept in their own namespace so all cases can be imported together.
-/

namespace Erdos389

/-- The minimal $k$ for $n = 5$ is $206$. -/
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

end Erdos389

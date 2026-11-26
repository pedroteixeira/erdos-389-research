-- @theorem: erdos_389.governor_criterion
-- @source: new — the "governor" criterion behind the sieves for OEIS A375071 (n = a + 1, N = a + k); proved by hand in lean/Erdos389/Governors.lean (good_iff_governors), not shown to the model
-- @timeout: 600
import Mathlib

namespace Erdos389

/-- With `n = a + 1` and `N = a + k`: `n (n+1) ⋯ (n+k-1) ∣ (n+k) ⋯ (n+2k-1)` iff Legendre's
inequality `2 v_p(N!) ≤ v_p(a!) + v_p((2N-a)!)` holds at every prime `p` dividing one of the
"governors" `N, N-1, …, N-⌈a/2⌉+1`. -/
theorem erdos_389.governor_criterion (a k : ℕ) :
    (∏ i ∈ Finset.range k, (a + 1 + i) ∣ ∏ i ∈ Finset.range k, (a + 1 + k + i)) ↔
      ∀ p, p.Prime → (∃ i < (a + 1) / 2, p ∣ a + k - i) →
        2 * padicValNat p (a + k).factorial ≤
          padicValNat p a.factorial + padicValNat p (a + 2 * k).factorial := by
  sorry

end Erdos389

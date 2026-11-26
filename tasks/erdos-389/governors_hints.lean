-- @theorem: erdos_389.governor_criterion
-- @source: new — the "governor" criterion behind the sieves for OEIS A375071 (n = a + 1, N = a + k); proved by hand in lean/Erdos389/Governors.lean (good_iff_governors), not shown to the model
-- @timeout: 600
-- @hints: The products are (a+k)!/a! and (a+2k)!/(a+k)!, so the divisibility is (a+k)! * (a+k)! ∣ a! * (a+2k)!; compare prime by prime (Nat.factorization_prime_le_iff_dvd, Nat.factorization_def) and use Legendre (padicValNat_factorial, one bound b for all three sums). Forward direction is immediate. Backward: for a prime dividing no governor compare the Legendre sums term by term, q = p^j with j ≥ 1: 2 * (N / q) ≤ (2N - a) / q holds unless 2 * (N % q) < a, and then i = N % q < ⌈a/2⌉ and q ∣ N - i (Nat.dvd_sub_mod), so p divides a governor.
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

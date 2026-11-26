import Mathlib

/-!
# Erdős problem #389, minimal k for n = 10

`45144` is the least `k ≥ 1` with `n (n+1) ⋯ (n+k-1) ∣ (n+k) ⋯ (n+2k-1)` for `n = 10`
(OEIS A375071, term a(n-1)). The statement was written by us in the shape of
formal-conjectures' `erdos_389.variants.mehta_four`, changing only `n` and `K`; it is not
in formal-conjectures. `Erdos389.Table` checks that it is exactly `LeastK n K`
(`Erdos389/Defs.lean`).

Proof written by Claude Opus 5.5 in the propose–check harness of this repository
(run `20261126-091303-erdos389-hard`, attempt 1) and accepted by its checker; helpers are
kept in their own namespace so all cases can be imported together.
-/

namespace Erdos389.Aux10

def leg (p n : ℕ) : ℕ := ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i

theorem leg_eq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p (Nat.factorial n) = leg p n := by
  haveI := Fact.mk hp
  exact padicValNat_factorial (Nat.lt_succ_self _)

theorem prod_fact_m10 (a b k : ℕ) (hb : a + 1 = b) :
    Nat.factorial a * ∏ i ∈ Finset.range k, (b + i) = Nat.factorial (a + k) := by
  subst hb
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show a + (k + 1) = (a + k) + 1 by omega,
      Nat.factorial_succ]
    ring

theorem not_dvd_of_wit_m10 (k p : ℕ) (hp : p.Prime)
    (h : leg p 9 + leg p (9 + k + k) < 2 * leg p (9 + k)) :
    ¬ (∏ i ∈ Finset.range k, (10 + i) ∣ ∏ i ∈ Finset.range k, (10 + k + i)) := by
  haveI := Fact.mk hp
  intro hdvd
  have hA := prod_fact_m10 9 10 k rfl
  have hB := prod_fact_m10 (9 + k) (10 + k) k (by omega)
  have hA0 : ∏ i ∈ Finset.range k, (10 + i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by omega)
  have hB0 : ∏ i ∈ Finset.range k, (10 + k + i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by omega)
  have eA := congrArg (padicValNat p) hA
  have eB := congrArg (padicValNat p) hB
  rw [padicValNat.mul (Nat.factorial_ne_zero _) hA0] at eA
  rw [padicValNat.mul (Nat.factorial_ne_zero _) hB0] at eB
  simp only [leg_eq hp] at eA eB
  have hle : padicValNat p (∏ i ∈ Finset.range k, (10 + i)) ≤
      padicValNat p (∏ i ∈ Finset.range k, (10 + k + i)) :=
    (padicValNat_dvd_iff_le hB0).mp (dvd_trans pow_padicValNat_dvd hdvd)
  omega

theorem mehta10_check : ∀ k, k < 45144 → 1 ≤ k →
    (∃ j, j < 5 ∧ ∃ m, m < 300 ∧
        (leg ((k+5+j)/(m+1)) 9 + leg ((k+5+j)/(m+1)) (9+k+k) < 2 * leg ((k+5+j)/(m+1)) (9+k) ∧
         2 ≤ (k+5+j)/(m+1) ∧ Nat.minFac ((k+5+j)/(m+1)) = (k+5+j)/(m+1))) ∨
    (∃ p, p < k + 10 ∧ (leg p 9 + leg p (9+k+k) < 2 * leg p (9+k) ∧ 2 ≤ p ∧ Nat.minFac p = p)) := by
  native_decide

end Erdos389.Aux10

namespace Erdos389

open Erdos389.Aux10 in
/-- The minimal $k$ for $n = 10$ is $45144$. -/
theorem erdos_389.variants.mehta_ten :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (10 + i) ∣ ∏ i ∈ Finset.range k, (10 + k + i) }
      45144 := by
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · native_decide
  · rintro k ⟨hk1, hdvd⟩
    by_contra hlt
    have hk : k < 45144 := by omega
    have key : ∀ p, (leg p 9 + leg p (9+k+k) < 2 * leg p (9+k) ∧ 2 ≤ p ∧ Nat.minFac p = p) →
        False := by
      intro p ⟨h1, h2, h3⟩
      exact not_dvd_of_wit_m10 k p (Nat.prime_def_minFac.mpr ⟨h2, h3⟩) h1 hdvd
    rcases mehta10_check k hk hk1 with ⟨j, -, m, -, hw⟩ | ⟨p, -, hw⟩
    · exact key _ hw
    · exact key _ hw

end Erdos389

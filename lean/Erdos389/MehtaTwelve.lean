import Mathlib

/-!
# Erdős problem #389, minimal k for n = 12

`3648830` is the least `k ≥ 1` with `n (n+1) ⋯ (n+k-1) ∣ (n+k) ⋯ (n+2k-1)` for `n = 12`
(OEIS A375071, term a(n-1)). The statement was written by us in the shape of
formal-conjectures' `erdos_389.variants.mehta_four`, changing only `n` and `K`; it is not
in formal-conjectures. `Erdos389.Table` checks that it is exactly `LeastK n K`
(`Erdos389/Defs.lean`).

Proof written by Claude Opus 5.5 in the propose–check harness of this repository
(run `20261126-091303-erdos389-hard`, attempt 2) and accepted by its checker; helpers are
kept in their own namespace so all cases can be imported together.
-/

namespace Erdos389.Aux12

def legS (p : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | x, f + 1 => if x = 0 then 0 else x / p + legS p (x / p) f

theorem legS_eq (p : ℕ) : ∀ f x, legS p x f = ∑ i ∈ Finset.range f, x / p ^ (i + 1) := by
  intro f
  induction f with
  | zero => intro x; simp [legS]
  | succ f ih =>
    intro x
    rw [Finset.sum_range_succ']
    by_cases hx : x = 0
    · subst hx; simp [legS]
    · simp only [legS, if_neg hx]
      rw [ih, add_comm (x / p)]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
      · simp

theorem legS_zero (p : ℕ) : ∀ f, legS p 0 f = 0 := by
  intro f; cases f <;> simp [legS]

theorem legS_small (p x : ℕ) (h : x < p) : ∀ f, legS p x f = 0 := by
  intro f
  cases f with
  | zero => simp [legS]
  | succ f => simp [legS, Nat.div_eq_of_lt h, legS_zero]

theorem log_lt31 (p n : ℕ) (hp : 2 ≤ p) (hn : n < 2147483648) : Nat.log p n < 31 := by
  rcases Nat.eq_zero_or_pos n with h0 | hn0
  · subst h0; simp
  · by_contra h
    push_neg at h
    have h1 : p ^ 31 ≤ p ^ Nat.log p n := Nat.pow_le_pow_right (by omega) h
    have h2 : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p (by omega)
    have h3 : 2 ^ 31 ≤ p ^ 31 := Nat.pow_le_pow_left hp 31
    have h4 : (2:ℕ) ^ 31 = 2147483648 := by norm_num
    omega

theorem pv_fact (p n : ℕ) (hp : p.Prime) (hn : n < 2147483648) :
    padicValNat p (Nat.factorial n) = legS p n 30 := by
  haveI := Fact.mk hp
  rw [padicValNat_factorial (log_lt31 p n hp.two_le hn), legS_eq, Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm 1 i]

def okP (p k : ℕ) : Bool :=
  decide (2 * legS p (11 + k) 30 ≤ legS p 11 30 + legS p (11 + k + k) 30)

theorem prod_shift (a c k : ℕ) (hc : c = a + 1) :
    Nat.factorial a * ∏ i ∈ Finset.range k, (c + i) = Nat.factorial (a + k) := by
  subst hc
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show a + (k + 1) = (a + k) + 1 from rfl,
      Nat.factorial_succ]
    ring

theorem crit (k : ℕ) (hk : k < 1000000000) :
    (∏ i ∈ Finset.range k, (12 + i) ∣ ∏ i ∈ Finset.range k, (12 + k + i)) ↔
      ∀ p, p.Prime → okP p k = true := by
  have h1 : Nat.factorial 11 * ∏ i ∈ Finset.range k, (12 + i) = Nat.factorial (11 + k) :=
    prod_shift 11 12 k rfl
  have h2 : Nat.factorial (11 + k) * ∏ i ∈ Finset.range k, (12 + k + i)
      = Nat.factorial (11 + k + k) :=
    prod_shift (11 + k) (12 + k) k (by omega)
  have hf : ∀ n, Nat.factorial n ≠ 0 := Nat.factorial_ne_zero
  have e : (∏ i ∈ Finset.range k, (12 + i) ∣ ∏ i ∈ Finset.range k, (12 + k + i)) ↔
      Nat.factorial (11 + k) * Nat.factorial (11 + k) ∣
        Nat.factorial 11 * Nat.factorial (11 + k + k) := by
    have l : Nat.factorial 11 * Nat.factorial (11 + k) * ∏ i ∈ Finset.range k, (12 + i) =
        Nat.factorial (11 + k) * Nat.factorial (11 + k) := by
      rw [← h1]; ring
    have r : Nat.factorial 11 * Nat.factorial (11 + k) * ∏ i ∈ Finset.range k, (12 + k + i) =
        Nat.factorial 11 * Nat.factorial (11 + k + k) := by
      rw [← h2]; ring
    refine (mul_dvd_mul_iff_left (mul_ne_zero (hf 11) (hf (11 + k)))).symm.trans ?_
    rw [l, r]
  rw [e, ← Nat.factorization_prime_le_iff_dvd (mul_ne_zero (hf (11 + k)) (hf (11 + k)))
    (mul_ne_zero (hf 11) (hf (11 + k + k)))]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro hp
  rw [Nat.factorization_mul (hf _) (hf _), Nat.factorization_mul (hf _) (hf _),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp,
    pv_fact p (11 + k) hp (by omega), pv_fact p 11 hp (by norm_num),
    pv_fact p (11 + k + k) hp (by omega)]
  simp only [okP, decide_eq_true_eq]
  constructor <;> intro h <;> omega

def upCheck (k : ℕ) : ℕ → Bool
  | 0 => true
  | p + 1 => (okP p k || p.minFac != p) && upCheck k p

theorem upCheck_sound (k : ℕ) :
    ∀ N, upCheck k N = true → ∀ p, p < N → (okP p k = true ∨ p.minFac ≠ p) := by
  intro N
  induction N with
  | zero => intro _ p hp; omega
  | succ N ih =>
    intro h p hp
    simp only [upCheck, Bool.and_eq_true] at h
    rcases (show p < N ∨ p = N by omega) with hp' | hp'
    · exact ih h.2 p hp'
    · subst hp'
      have := h.1
      simpa using this

def failsK (k : ℕ) : Bool :=
  [2, 3, 5, 7, 11].any (fun p => !okP p k) ||
    [0, 2, 4, 6, 8, 10, 1, 3, 5, 7, 9].any
      (fun j => (Nat.primeFactorsList (2 * k + 22 - j)).any (fun p => !okP p k))

theorem any_sound (k : ℕ) (l : List ℕ) (hl : ∀ p ∈ l, p.Prime)
    (h : l.any (fun p => !okP p k) = true) : ∃ p, p.Prime ∧ okP p k = false := by
  rw [List.any_eq_true] at h
  obtain ⟨p, hp, h2⟩ := h
  exact ⟨p, hl p hp, by simpa using h2⟩

theorem fails_sound (k : ℕ) (h : failsK k = true) : ∃ p, p.Prime ∧ okP p k = false := by
  simp only [failsK, Bool.or_eq_true] at h
  rcases h with h | h
  · refine any_sound k _ ?_ h
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rw [List.any_eq_true] at h
    obtain ⟨j, _, hj⟩ := h
    exact any_sound k _ (fun p hp => Nat.prime_of_mem_primeFactorsList hp) hj

def lowCheck : ℕ → Bool
  | 0 => true
  | k + 1 => failsK (k + 1) && lowCheck k

theorem lowCheck_sound : ∀ K, lowCheck K = true → ∀ k, 1 ≤ k → k ≤ K → failsK k = true := by
  intro K
  induction K with
  | zero => intro _ k h1 h2; omega
  | succ K ih =>
    intro h k h1 h2
    simp only [lowCheck, Bool.and_eq_true] at h
    rcases (show k ≤ K ∨ k = K + 1 by omega) with hk | hk
    · exact ih h.2 k h1 hk
    · rw [hk]; exact h.1

theorem upCheck_true : upCheck 3648830 7297672 = true := by native_decide

theorem lowCheck_true : lowCheck 3648829 = true := by native_decide

end Erdos389.Aux12

namespace Erdos389

open Erdos389.Aux12 in
/-- The minimal $k$ for $n = 12$ is $3648830$. -/
theorem erdos_389.variants.mehta_twelve :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (12 + i) ∣ ∏ i ∈ Finset.range k, (12 + k + i) }
      3648830 := by
  constructor
  · refine ⟨by norm_num, (crit 3648830 (by norm_num)).mpr ?_⟩
    intro p hp
    by_cases hpN : p < 7297672
    · rcases upCheck_sound 3648830 7297672 upCheck_true p hpN with h | h
      · exact h
      · exact absurd hp.minFac_eq h
    · have h0 : legS p (11 + 3648830) 30 = 0 := legS_small p _ (by omega) 30
      unfold okP
      rw [h0]
      simp
  · intro k hk
    obtain ⟨hk1, hdiv⟩ := hk
    by_contra hlt
    push_neg at hlt
    obtain ⟨p, hp, hok⟩ := fails_sound k (lowCheck_sound 3648829 lowCheck_true k hk1 (by omega))
    have h3 := (crit k (by omega)).mp hdiv p hp
    rw [hok] at h3
    exact absurd h3 (by decide)

end Erdos389

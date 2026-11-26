import Mathlib
import Erdos389.Defs

/-!
# Erdős problem #389: a finite criterion for `Good n k` (the "governor" numbers)

Write `a = n - 1` and `N = n + k - 1 = a + k`. Then

  `n (n+1) ⋯ (n+k-1) = N! / a!`   and   `(n+k) ⋯ (n+2k-1) = (2N-a)! / N!`,

so `Good n k ↔ N! N! ∣ a! (2N-a)!` (`good_iff_factorial`), equivalently
`C(2N, a) ∣ C(2N, N)` (`good_iff_choose`), and prime by prime, with Legendre's formula,
`2 v_p(N!) ≤ v_p(a!) + v_p((2N-a)!)` (`good_iff_padic`).

**The governor criterion** (`good_iff_governors`). Only the primes dividing one of the
`⌈a/2⌉` numbers `N, N-1, …, N-⌈a/2⌉+1` (the *governors*) need to be checked. Reason: in
Legendre's sums, the term for `q = p^j` satisfies `2⌊N/q⌋ ≤ ⌊(2N-a)/q⌋` unless
`2 (N mod q) < a`, and then `q` (hence `p`) divides `N - (N mod q)`, a governor. This needs
no hypothesis on `p` (small primes included) and no factorization of the other numbers.

`certOK` turns the criterion into a computation over a certificate: for each governor, a
factorization into primes (primality checked by trial division up to the square root), and
Legendre's inequality at each of those primes. `good_of_certOK` proves it sound. The
computation is small enough for the kernel (`decide +kernel`), so proofs that use it need
no `native_decide`.

The name follows the searches for problem #396 ("Governor Set": `n ∣ C(2n, n)`, OEIS
A014847; e.g. Justin Dehorty's `erdos396`) and Leandre Jack's `erdos-computations`
(`e389/README.md`, "Method": a governor condition on the `⌈a/2⌉` numbers, stated for primes
`p > a + 1` through Kummer's theorem; Jack says Sharvil Kesarwani's published solver uses the
same design). Here the governors are the numbers themselves, and the reduction is proved for
every prime, from Legendre's formula.
-/

namespace Erdos389

open Finset

/-! ## Factorial, binomial and p-adic forms -/

theorem factorial_mul_prod_range (a k : ℕ) :
    a.factorial * ∏ i ∈ range k, (a + 1 + i) = (a + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ← mul_assoc, ih, show a + (k + 1) = (a + k) + 1 by omega,
      Nat.factorial_succ]
    ring

/-- `Good n k` with `n = a + 1` is `(a+k)!² ∣ a! (a+2k)!`. -/
theorem good_iff_factorial (a k : ℕ) :
    Good (a + 1) k ↔
      (a + k).factorial * (a + k).factorial ∣ a.factorial * (a + 2 * k).factorial := by
  have h1 := factorial_mul_prod_range a k
  have h2 := factorial_mul_prod_range (a + k) k
  have e : ∏ i ∈ range k, (a + 1 + k + i) = ∏ i ∈ range k, (a + k + 1 + i) :=
    prod_congr rfl fun i _ => by ring
  have hf : ∀ m : ℕ, m.factorial ≠ 0 := Nat.factorial_ne_zero
  unfold Good
  rw [e, ← mul_dvd_mul_iff_left (mul_ne_zero (hf a) (hf (a + k)))]
  have l : a.factorial * (a + k).factorial * ∏ i ∈ range k, (a + 1 + i) =
      (a + k).factorial * (a + k).factorial := by
    rw [← h1]; ring
  have r : a.factorial * (a + k).factorial * ∏ i ∈ range k, (a + k + 1 + i) =
      a.factorial * (a + 2 * k).factorial := by
    rw [mul_assoc, h2, show a + k + k = a + 2 * k by ring]
  rw [l, r]

/-- The binomial form: with `N = a + k`, `Good (a+1) k ↔ C(2N, a) ∣ C(2N, N)`. -/
theorem good_iff_choose (a k : ℕ) :
    Good (a + 1) k ↔ (2 * (a + k)).choose a ∣ (2 * (a + k)).choose (a + k) := by
  rw [good_iff_factorial]
  have hf : ∀ m : ℕ, m.factorial ≠ 0 := Nat.factorial_ne_zero
  have hA : (2 * (a + k)).choose a * a.factorial * (a + 2 * k).factorial =
      (2 * (a + k)).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * (a + k)) (k := a) (by omega)
    rwa [show 2 * (a + k) - a = a + 2 * k by omega] at this
  have hN : (2 * (a + k)).choose (a + k) * (a + k).factorial * (a + k).factorial =
      (2 * (a + k)).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * (a + k)) (k := a + k) (by omega)
    rwa [show 2 * (a + k) - (a + k) = a + k by omega] at this
  have hc : (2 * (a + k)).choose a ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [← mul_dvd_mul_iff_left hc,
    show (2 * (a + k)).choose a * (a.factorial * (a + 2 * k).factorial) =
      (2 * (a + k)).choose (a + k) * ((a + k).factorial * (a + k).factorial) by
      rw [← mul_assoc, hA, ← hN]; ring,
    mul_comm ((2 * (a + k)).choose a), mul_comm ((2 * (a + k)).choose (a + k))]
  exact mul_dvd_mul_iff_left (mul_ne_zero (hf _) (hf _))

/-- Prime by prime (Legendre): `Good (a+1) k ↔ ∀ p prime, 2 v_p((a+k)!) ≤ v_p(a!) + v_p((a+2k)!)`. -/
theorem good_iff_padic (a k : ℕ) :
    Good (a + 1) k ↔ ∀ p, p.Prime →
      2 * padicValNat p (a + k).factorial ≤
        padicValNat p a.factorial + padicValNat p (a + 2 * k).factorial := by
  have hf : ∀ m : ℕ, m.factorial ≠ 0 := Nat.factorial_ne_zero
  rw [good_iff_factorial, ← Nat.factorization_prime_le_iff_dvd
    (mul_ne_zero (hf _) (hf _)) (mul_ne_zero (hf _) (hf _))]
  refine forall_congr' fun p => imp_congr_right fun hp => ?_
  rw [Nat.factorization_mul (hf _) (hf _), Nat.factorization_mul (hf _) (hf _),
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_def _ hp,
    Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  constructor <;> intro h <;> omega

/-! ## The governor criterion -/

/-- One level of Legendre's sums: the inequality holds unless `q` divides a governor. -/
theorem level_le (a k q : ℕ) (hq : 0 < q) (h : ∀ i < (a + 1) / 2, ¬ q ∣ a + k - i) :
    2 * ((a + k) / q) ≤ a / q + (a + 2 * k) / q := by
  have hr := Nat.mod_add_div (a + k) q
  have hlt := Nat.mod_lt (a + k) hq
  by_cases h2 : a ≤ 2 * ((a + k) % q)
  · have : 2 * ((a + k) / q) ≤ (a + 2 * k) / q := by
      rw [Nat.le_div_iff_mul_le hq]
      generalize (a + k) / q = t at hr
      generalize (a + k) % q = r at hr h2
      have : 2 * t * q = 2 * (q * t) := by ring
      omega
    exact this.trans (Nat.le_add_left _ _)
  · exfalso
    exact h ((a + k) % q) (by omega) (Nat.dvd_sub_mod (a + k))

theorem padicValNat_factorial_eq_sum (p x b : ℕ) (hp : p.Prime) (hb : x < b) :
    padicValNat p x.factorial = ∑ i ∈ Ico 1 b, x / p ^ i := by
  have := Fact.mk hp
  apply padicValNat_factorial
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp; omega
  · exact lt_of_lt_of_le (Nat.log_lt_self p hx.ne') hb.le

/-- **Governor criterion.** `Good (a+1) k` holds iff Legendre's inequality holds at every
prime dividing one of the governors `a+k, a+k-1, …, a+k-⌈a/2⌉+1`. -/
theorem good_iff_governors (a k : ℕ) :
    Good (a + 1) k ↔ ∀ p, p.Prime → (∃ i < (a + 1) / 2, p ∣ a + k - i) →
      2 * padicValNat p (a + k).factorial ≤
        padicValNat p a.factorial + padicValNat p (a + 2 * k).factorial := by
  rw [good_iff_padic]
  refine ⟨fun h p hp _ => h p hp, fun h p hp => ?_⟩
  by_cases hg : ∃ i < (a + 1) / 2, p ∣ a + k - i
  · exact h p hp hg
  push Not at hg
  set b := a + 2 * k + 1
  rw [padicValNat_factorial_eq_sum p _ b hp (by omega),
    padicValNat_factorial_eq_sum p _ b hp (by omega),
    padicValNat_factorial_eq_sum p _ b hp (by omega), mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j hj => level_le a k _ (pow_pos hp.pos _) fun i hi hd => ?_
  have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
  exact hg i hi (dvd_trans (dvd_pow_self p (by omega)) hd)

/-- The same criterion in terms of `n` (as in `Good`). -/
theorem good_iff_governors' (n k : ℕ) (hn : 1 ≤ n) :
    Good n k ↔ ∀ p, p.Prime → (∃ i < n / 2, p ∣ n + k - 1 - i) →
      2 * padicValNat p (n + k - 1).factorial ≤
        padicValNat p (n - 1).factorial + padicValNat p (n + 2 * k - 1).factorial := by
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
  rw [good_iff_governors]
  simp only [show a + 1 + k - 1 = a + k by omega, show a + 1 + 2 * k - 1 = a + 2 * k by omega,
    show a + 1 - 1 = a by omega]

/-! ## The Kummer form at a large prime

For a prime `p > a` (odd) dividing a governor `x = a + k - i`, Legendre's inequality at `p`
says exactly that `v_p(x)` is at most the number of carries when `m = x / p^{v_p(x)}` is
added to itself in base `p` (`cond_iff_carries`), that is `v_p(x) ≤ v_p(C(2m, m))`
(Kummer's theorem, Mathlib's `padicValNat_choose`). This is the form in which the sieves
state the governor condition; the certificates above use Legendre's inequality directly.
-/

theorem div_of_eq_mul_add (q t r c : ℕ) (hr : r < q) (h : c = q * t + r) : c / q = t := by
  subst h
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]

theorem pred_div_of_mod_ne_zero (c q : ℕ) (h : c % q ≠ 0) : (c - 1) / q = c / q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have := Nat.mod_add_div c q
  have := Nat.mod_lt c hq
  exact div_of_eq_mul_add q (c / q) (c % q - 1) (c - 1) (by omega) (by omega)

/-- One level `q ≥ p^1` below `v_p(x)`: `N = q t + i` with `2 i < a < q`. -/
theorem low_level (a i q t N : ℕ) (hq : a < q) (hi : 2 * i < a) (ht : 1 ≤ t)
    (hN : N = q * t + i) : N / q = t ∧ (2 * N - a) / q + 1 = 2 * t := by
  refine ⟨div_of_eq_mul_add q t i N (by omega) hN, ?_⟩
  have hqt : q ≤ q * t := Nat.le_mul_of_pos_right q ht
  rw [← Nat.add_div_right _ (by omega : 0 < q)]
  refine div_of_eq_mul_add q (2 * t) (q + 2 * i - a) _ (by omega) ?_
  rw [show q * (2 * t) = 2 * (q * t) by ring]
  generalize q * t = s at hN hqt
  omega

/-- **Governor condition, Kummer form.** Let `p > a` be an odd prime and
`a + k = p^v m + i` with `v ≥ 1`, `p ∤ m` and `2 i < a` (so `p^v ∥ a + k - i`, a governor).
Then Legendre's inequality at `p` holds iff `v ≤ v_p(C(2m, m))`. -/
theorem cond_iff_of_governor (a k p i v m : ℕ) (hp : p.Prime) (hp2 : 2 < p) (hpa : a < p)
    (hi : 2 * i < a) (hv : 1 ≤ v) (hm : ¬ p ∣ m) (hx : a + k = p ^ v * m + i) :
    2 * padicValNat p (a + k).factorial ≤
        padicValNat p a.factorial + padicValNat p (a + 2 * k).factorial ↔
      v ≤ padicValNat p ((2 * m).choose m) := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero p))
  have hpv : p ≤ p ^ v := Nat.le_self_pow (by omega) p
  have hmN : 2 * m < 2 * (a + k) + 1 := by
    have : m ≤ p ^ v * m := Nat.le_mul_of_pos_left m (by omega)
    omega
  set N := a + k with hNdef
  set B := 2 * N + 1
  have e2 : a + 2 * k = 2 * N - a := by omega
  -- v_p(a!) = 0
  have ha : padicValNat p a.factorial = 0 :=
    padicValNat.eq_zero_of_not_dvd fun h => by have := hp.dvd_factorial.mp h; omega
  -- Legendre sums over `Ico 1 (B + v)` and `Ico 1 B`
  rw [ha, padicValNat_factorial_eq_sum p N (B + v) hp (by omega),
    padicValNat_factorial_eq_sum p (a + 2 * k) (B + v) hp (by omega)]
  have hC : padicValNat p ((2 * m).factorial) =
      padicValNat p ((2 * m).choose m) + 2 * padicValNat p m.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
    rw [show 2 * m - m = m by omega] at h
    have : Fact p.Prime := ⟨hp⟩
    rw [← h, padicValNat.mul (mul_ne_zero (Nat.choose_pos (by omega)).ne' (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),
      padicValNat.mul (Nat.choose_pos (by omega)).ne' (Nat.factorial_ne_zero _)]
    ring
  rw [padicValNat_factorial_eq_sum p (2 * m) B hp hmN,
    padicValNat_factorial_eq_sum p m B hp (by omega)] at hC
  -- split each sum at `v`
  have split : ∀ f : ℕ → ℕ, ∑ j ∈ Ico 1 (B + v), f j =
      ∑ j ∈ Ico 1 (1 + v), f j + ∑ j ∈ Ico 1 B, f (j + v) := fun f => by
    rw [sum_Ico_add' f 1 B v, sum_Ico_consecutive f (by omega) (by omega)]
  rw [split, split]
  -- levels `1 ≤ j ≤ v`
  have hlow : 2 * ∑ j ∈ Ico 1 (1 + v), N / p ^ j =
      ∑ j ∈ Ico 1 (1 + v), (a + 2 * k) / p ^ j + v := by
    rw [mul_sum]
    have : ∀ j ∈ Ico 1 (1 + v), 2 * (N / p ^ j) = (a + 2 * k) / p ^ j + 1 := by
      intro j hj
      have hj := mem_Ico.mp hj
      have hpj : p ≤ p ^ j := Nat.le_self_pow (by omega) p
      have hNj : N = p ^ j * (p ^ (v - j) * m) + i := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]; exact hx
      obtain ⟨h1, h2⟩ := low_level a i (p ^ j) (p ^ (v - j) * m) N (by omega) hi
        (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by omega))) hNj
      rw [h1, e2, h2]
    rw [sum_congr rfl this, sum_add_distrib, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    congr 1; omega
  -- levels `j > v`
  obtain ⟨hv1, hv2⟩ := low_level a i (p ^ v) m N (by omega) hi hm1 hx
  have hhigh1 : ∑ j ∈ Ico 1 B, N / p ^ (j + v) = ∑ j ∈ Ico 1 B, m / p ^ j :=
    sum_congr rfl fun j _ => by rw [pow_add, mul_comm (p ^ j), ← Nat.div_div_eq_div_mul, hv1]
  have hhigh2 : ∑ j ∈ Ico 1 B, (a + 2 * k) / p ^ (j + v) = ∑ j ∈ Ico 1 B, 2 * m / p ^ j := by
    refine sum_congr rfl fun j hj => ?_
    have hj := (mem_Ico.mp hj).1
    rw [pow_add, mul_comm (p ^ j), ← Nat.div_div_eq_div_mul, e2,
      show (2 * N - a) / p ^ v = 2 * m - 1 by omega]
    refine pred_div_of_mod_ne_zero _ _ fun h0 => ?_
    have hd : p ∣ 2 * m :=
      dvd_trans (dvd_pow_self p (by omega)) (Nat.dvd_of_mod_eq_zero h0)
    rcases (Nat.Prime.dvd_mul hp).mp hd with h2 | h2
    · exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
    · exact hm h2
  rw [hhigh1, hhigh2, mul_add, hlow]
  omega

/-- **Governor condition, carries form.** For an odd prime `p > a` dividing a governor
`x = a + k - i` (`i < ⌈a/2⌉`), Legendre's inequality at `p` holds iff `v_p(x)` is at most the
number of carries when `m = x / p^{v_p(x)}` is added to itself in base `p`. -/
theorem cond_iff_carries (a k p i : ℕ) (hp : p.Prime) (hp2 : 2 < p) (hpa : a < p)
    (hi : i < (a + 1) / 2) (hd : p ∣ a + k - i) :
    2 * padicValNat p (a + k).factorial ≤
        padicValNat p a.factorial + padicValNat p (a + 2 * k).factorial ↔
      padicValNat p (a + k - i) ≤
        #{j ∈ Ico 1 (2 * (a + k) + 1) | p ^ j ≤
          (a + k - i) / p ^ padicValNat p (a + k - i) % p ^ j +
          (a + k - i) / p ^ padicValNat p (a + k - i) % p ^ j} := by
  have : Fact p.Prime := ⟨hp⟩
  set x := a + k - i with hxdef
  have hx0 : x ≠ 0 := by omega
  have hfx := Nat.factorization_def x hp
  have hxe : p ^ padicValNat p x * (x / p ^ padicValNat p x) = x := by
    have := Nat.ordProj_mul_ordCompl_eq_self x p
    rwa [hfx] at this
  have hnd : ¬ p ∣ x / p ^ padicValNat p x := by
    have := Nat.not_dvd_ordCompl hp hx0
    rwa [hfx] at this
  set m := x / p ^ padicValNat p x
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => hnd (h0 ▸ dvd_zero p)
  rw [cond_iff_of_governor a k p i (padicValNat p x) m hp hp2 hpa (by omega)
    (one_le_padicValNat_of_dvd hx0 hd) hnd (by rw [hxe]; omega),
    padicValNat_choose (by omega) (b := 2 * (a + k) + 1)]
  · simp only [show 2 * m - m = m by omega]
  · have hle : 2 * m ≤ 2 * x := by
      have : m ≤ p ^ padicValNat p x * m := Nat.le_mul_of_pos_left m (by positivity)
      omega
    exact lt_of_le_of_lt (Nat.log_le_self p _) (by omega)

/-- **The shift `(n, k+1) → (n+1, k)`.** For odd `a` (so `n = a + 1` is even), the pairs
`(n, k+1)` and `(n+1, k)` have the same `N = a + k + 1` and the same governors, and at every
prime `p > n` the condition reads the same for both (`cond_iff_carries` does not involve `a`).
So a witness for `n` passes to `n + 1`, one shorter, unless a prime `p ≤ n` breaks it. The
shift, its refutation as an unconditional rule by `(4, 987) → (5, 986)` (which fails at `p = 3`)
and this "only small primes" statement are from Patrick White's post on Erdős Problem a Day,
"Erdős #389: Shift conjecture refuted by a counterexample" (2026-07-24,
https://erdosproblemaday.com/day/389-shift-lemma-refuted), which calls the statement a theorem
and reports it checked on the 13 known even minimal witnesses; its proof is in a linked
ChatGPT write-up we did not read. -/
theorem good_shift (a k : ℕ) (ha : a % 2 = 1) (h : Good (a + 1) (k + 1))
    (hsmall : ∀ p, p.Prime → p ≤ a + 1 →
      2 * padicValNat p (a + 1 + k).factorial ≤
        padicValNat p (a + 1).factorial + padicValNat p (a + 1 + 2 * k).factorial) :
    Good (a + 1 + 1) k := by
  rw [good_iff_governors]
  rintro p hp ⟨i, hi, hd⟩
  by_cases hpa : p ≤ a + 1
  · exact hsmall p hp hpa
  have hi' : i < (a + 1) / 2 := by omega
  have hd' : p ∣ a + (k + 1) - i := by rwa [show a + (k + 1) - i = a + 1 + k - i by omega]
  have h0 := (good_iff_governors a (k + 1)).mp h p hp ⟨i, hi', hd'⟩
  rw [cond_iff_carries a (k + 1) p i hp (by omega) (by omega) hi' hd'] at h0
  rw [cond_iff_carries (a + 1) k p i hp (by omega) (by omega) hi hd]
  simpa only [show a + (k + 1) = a + 1 + k by omega] using h0

/-! ## A checkable certificate -/

/-- `legC p f x = ∑_{i<f} ⌊x / p^(i+1)⌋` (Legendre's sum, cut off after `f` terms). -/
def legC (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, x => if x = 0 then 0 else x / p + legC p f (x / p)

theorem legC_eq (p : ℕ) : ∀ f x, legC p f x = ∑ i ∈ range f, x / p ^ (i + 1) := by
  intro f
  induction f with
  | zero => intro x; simp [legC]
  | succ f ih =>
    intro x
    rw [sum_range_succ']
    by_cases hx : x = 0
    · subst hx; simp [legC]
    · simp only [legC, if_neg hx]
      rw [ih, add_comm (x / p)]
      congr 1
      · exact sum_congr rfl fun i _ => by rw [Nat.div_div_eq_div_mul, ← pow_succ']
      · simp

theorem legC_self (p x : ℕ) (hp : p.Prime) : legC p x x = padicValNat p x.factorial := by
  rw [padicValNat_factorial_eq_sum p x (x + 1) hp (by omega), legC_eq,
    sum_Ico_eq_sum_range]
  exact sum_congr (by simp) fun i _ => by rw [Nat.add_comm 1 i]

/-- Legendre's inequality at `p` for `n = a + 1` and `k`, as a computation. -/
def condB (a k p : ℕ) : Bool :=
  decide (2 * legC p (a + k) (a + k) ≤ legC p a a + legC p (a + 2 * k) (a + 2 * k))

/-- Trial division: no divisor `m` of `p` with `d ≤ m` and `m² ≤ p` (`false` if the fuel
runs out first). -/
def trialB (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if p < d * d then true else (p % d != 0) && trialB p f (d + 1)

theorem trialB_sound (p : ℕ) :
    ∀ f d, trialB p f d = true → ∀ m, d ≤ m → m * m ≤ p → p % m ≠ 0 := by
  intro f
  induction f with
  | zero => intro d h; simp [trialB] at h
  | succ f ih =>
    intro d h m hdm hm
    simp only [trialB] at h
    split_ifs at h with hlt
    · exact absurd (Nat.mul_le_mul hdm hdm) (by omega)
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hdm with rfl | hlt'
      · exact h.1
      · exact ih (d + 1) h.2 m hlt' hm

/-- A primality test by trial division up to `√p`. -/
def primeB (p : ℕ) : Bool := decide (2 ≤ p) && trialB p p 2

theorem primeB_sound (p : ℕ) (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hm := Nat.minFac_sq_le_self (by omega) hnp
  have h2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  exact trialB_sound p p 2 h.2 _ h2 (by simpa [sq] using hm)
    (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

/-- One governor `a + k - i`, with its factorization `fs` (pairs `(prime, exponent)`). -/
def govOK (a k i : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  (fs.map fun pe => pe.1 ^ pe.2).prod == a + k - i &&
    fs.all fun pe => primeB pe.1 && condB a k pe.1

/-- The certificate for `n = a + 1` and `k`: one factorization per governor
`a + k - i`, `i < ⌈a/2⌉`. -/
def certOK (a k : ℕ) (cert : List (List (ℕ × ℕ))) : Bool :=
  (List.range ((a + 1) / 2)).all fun i => govOK a k i (cert.getD i [])

theorem good_of_certOK (a k : ℕ) (cert : List (List (ℕ × ℕ)))
    (h : certOK a k cert = true) : Good (a + 1) k := by
  rw [good_iff_governors]
  rintro p hp ⟨i, hi, hd⟩
  have hg := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [govOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hg
  obtain ⟨hprod, hall⟩ := hg
  rw [← hprod] at hd
  obtain ⟨x, hx, hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  obtain ⟨⟨q, e⟩, hqe, rfl⟩ := List.mem_map.mp hx
  have hqe' := hall _ hqe
  have hq := primeB_sound q hqe'.1
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpx)
  subst hpq
  have hc := hqe'.2
  simp only [condB, decide_eq_true_eq, legC_self _ _ hp] at hc
  exact hc

end Erdos389

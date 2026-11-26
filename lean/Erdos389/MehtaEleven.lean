import Mathlib

/-!
# Erdős problem #389, minimal k for n = 11

`45143` is the least `k ≥ 1` with `n (n+1) ⋯ (n+k-1) ∣ (n+k) ⋯ (n+2k-1)` for `n = 11`
(OEIS A375071, term a(n-1)). The statement was written by us in the shape of
formal-conjectures' `erdos_389.variants.mehta_four`, changing only `n` and `K`; it is not
in formal-conjectures. `Erdos389.Table` checks that it is exactly `LeastK n K`
(`Erdos389/Defs.lean`).

Proof written by Claude Opus 5.5 in the propose–check harness of this repository
(run `20261126-091303-erdos389-hard`, attempt 1) and accepted by its checker; helpers are
kept in their own namespace so all cases can be imported together.
-/

namespace Erdos389.Aux11

def vp389 (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, m => if m ≠ 0 ∧ m % p = 0 then vp389 p f (m / p) + 1 else 0

theorem vp389_eq (p : ℕ) (hp : p.Prime) :
    ∀ f m, m ≠ 0 → m ≤ f → vp389 p f m = m.factorization p
  | 0, m, hm, hf => absurd (by omega : m = 0) hm
  | f+1, m, hm, hf => by
    simp only [vp389]
    split_ifs with h
    · obtain ⟨_, h2⟩ := h
      obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h2
      have hq : q ≠ 0 := by rintro rfl; simp at hm
      have h2q : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp.two_le
      have h3 := le_trans h2q hf
      rw [Nat.mul_div_cancel_left q hp.pos, vp389_eq p hp f q hq (by omega),
        Nat.factorization_mul hp.ne_zero hq, Finsupp.add_apply, hp.factorization_self]
      omega
    · have hnd : ¬ p ∣ m := fun hd => h ⟨hm, Nat.mod_eq_zero_of_dvd hd⟩
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]

def sv389 (p s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sv389 p s k + vp389 p (s+k) (s+k)

def svAux389 (p s : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k+1, acc => svAux389 p s k (acc + vp389 p (s+k) (s+k))

theorem svAux389_eq (p s : ℕ) : ∀ k acc, svAux389 p s k acc = acc + sv389 p s k
  | 0, acc => by simp [svAux389, sv389]
  | k+1, acc => by
    simp only [svAux389, sv389]
    rw [svAux389_eq p s k]
    omega

theorem sv389_eq (p s : ℕ) (hp : p.Prime) (hs : 1 ≤ s) :
    ∀ k, sv389 p s k = (∏ i ∈ Finset.range k, (s + i)).factorization p
  | 0 => by simp [sv389]
  | k+1 => by
    have h1 : (∏ i ∈ Finset.range k, (s + i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => by omega)
    simp only [sv389]
    rw [sv389_eq p s hp hs k, Finset.prod_range_succ,
      Nat.factorization_mul h1 (by omega), Finsupp.add_apply,
      vp389_eq p hp _ _ (by omega) le_rfl]

def leg389 (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, m => if m = 0 then 0 else m / p + leg389 p f (m / p)

def noDiv389 (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, i => if p < i * i then true else if p % i = 0 then false else noDiv389 p f (i+1)

def findW389 (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, p =>
    if 2 ≤ p ∧ noDiv389 p p 2 = true ∧
        leg389 p 64 (10 + 2 * k) - leg389 p 64 (10 + k) < leg389 p 64 (10 + k) - leg389 p 64 10
    then p else findW389 k f (p + 1)

def check389 : Bool :=
  (List.range 45143).all fun k =>
    k == 0 || (decide (Nat.Prime (findW389 k (10 + 2 * k) 2)) &&
      decide (svAux389 (findW389 k (10 + 2 * k) 2) (11 + k) k 0
        < svAux389 (findW389 k (10 + 2 * k) 2) 11 k 0))

end Erdos389.Aux11

namespace Erdos389

open Erdos389.Aux11 in
/-- The minimal $k$ for $n = 11$ is $45143$. -/
theorem erdos_389.variants.mehta_eleven :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (11 + i) ∣ ∏ i ∈ Finset.range k, (11 + k + i) }
      45143 := by
  have hc : check389 = true := by native_decide
  constructor
  · rw [Set.mem_setOf_eq]
    exact ⟨by norm_num, by native_decide⟩
  · intro k hk
    rw [Set.mem_setOf_eq] at hk
    obtain ⟨hk1, hdiv⟩ := hk
    by_contra hlt
    push_neg at hlt
    unfold check389 at hc
    rw [List.all_eq_true] at hc
    have := hc k (List.mem_range.2 hlt)
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with h0 | ⟨hp, hlt2⟩
    · omega
    · generalize findW389 k (10 + 2 * k) 2 = p at hp hlt2
      rw [svAux389_eq, svAux389_eq, sv389_eq p 11 hp (by norm_num) k,
        sv389_eq p (11 + k) hp (by omega) k] at hlt2
      have hA : (∏ i ∈ Finset.range k, (11 + i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i _ => by omega)
      have hB : (∏ i ∈ Finset.range k, (11 + k + i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i _ => by omega)
      have h1 := (hp.pow_dvd_iff_le_factorization hA).2 le_rfl
      have h2 := (hp.pow_dvd_iff_le_factorization hB).1 (dvd_trans h1 hdiv)
      omega

end Erdos389

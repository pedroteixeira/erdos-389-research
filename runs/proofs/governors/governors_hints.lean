-- @theorem: erdos_389.governor_criterion
-- @source: new — the "governor" criterion behind the sieves for OEIS A375071 (n = a + 1, N = a + k); proved by hand in lean/Erdos389/Governors.lean (good_iff_governors), not shown to the model
-- @timeout: 600
-- @hints: The products are (a+k)!/a! and (a+2k)!/(a+k)!, so the divisibility is (a+k)! * (a+k)! ∣ a! * (a+2k)!; compare prime by prime (Nat.factorization_prime_le_iff_dvd, Nat.factorization_def) and use Legendre (padicValNat_factorial, one bound b for all three sums). Forward direction is immediate. Backward: for a prime dividing no governor compare the Legendre sums term by term, q = p^j with j ≥ 1: 2 * (N / q) ≤ (2N - a) / q holds unless 2 * (N % q) < a, and then i = N % q < ⌈a/2⌉ and q ∣ N - i (Nat.dvd_sub_mod), so p divides a governor.
import Mathlib

namespace Erdos389

/-- With `n = a + 1` and `N = a + k`: `n (n+1) ⋯ (n+k-1) ∣ (n+k) ⋯ (n+2k-1)` iff Legendre's
inequality `2 v_p(N!) ≤ v_p(a!) + v_p((2N-a)!)` holds at every prime `p` dividing one of the
"governors" `N, N-1, …, N-⌈a/2⌉+1`. -/
theorem __mathlean_ref (a k : ℕ) :
    (∏ i ∈ Finset.range k, (a + 1 + i) ∣ ∏ i ∈ Finset.range k, (a + 1 + k + i)) ↔
      ∀ p, p.Prime → (∃ i < (a + 1) / 2, p ∣ a + k - i) →
        2 * padicValNat p (a + k).factorial ≤
          padicValNat p a.factorial + padicValNat p (a + 2 * k).factorial := by sorry

section MathLeanHelpers

end MathLeanHelpers

theorem erdos_389.governor_criterion (a k : ℕ) :
    (∏ i ∈ Finset.range k, (a + 1 + i) ∣ ∏ i ∈ Finset.range k, (a + 1 + k + i)) ↔
      ∀ p, p.Prime → (∃ i < (a + 1) / 2, p ∣ a + k - i) →
        2 * padicValNat p (a + k).factorial ≤
          padicValNat p a.factorial + padicValNat p (a + 2 * k).factorial := by
  have key : ∀ x k : ℕ, x.factorial * ∏ i ∈ Finset.range k, (x + 1 + i) = (x + k).factorial := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih, show x + (k+1) = (x+k) + 1 by ring,
        Nat.factorial_succ]
      ring
  have h1 := key a k
  have h2 : (a + k).factorial * ∏ i ∈ Finset.range k, (a + 1 + k + i)
      = (a + 2 * k).factorial := by
    have := key (a + k) k
    rw [show a + k + k = a + 2 * k by ring] at this
    rw [← this]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    ring
  have hdiv : (∏ i ∈ Finset.range k, (a + 1 + i) ∣ ∏ i ∈ Finset.range k, (a + 1 + k + i)) ↔
      (a + k).factorial * (a + k).factorial ∣ a.factorial * (a + 2 * k).factorial := by
    have hne : a.factorial * (a + k).factorial ≠ 0 :=
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
    rw [← mul_dvd_mul_iff_left hne]
    have e1 : a.factorial * (a + k).factorial * ∏ i ∈ Finset.range k, (a + 1 + i)
        = (a + k).factorial * (a + k).factorial := by
      rw [← h1]; ring
    have e2 : a.factorial * (a + k).factorial * ∏ i ∈ Finset.range k, (a + 1 + k + i)
        = a.factorial * (a + 2 * k).factorial := by
      rw [← h2]; ring
    rw [e1, e2]
  have hval : ∀ X Y : ℕ, X ≠ 0 → Y ≠ 0 →
      (X ∣ Y ↔ ∀ p, p.Prime → padicValNat p X ≤ padicValNat p Y) := by
    intro X Y hX hY
    rw [← Nat.factorization_prime_le_iff_dvd hX hY]
    constructor
    · intro h p hp
      rw [← Nat.factorization_def X hp, ← Nat.factorization_def Y hp]
      exact h p hp
    · intro h p hp
      rw [Nat.factorization_def X hp, Nat.factorization_def Y hp]
      exact h p hp
  have hv : ∀ p, p.Prime →
      (padicValNat p ((a + k).factorial * (a + k).factorial)
          ≤ padicValNat p (a.factorial * (a + 2 * k).factorial) ↔
        2 * padicValNat p (a + k).factorial ≤
          padicValNat p a.factorial + padicValNat p (a + 2 * k).factorial) := by
    intro p hp
    haveI := Fact.mk hp
    rw [padicValNat.mul (Nat.factorial_pos _).ne' (Nat.factorial_pos _).ne',
      padicValNat.mul (Nat.factorial_pos _).ne' (Nat.factorial_pos _).ne']
    constructor <;> intro h <;> omega
  rw [hdiv, hval ((a + k).factorial * (a + k).factorial) (a.factorial * (a + 2 * k).factorial)
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne']
  constructor
  · intro h p hp _
    exact (hv p hp).1 (h p hp)
  · intro h p hp
    rw [hv p hp]
    by_cases hg : ∃ i < (a + 1) / 2, p ∣ a + k - i
    · exact h p hp hg
    · push_neg at hg
      haveI := Fact.mk hp
      have hb : ∀ n ≤ a + 2 * k, Nat.log p n < Nat.log p (a + 2 * k) + 1 := by
        intro n hn
        have := Nat.log_mono_right (b := p) hn
        omega
      rw [padicValNat_factorial (hb (a + k) (by omega)), padicValNat_factorial (hb a (by omega)),
        padicValNat_factorial (hb (a + 2 * k) le_rfl)]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hq : 0 < p ^ j := pow_pos hp.pos j
      have hpq : p ∣ p ^ j := dvd_pow_self p (by omega)
      have hdm := Nat.div_add_mod (a + k) (p ^ j)
      by_cases hr : a ≤ 2 * ((a + k) % p ^ j)
      · have h2t : 2 * ((a + k) / p ^ j) ≤ (a + 2 * k) / p ^ j := by
          rw [Nat.le_div_iff_mul_le hq]
          have e : 2 * ((a + k) / p ^ j) * p ^ j = 2 * (p ^ j * ((a + k) / p ^ j)) := by ring
          rw [e]; omega
        have h0 := Nat.zero_le (a / p ^ j)
        omega
      · exfalso
        apply hg ((a + k) % p ^ j) (by omega)
        exact dvd_trans hpq (Nat.dvd_sub_mod (a + k))

example : type_of% @__mathlean_ref := @erdos_389.governor_criterion

-- Every global name is root-qualified: model helpers live in the task's namespace and
-- could otherwise shadow, e.g., `collectAxioms` with a stub (codex review).
def _root_.mathleanFinalCheck (id : _root_.Lean.Syntax.Ident) (nonce : _root_.String) :
    _root_.Lean.Elab.Command.CommandElabM _root_.Unit := do
  let n ← _root_.Lean.Elab.Command.liftCoreM <|
    _root_.Lean.Elab.realizeGlobalConstNoOverloadWithInfo id
  let env ← _root_.Lean.MonadEnv.getEnv
  let axs ← _root_.Lean.collectAxioms n
  for ax in axs do
    unless (_root_.Lean.Name.toString ax |>.splitOn "._native.").length > 1 do continue
    let some info := _root_.Lean.Environment.find? env ax
      | _root_.Lean.throwError m!"mathlean: unknown axiom {ax}"
    let some (_, lhs, rhs) := _root_.Lean.Expr.eq? (_root_.Lean.ConstantInfo.type info)
      | _root_.Lean.throwError m!"mathlean: native axiom {ax} is not `b = true`"
    unless _root_.Lean.Expr.isConstOf rhs ``_root_.Bool.true do
      _root_.Lean.throwError m!"mathlean: native axiom {ax} is not `b = true`"
    let v ← _root_.Lean.Elab.Command.liftTermElabM <|
      unsafe _root_.Lean.Meta.evalExpr _root_.Bool (_root_.Lean.mkConst ``_root_.Bool) lhs
    unless v do _root_.Lean.throwError m!"mathlean: native axiom {ax} evaluates to false"
  _root_.IO.println s!"MATHLEAN-{nonce} {n} axioms: {axs.toList}"

run_cmd _root_.mathleanFinalCheck (_root_.Lean.mkIdent `erdos_389.governor_criterion) "ad12d0c45cd047ceab1f785df85eb0d2"

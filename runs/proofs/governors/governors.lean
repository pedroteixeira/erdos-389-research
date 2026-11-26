-- @theorem: erdos_389.governor_criterion
-- @source: new — the "governor" criterion behind the sieves for OEIS A375071 (n = a + 1, N = a + k); proved by hand in lean/Erdos389/Governors.lean (good_iff_governors), not shown to the model
-- @timeout: 600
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
lemma erdos389_prod_mul_fact (a k : ℕ) :
    a.factorial * ∏ i ∈ Finset.range k, (a + 1 + i) = (a + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show a + (k + 1) = (a + k) + 1 by omega,
      Nat.factorial_succ]
    ring

lemma erdos389_legendre_big (p n b : ℕ) (hp : p.Prime) (hb : n < b) :
    padicValNat p n.factorial = ∑ i ∈ Finset.Ico 1 b, n / p ^ i := by
  haveI := Fact.mk hp
  apply padicValNat_factorial
  exact lt_of_le_of_lt (Nat.log_le_self p n) hb

lemma erdos389_gov_free (a k p : ℕ) (hp : p.Prime)
    (hg : ¬ ∃ i < (a + 1) / 2, p ∣ a + k - i) :
    2 * padicValNat p (a + k).factorial ≤
      padicValNat p a.factorial + padicValNat p (a + 2 * k).factorial := by
  rw [erdos389_legendre_big p (a + k) (a + 2 * k + 1) hp (by omega),
    erdos389_legendre_big p a (a + 2 * k + 1) hp (by omega),
    erdos389_legendre_big p (a + 2 * k) (a + 2 * k + 1) hp (by omega)]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
  have hq : 0 < p ^ i := pow_pos hp.pos i
  have hr : (a + 1) / 2 ≤ (a + k) % p ^ i := by
    by_contra hlt
    push_neg at hlt
    apply hg
    refine ⟨(a + k) % p ^ i, hlt, ?_⟩
    exact (dvd_pow_self p (by omega)).trans (Nat.dvd_sub_mod (a + k))
  have hdm := Nat.div_add_mod (a + k) (p ^ i)
  have hm : a ≤ 2 * ((a + 1) / 2) := by omega
  have h3 : 2 * ((a + k) / p ^ i) ≤ (a + 2 * k) / p ^ i := by
    rw [Nat.le_div_iff_mul_le hq,
      show 2 * ((a + k) / p ^ i) * p ^ i = 2 * (p ^ i * ((a + k) / p ^ i)) by ring]
    first
    | (generalize p ^ i * ((a + k) / p ^ i) = s at hdm ⊢
       generalize (a + k) % p ^ i = r at hdm hr ⊢
       omega)
    | nlinarith
  exact le_trans h3 (Nat.le_add_left _ _)
end MathLeanHelpers

theorem erdos_389.governor_criterion (a k : ℕ) :
    (∏ i ∈ Finset.range k, (a + 1 + i) ∣ ∏ i ∈ Finset.range k, (a + 1 + k + i)) ↔
      ∀ p, p.Prime → (∃ i < (a + 1) / 2, p ∣ a + k - i) →
        2 * padicValNat p (a + k).factorial ≤
          padicValNat p a.factorial + padicValNat p (a + 2 * k).factorial := by
  have h1 := erdos389_prod_mul_fact a k
  have h2 : (a + k).factorial * ∏ i ∈ Finset.range k, (a + 1 + k + i)
      = (a + 2 * k).factorial := by
    have := erdos389_prod_mul_fact (a + k) k
    rw [show a + 2 * k = a + k + k by ring, ← this]
    congr 1
    exact Finset.prod_congr rfl (fun i _ => by ring)
  have key : (∏ i ∈ Finset.range k, (a + 1 + i) ∣ ∏ i ∈ Finset.range k, (a + 1 + k + i)) ↔
      ∀ p, p.Prime → 2 * padicValNat p (a + k).factorial ≤
          padicValNat p a.factorial + padicValNat p (a + 2 * k).factorial := by
    have hc : a.factorial * (a + k).factorial ≠ 0 :=
      mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
    have e1 : a.factorial * (a + k).factorial * ∏ i ∈ Finset.range k, (a + 1 + i)
        = (a + k).factorial * (a + k).factorial := by
      rw [← h1]; ring
    have e2 : a.factorial * (a + k).factorial * ∏ i ∈ Finset.range k, (a + 1 + k + i)
        = a.factorial * (a + 2 * k).factorial := by
      rw [← h2]; ring
    rw [← mul_dvd_mul_iff_left hc, e1, e2]
    rw [← Nat.factorization_prime_le_iff_dvd
      (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))]
    apply forall_congr'
    intro p
    apply imp_congr_right
    intro hp
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_def _ hp]
    rw [two_mul (padicValNat p (a + k).factorial)]
  rw [key]
  constructor
  · intro h p hp _
    exact h p hp
  · intro h p hp
    by_cases hg : ∃ i < (a + 1) / 2, p ∣ a + k - i
    · exact h p hp hg
    · exact erdos389_gov_free a k p hp hg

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

run_cmd _root_.mathleanFinalCheck (_root_.Lean.mkIdent `erdos_389.governor_criterion) "c749d0c2fcc44e1da2de6a97f79dd073"

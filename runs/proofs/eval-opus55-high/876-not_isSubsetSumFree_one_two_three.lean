-- @theorem: not_isSubsetSumFree_one_two_three
-- @source: formal-conjectures FormalConjectures/ErdosProblems/876.lean
-- @category: test
-- @proof_lines: 5
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Erdős Problem 876

*References:*
- [erdosproblems.com/876](https://www.erdosproblems.com/876)
- [Er62c] Erdős, P., *Some remarks on number theory. III* (in Hungarian). Mat. Lapok 13 (1962),
  28-38. [PDF](https://www.renyi.hu/~p_erdos/1962-22.pdf)
- [Er75b] Erdős, P., *Problems and results in combinatorial number theory*. Journées Arithmétiques
  de Bordeaux (Conf., Univ. Bordeaux, 1974), Astérisque 24-25 (1975), 295-310.
  [PDF](https://www.renyi.hu/~p_erdos/1975-30.pdf)
- [Er77c] Erdős, P., *Problems and results on combinatorial number theory. III*. Number theory day
  (Proc. Conf., Rockefeller Univ., New York, 1976), Lecture Notes in Math. 626 (1977), 43-72.
  [PDF](https://www.renyi.hu/~p_erdos/1977-27.pdf)
- [Er98] Erdős, P., *Some of my new and almost new problems and results in combinatorial number
  theory*. Number theory (Eger, 1996) (1998), 169-180.
- [DEM99] Deshouillers, J.-M., Erdős, P. and Melfi, G., *On a question about sum-free sequences*.
  Discrete Math. 200 (1999), 49-54.
- [LeOS77] Levine, E. and O'Sullivan, J., *An upper estimate for the reciprocal sum of a sum-free
  sequence*. Acta Arith. 34 (1977), 9-24.
- [Ab87] Abbott, H. L., *On sum-free sequences*. Acta Arith. 48 (1987), 93-96.

See also [erdosproblems.com/790](https://www.erdosproblems.com/790).
-/

@[expose] public section

open Filter

namespace Erdos876

/-- `A` is *sum-free* in the sense of Erdős: its elements are positive and no element is a sum of
distinct smaller elements of `A`. The condition `0 < a` fits $A\subset\mathbb{N}$ with
$\mathbb{N}=\{1,2,\ldots\}$ and makes the empty sum $0$ harmless. A single smaller element cannot
equal `a`, so only sums of $r\geq 2$ elements matter. This differs from the usual `IsSumFree`:
sums of any number of distinct smaller elements are forbidden, but $a=b+b$ is allowed. -/
def IsSubsetSumFree (A : Set ℕ) : Prop :=
  ∀ a ∈ A, 0 < a ∧ a ∉ subsetSums (A ∩ Set.Iio a)

/-- For an infinite set `A = {a₁ < a₂ < ⋯}`, `Nat.nth (· ∈ A) k` is $a_{k+1}$, because the
enumeration starts at index `0`. Hence `gap A n` is $a_{n+1}-a_n$ for $n\geq 1$. The value at
`n = 0` is junk and is never used, since the statements below only concern large `n`. -/
noncomputable def gap (A : Set ℕ) (n : ℕ) : ℕ :=
  Nat.nth (· ∈ A) n - Nat.nth (· ∈ A) (n - 1)

/-- `maxRecipSum` is the supremum of $\sum_{a\in A}1/a$ over infinite sum-free sets `A`. Only
convergent sums are taken (`HasSum`), so no junk value occurs. The set of values is nonempty (the
powers of $2$ give $2$) and bounded above by $103$ [Er62c], so `sSup` is the true supremum, which
may or may not be attained. -/
noncomputable def maxRecipSum : ℝ :=
  sSup {s : ℝ | ∃ A : Set ℕ, A.Infinite ∧ IsSubsetSumFree A ∧
    HasSum (fun a : A ↦ (1 : ℝ) / (a : ℕ)) s}

/-- The set `{1, 2, 3}` is not sum-free, since $3=1+2$. -/
@[category test, AMS 11]
theorem __mathlean_ref : ¬ IsSubsetSumFree ({1, 2, 3} : Set ℕ) := by sorry

section MathLeanHelpers

end MathLeanHelpers

theorem not_isSubsetSumFree_one_two_three : ¬ IsSubsetSumFree ({1, 2, 3} : Set ℕ) := by
  intro h
  obtain ⟨-, h3⟩ := h 3 (by simp)
  apply h3
  try unfold subsetSums
  try simp only [Set.mem_setOf_eq]
  refine ⟨({1, 2} : Finset ℕ), ?_, ?_⟩
  all_goals first
    | rfl
    | decide
    | (intro x hx
       simp at hx
       rcases hx with rfl | rfl <;> simp)
    | simp
    | norm_num

example : type_of% @__mathlean_ref := @not_isSubsetSumFree_one_two_three

#print axioms not_isSubsetSumFree_one_two_three

-- @theorem: maximal_sidon_contains_zero
-- @source: formal-conjectures FormalConjectures/ErdosProblems/42.lean
-- @category: textbook
-- @proof_lines: 16
/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 42: Maximal Sidon Sets and Disjoint Difference Sets

*Reference:* [erdosproblems.com/42](https://www.erdosproblems.com/42)

This problem asks whether maximal Sidon sets can coexist with other Sidon sets that have
disjoint difference sets (apart from 0).
-/

@[expose] public section

open Function Set Filter
open scoped Pointwise

namespace Erdos42

set_option linter.style.formal_proof_palomar false in
/--
**Erdős Problem 42**: Let M ≥ 1 and N be sufficiently large in terms of M. Is it true that for every
maximal Sidon set `A ⊆ {1,…,N}` there is another Sidon set `B ⊆ {1,…,N}` of size M such that
`(A - A) ∩ (B - B) = {0}`?

This was proved for all $M$ by GPT 5.5 Pro (prompted by Sandhu), see discussion thread for more details.
-/
@[category research solved, question, AMS 5 11, formal_proof using lean4 at "https://github.com/Shashi456/erdos-formalizations/blob/main/Erdos/P42/CompactCayley/Proof.lean"]
theorem erdos_42 :
    ∀ M ≥ 1, ∀ᶠ N in atTop, ∀ (A : Set ℕ) (_ : IsMaximalSidonSetIn A N),
    ∃ᵉ (B : Set ℕ), B ⊆ Set.Icc 1 N ∧ IsSidon B ∧ B.ncard = M ∧
    ((A - A) ∩ (B - B)) = {0} := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
A variant asking for explicit bounds on how large N needs to be in terms of M.

This version provides a constructive function f such that for all M ≥ 1 and N ≥ f(M),
every maximal Sidon set A ⊆ {1,…,N} has another Sidon set B ⊆ {1,…,N} of size M with
disjoint difference sets (apart from 0).
-/
@[category research solved, question, AMS 5 11,
  formal_proof using formal_conjectures at "https://github.com/KitaKen1/erdos-42-constructive-variant/blob/1f82c76be43cb56f22e2f7f792e392d5fb3ff78c/lean/Erdos42Constructive.lean"]
theorem erdos_42.variants.constructive :
    ∃ (f : ℕ → ℕ), ∀ (M N : ℕ) (_ : 1 ≤ M) (_ : f M ≤ N),
    ∀ (A : Set ℕ) (_ : IsMaximalSidonSetIn A N), ∃ᵉ (B : Set ℕ),
      B ⊆ Set.Icc 1 N ∧ IsSidon B ∧ B.ncard = M ∧
      ((A - A) ∩ (B - B)) = {0} := by
  sorry


/-  ## Related results and examples -/

/--
The set `{1, 2, 4}` is a maximal Sidon set in `{1, ..., 4}`.
-/
@[category textbook, AMS 5 11]
theorem example_maximal_sidon : IsMaximalSidonSetIn {1, 2, 4} 4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [Set.mem_Icc]
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi₁ hj₁ hi₂ hj₂
    rcases hi₁ with rfl | rfl | rfl <;>
    rcases hj₁ with rfl | rfl | rfl <;>
    rcases hi₂ with rfl | rfl | rfl <;>
    rcases hj₂ with rfl | rfl | rfl <;>
    simp_all
  · intro x hx hxA
    simp only [Set.mem_Icc] at hx; obtain ⟨hx1, hx2⟩ := hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxA
    obtain ⟨hne1, hne2, hne4⟩ := hxA
    have hx3 : x = 3 := (by omega); subst hx3
    intro hbad
    have := hbad 1 (by simp) 2 (by simp) 3 (by simp) 2 (by simp) (by norm_num)
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/--
The difference set of `{1, 2, 4}` is `{0, 1, 2, 3}`.
-/
@[category textbook, AMS 5 11]
theorem example_difference_set : ({1, 2, 4} : Set ℕ) - {1, 2, 4} = {0, 1, 2, 3} := by
  ext x
  simp only [Set.mem_sub, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, by decide, 1, by decide, by decide⟩
    · exact ⟨2, by decide, 1, by decide, by decide⟩
    · exact ⟨4, by decide, 2, by decide, by decide⟩
    · exact ⟨4, by decide, 1, by decide, by decide⟩

/--
For any maximal Sidon set, the difference set contains 0.
-/
@[category textbook, AMS 5 11]
theorem __mathlean_ref (A : Set ℕ) (N : ℕ) (hN : 1 ≤ N)
    (hA : IsMaximalSidonSetIn A N) : 0 ∈ A - A := by sorry

section MathLeanHelpers

end MathLeanHelpers

theorem maximal_sidon_contains_zero (A : Set ℕ) (N : ℕ) (hN : 1 ≤ N)
    (hA : IsMaximalSidonSetIn A N) : 0 ∈ A - A := by
  by_contra h
  have hA0 : A = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    exact h ⟨x, hx, x, hx, by simp⟩
  rcases hA with ⟨_, _, hmax⟩
  subst hA0
  apply hmax (x := 1) ⟨le_refl 1, hN⟩ (by simp)
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ _
  first
  | (simp only [Set.empty_union, Set.mem_singleton_iff] at hi₁ hj₁ hi₂ hj₂
     subst hi₁ hj₁ hi₂ hj₂
     simp)
  | simp_all

example : type_of% @__mathlean_ref := @maximal_sidon_contains_zero

#print axioms maximal_sidon_contains_zero

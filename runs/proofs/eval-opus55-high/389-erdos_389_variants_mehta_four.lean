-- @theorem: erdos_389.variants.mehta_four
-- @source: formal-conjectures FormalConjectures/ErdosProblems/389.lean
-- @category: textbook
-- @proof_lines: 4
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
# Erdős Problem 389

*Reference:* [erdosproblems.com/389](https://www.erdosproblems.com/389)
-/

@[expose] public section

namespace Erdos389

/--
Is it true that for every $n \geq 1$ there is a $k$ such that
$$
  n(n + 1) \cdots (n + k - 1) \mid (n + k) \cdots (n + 2k - 1)?
$$
-/
@[category research open, question, AMS 11]
theorem erdos_389 :
    ∀ n ≥ 1, ∃ k ≥ 1, ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) := by
  sorry

/--
Bhavik Mehta has computed the minimal such $k$ for $1 \leq n \leq 18$.
For example, the minimal $k$ for $n = 4$ is $207$.
-/
@[category textbook, AMS 11]
theorem __mathlean_ref :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (4 + i) ∣ ∏ i ∈ Finset.range k, (4 + k + i) }
      207 := by sorry

section MathLeanHelpers

end MathLeanHelpers

theorem erdos_389.variants.mehta_four :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (4 + i) ∣ ∏ i ∈ Finset.range k, (4 + k + i) }
      207 := by
  have key : ∀ k < 207, 1 ≤ k →
      ¬ (∏ i ∈ Finset.range k, (4 + i) ∣ ∏ i ∈ Finset.range k, (4 + k + i)) := by
    native_decide
  have mem : ∏ i ∈ Finset.range 207, (4 + i) ∣ ∏ i ∈ Finset.range 207, (4 + 207 + i) := by
    native_decide
  constructor
  · simp only [Set.mem_setOf_eq]
    exact ⟨by norm_num, mem⟩
  · intro k hk
    simp only [Set.mem_setOf_eq] at hk
    obtain ⟨hk1, hd⟩ := hk
    by_contra h
    push_neg at h
    exact key k h hk1 hd

example : type_of% @__mathlean_ref := @erdos_389.variants.mehta_four

#print axioms erdos_389.variants.mehta_four

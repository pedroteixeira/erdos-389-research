theorem not_isSubsetSumFree_one_two_three : ¬ IsSubsetSumFree ({1, 2, 3} : Set ℕ) := by
  intro h
  refine (h 3 (by simp)).2 ⟨{1, 2}, ?_, by decide⟩
  intro x hx
  simp at hx
  rcases hx with rfl | rfl <;> simp

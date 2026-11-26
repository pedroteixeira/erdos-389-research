theorem erdos_231.variants.two_pow_small (k : ℕ) (hk : k = 2 ∨ k = 3) (S : List (Fin k))
    (hS : S.length = 2 ^ k) : ContainsAbelianSquare S := by
  have key : ∀ {α : Type} (S : List α) {n : ℕ}, S.length = n → ∃ f : Fin n → α, S = List.ofFn f :=
    fun S n h => by subst h; exact ⟨S.get, (List.ofFn_get S).symm⟩
  rcases hk with rfl | rfl
  · obtain ⟨f, rfl⟩ := key S hS
    exact containsAbelianSquare_of_length_four f
  · obtain ⟨f, rfl⟩ := key S hS
    exact containsAbelianSquare_of_length_eight f

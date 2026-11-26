theorem maximal_sidon_contains_zero (A : Set ℕ) (N : ℕ) (hN : 1 ≤ N)
    (hA : IsMaximalSidonSetIn A N) : 0 ∈ A - A := by
  obtain ⟨hAsub, hAsidon, hAmax⟩ := hA
  have hne : A.Nonempty
  · by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hAmax (Set.mem_Icc.mpr ⟨le_refl 1, hN⟩)
      (by rw [hemp]; exact id) (by
        rw [hemp, Set.empty_union]
        exact fun _ hi _ hj _ hk _ hl _ => by
          simp only [Set.mem_singleton_iff] at hi hj hk hl
          subst hi
          subst hj
          subst hk
          subst hl
          exact Or.inl ⟨rfl, rfl⟩)
  obtain ⟨a, ha⟩ := hne
  have := Set.sub_mem_sub ha ha
  rwa [Nat.sub_self] at this

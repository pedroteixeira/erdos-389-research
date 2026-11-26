theorem forcingThreshold_eq_one_of_lt {n t : ℕ} (h : n < t) :
    forcingThreshold n t = 1 := by
  classical
  have hempty : (Finset.univ : Finset (Fin n)).powersetCard t = ∅ :=
    Finset.powersetCard_eq_empty.2 (by simpa using h)
  simp [forcingThreshold, Hypergraph.extremalNumber, hempty, Finset.HasRepeatedDisjointUnion]

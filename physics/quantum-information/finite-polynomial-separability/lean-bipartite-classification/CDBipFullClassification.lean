import CDBipConeClassification

namespace CDBipartite

/-- Part I, Section 1, specialized to the entire bipartite finite-dimensional case. The two
one-way assumptions are precisely Theorem 3 of Horodecki–Horodecki–Horodecki in dimensions
2×2 and 2×3, using their Eq. (16) with transposition on the second factor. -/
theorem bipartite_classification (r s : ℕ)
    (hPH22 : LowDimTransposeSufficiency 1) (hPH23 : LowDimTransposeSufficiency 2) :
    (HasTraceOneTests r s ↔ r*s≤2) ∧
    (HasDensityTests r s ↔ r*s≤2) ∧
    (HasInvariantHomogeneousConeTests r s ↔ r*s≤2) := by
  obtain ⟨h₁,h₂⟩ := bipartite_trace_one_classification r s hPH22 hPH23
  exact ⟨h₁,h₂,bipartite_invariant_homogeneous_cone_classification r s hPH22 hPH23⟩

end CDBipartite

import QuantumPascal.Representation
import QuantumPascal.WeightEnumeration
import QuantumPascal.WeightCone

namespace QuantumPascal

/-- Counting monomials of a given weight computes the dimension of the corresponding
weight space in the symmetric power. -/
theorem binomRect_coeff_finrank (a b : ℕ) (d : ℤ) :
    binomRect a b d = (Module.finrank ℚ (Rep.weightSpace b a d) : ℤ) := by
  classical
  let e : Rep.exponents b a d ≃ ↥(Weights.slice b a d) :=
    { toFun := fun m => ⟨Finsupp.equivFunOnFinite m.val, by
        rw [Weights.slice, Finset.mem_filter, Finset.mem_finAntidiagonal]
        exact m.property⟩
      invFun := fun m => ⟨Finsupp.equivFunOnFinite.symm m.val, by
        have h := Finset.mem_filter.mp m.property
        exact ⟨Finset.mem_finAntidiagonal.mp h.1, h.2⟩⟩
      left_inv := fun _ => Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (Finsupp.equivFunOnFinite.apply_symm_apply _) }
  rw [Weights.coeff_eq_card]
  change _ = ((Module.finrank ℚ (MvPolynomial.restrictSupport ℚ (Rep.exponents b a d))) : ℤ)
  rw [Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport ℚ _), Nat.card_congr e]
  simp

theorem binomRect_positive (a b : ℕ) : Positive (binomRect a b) := by
  apply positive_of_weights
  · intro d
    rw [Weights.coeff_eq_card]
    positivity
  · exact binomRect_reflect a b
  · intro d hd
    rw [binomRect_coeff_finrank, binomRect_coeff_finrank]
    exact_mod_cast Rep.weightSpace_mono b a d hd

theorem qbinom_positive (n k : ℤ) : Positive (qbinom n k) := by
  unfold qbinom
  split
  · exact binomRect_positive _ _
  · exact positive_zero

end QuantumPascal

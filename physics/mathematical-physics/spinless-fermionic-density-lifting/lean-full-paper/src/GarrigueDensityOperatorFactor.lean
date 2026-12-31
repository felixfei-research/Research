import GarrigueDensityOperatorTrace

noncomputable section
open scoped InnerProductSpace ENNReal
namespace GarrigueFull
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} 

theorem selfAdjoint_factor_diagonal (A : H →L[ℂ] H)
    (hA : A.adjoint = A) (v : H) :
    Complex.re ⟪v, A (A v)⟫_ℂ = ‖A v‖ ^ 2 := by
  have h := ContinuousLinearMap.adjoint_inner_right A v (A v)
  rw [hA] at h
  rw [h, inner_self_eq_norm_sq_to_K]
  simp [pow_two, Complex.mul_re]

theorem finiteTrace_factor_summable (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H)
    (hA : A.adjoint = A) (h : positiveTrace b (A.comp A) ≠ ⊤) :
    Summable (fun i => ‖A (b i)‖ ^ 2) := by
  have h' : (∑' i, ENNReal.ofReal (‖A (b i)‖ ^ 2)) ≠ ⊤ := by
    simpa only [positiveTrace, ContinuousLinearMap.comp_apply, selfAdjoint_factor_diagonal A hA] using h
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal h'

theorem ensembleOperator_of_selfAdjoint_factor (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H)
    (hA : A.adjoint = A) (h : positiveTrace b (A.comp A) ≠ ⊤) :
    ensembleOperator (fun i => A (b i)) = A.comp A := by
  ext v
  apply HasSum.unique (ensembleOperator_apply_sum _ (finiteTrace_factor_summable b A hA h) v)
  convert (b.hasSum_repr (A v)).mapL A using 1
  ext i
  rw [ContinuousLinearMap.map_smul, b.repr_apply_apply]
  have h' := ContinuousLinearMap.adjoint_inner_left A v (b i)
  rw [hA] at h'
  rw [h']

#print axioms selfAdjoint_factor_diagonal
#print axioms finiteTrace_factor_summable
#print axioms ensembleOperator_of_selfAdjoint_factor
end GarrigueFull

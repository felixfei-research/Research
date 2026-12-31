import GarrigueDensityOperatorPositive
import GarrigueWeightedL2Operator

noncomputable section
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace GarrigueFull
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι:Type*}

def factorMatrix (b:HilbertBasis ι ℂ H) (A:H→L[ℂ] H) (ij:ι×ι) : ℂ :=
  ⟪b ij.2, A (b ij.1)⟫_ℂ

theorem factorMatrix_row_norm (b:HilbertBasis ι ℂ H) (A:H→L[ℂ] H) (i:ι) :
    HasSum (fun j=>‖factorMatrix b A (i,j)‖^2) (‖A (b i)‖^2) := by
  convert basis_squared_coeff_sum b (A (b i)) using 1
  ext j
  unfold factorMatrix
  rw [← inner_conj_symm (b j) (A (b i)),Complex.norm_conj]

theorem factorMatrix_summable (b:HilbertBasis ι ℂ H) (A:H→L[ℂ] H)
    (hA:Summable (fun i=>‖A (b i)‖^2)) :
    Summable (fun ij:ι×ι=>‖factorMatrix b A ij‖^2) := by
  apply (summable_prod_of_nonneg (fun _=>sq_nonneg _)).mpr
  refine ⟨fun i=>(factorMatrix_row_norm b A i).summable,?_⟩
  simpa only [(factorMatrix_row_norm b A _).tsum_eq] using hA

def factorMatrixLp (b:HilbertBasis ι ℂ H) (A:H→L[ℂ] H)
    (hA:Summable (fun i=>‖A (b i)‖^2)) : lp (fun _ : ι×ι=>ℂ) 2 :=
  ⟨factorMatrix b A,memℓp_gen (by simpa only [ENNReal.toReal_ofNat,Real.rpow_ofNat] using factorMatrix_summable b A hA)⟩

theorem factorMatrixLp_norm (b:HilbertBasis ι ℂ H) (A:H→L[ℂ] H)
    (hA:Summable (fun i=>‖A (b i)‖^2)) :
    ‖factorMatrixLp b A hA‖^2 = ∑' i,‖A (b i)‖^2 := by
  have h := lp.norm_rpow_eq_tsum (p:=(2:ℝ≥0∞)) (by norm_num) (factorMatrixLp b A hA)
  simp only [ENNReal.toReal_ofNat,Real.rpow_ofNat] at h
  change ‖factorMatrixLp b A hA‖^2 = ∑' ij:ι×ι,‖factorMatrix b A ij‖^2 at h
  rw [h, (factorMatrix_summable b A hA).tsum_prod]
  simp_rw [(factorMatrix_row_norm b A _).tsum_eq]

theorem selfAdjoint_factorMatrix_transpose (b:HilbertBasis ι ℂ H) (A:H→L[ℂ] H)
    (hA:A.adjoint=A) (i j:ι) :
    factorMatrix b A (i,j) = conj (factorMatrix b A (j,i)) := by
  unfold factorMatrix
  rw [inner_conj_symm]
  have h := ContinuousLinearMap.adjoint_inner_left A (b i) (b j)
  rw [hA] at h
  exact h.symm

#print axioms factorMatrix_row_norm
#print axioms factorMatrix_summable
#print axioms factorMatrixLp_norm
#print axioms selfAdjoint_factorMatrix_transpose
end GarrigueFull

import ASEPGenericTwoAxisGramFactor
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
def asepTwoAxisGaussianBlockMatrix {I:Type*} [DecidableEq I] (A B C:ℝ) (w:I→NNReal) (i j:I×Fin 2):ℝ:=
  if i.1=j.1 then Real.sqrt (w j.1:ℝ)*(if j.2=0 then (if i.2=0 then A else B) else (if i.2=0 then 0 else C)) else 0
theorem asepTwoAxisGaussianBlockMatrixForm {I:Type*} [Fintype I] [DecidableEq I] (A B C:ℝ) (w:I→NNReal) (k:I×Fin 2→ℝ):
    (∑j:I×Fin 2,(∑i:I×Fin 2,k i*asepTwoAxisGaussianBlockMatrix A B C w i j)^2)=
    ∑j:I,(w j:ℝ)*((A*k (j,0)+B*k (j,1))^2+(C*k (j,1))^2):=by
  have H(j:I)(l:Fin 2):(∑i:I×Fin 2,k i*asepTwoAxisGaussianBlockMatrix A B C w i (j,l))=
    Real.sqrt (w j:ℝ)*(if l=0 then A*k (j,0)+B*k (j,1) else C*k (j,1)):=by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · rw [Fin.sum_univ_two]
      fin_cases l <;> simp [asepTwoAxisGaussianBlockMatrix] <;> ring
    · intro i hi hij
      simp [asepTwoAxisGaussianBlockMatrix,hij]
    · simp
  rw [Fintype.sum_prod_type]
  simp_rw [H,Fin.sum_univ_two]
  simp only [if_true,show (1:Fin 2)≠0 by decide,if_false]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_pow,mul_pow,Real.sq_sqrt (w i).coe_nonneg]
  ring
theorem asepTwoAxisGaussianBlocksCharacteristic {I E:Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U V:E) (A B C:ℝ) (hF:∀a b:ℝ,(A*a+B*b)^2+(C*b)^2=‖(a:ℂ)•U+(b:ℂ)•V‖^2)
    (w:I→NNReal) (k:I×Fin 2→ℝ):
    (∫x,asepCharacteristicPhase (∑i:I×Fin 2,k i*x i) ∂asepFiniteLinearGaussian (asepTwoAxisGaussianBlockMatrix A B C w))=
      (Real.exp (-(∑i:I,(w i:ℝ)*‖(k (i,0):ℂ)•U+(k (i,1):ℂ)•V‖^2)/2):ℂ):=by
  rw [asepFiniteLinearGaussianCharacteristic,asepTwoAxisGaussianBlockMatrixForm]
  simp_rw [hF]
#print axioms asepTwoAxisGaussianBlockMatrixForm
#print axioms asepTwoAxisGaussianBlocksCharacteristic
end
end ASEPTwoPin

import LLLUnitaryPairing
open scoped BigOperators
namespace LLLCharge
noncomputable section

theorem centeredDetector_intertwines {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (W D : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (hW : W*W.conjTranspose=1)
    (hW' : W.conjTranspose*W=1) (ψ : (I → spinOrb m) → ℂ) :
    let U := tensorFamily (fun _ : I => spinMatrix W)
    centeredSpinDetector (W*D*W.conjTranspose) (U.mulVec ψ) =
      U.mulVec (centeredSpinDetector D ψ) := by
  intro U
  have hw : spinMatrix W * (spinMatrix W).conjTranspose = 1 := by
    rw [spinMatrix_conjTranspose,← spinMatrix_mul,hW,spinMatrix_one]
  have hw' := spinMatrix_unitary W hW'
  have HD : spinMatrix (W*D*W.conjTranspose) =
      spinMatrix W * spinMatrix D * (spinMatrix W).conjTranspose := by
    rw [spinMatrix_mul, spinMatrix_mul,spinMatrix_conjTranspose]
  have ht : (W*D*W.conjTranspose).trace = D.trace := by
    rw [Matrix.trace_mul_comm (W*D) W.conjTranspose,← Matrix.mul_assoc,hW',Matrix.one_mul]
  have H := actual_dGamma_intertwines (spinMatrix W) (spinMatrix D) hw hw' ψ
  funext x
  unfold centeredSpinDetector
  rw [HD,ht,congrFun H x]
  unfold Matrix.mulVec dotProduct
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem conjugate_detector_expectation {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (W : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (hW : W*W.conjTranspose=1)
    (hW' : W.conjTranspose*W=1) {ψ : (I → spinOrb m) → ℂ} (hψ : Antisymmetric ψ)
    (J : ℕ) {r : ℝ} (hr : 0<r) (hr' : r<1/2) :
    let B := W*weightedDiagonal m r J*W.conjTranspose
    ‖finitePair ψ (centeredSpinDetector (B*B) ψ)‖ ≤
      occupationConst r * ∑ x, ‖centeredSpinDetector B ψ x‖^2 := by
  intro B
  let U := tensorFamily (fun _ : I => spinMatrix W)
  have hU := actual_tensor_unitary (I:=I) (spinMatrix W) (spinMatrix_unitary W hW')
  have hw : spinMatrix W * (spinMatrix W).conjTranspose = 1 := by
    rw [spinMatrix_conjTranspose,← spinMatrix_mul,hW,spinMatrix_one]
  have hU' : U*U.conjTranspose=1 := by
    unfold U
    rw [tensorFamily_conjTranspose,tensorFamily_mul]
    simpa only [hw] using (tensorFamily_one (I:=I) (O:=spinOrb m))
  let η := U.conjTranspose.mulVec ψ
  have he : Antisymmetric η := by
    unfold η U
    rw [tensorFamily_conjTranspose]
    exact actual_tensor_preserves_antisym _ hψ
  have hη : U.mulVec η = ψ := by
    unfold η
    rw [Matrix.mulVec_mulVec,hU',Matrix.one_mulVec]
  have hsq : B*B = W*(weightedDiagonal m r J * weightedDiagonal m r J)*W.conjTranspose := by
    unfold B
    calc
      _ = W * weightedDiagonal m r J * (W.conjTranspose * W) * weightedDiagonal m r J * W.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW', Matrix.mul_one, Matrix.mul_assoc W]
  have H₁ := centeredDetector_intertwines W (weightedDiagonal m r J) hW hW' η
  have H₂ := centeredDetector_intertwines W
    (weightedDiagonal m r J * weightedDiagonal m r J) hW hW' η
  change centeredSpinDetector B (U.mulVec η) = _ at H₁
  rw [← hsq] at H₂
  change centeredSpinDetector (B*B) (U.mulVec η) = _ at H₂
  rw [← hη,H₁,H₂,unitary_finitePair U hU,unitary_squaredNorm U hU]
  exact diagonal_detector_expectation he J hr hr'

#print axioms conjugate_detector_expectation
end
end LLLCharge

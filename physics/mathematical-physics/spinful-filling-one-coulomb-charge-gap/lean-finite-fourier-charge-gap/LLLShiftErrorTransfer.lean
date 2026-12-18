import LLLDetectorErrorLift
open scoped BigOperators
namespace LLLCharge
noncomputable section

theorem dGamma_sub {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O]
    (A B : Matrix O O ℂ) (ψ : (I → O) → ℂ) (x : I → O) :
    dGamma (A-B) ψ x = dGamma A ψ x - dGamma B ψ x := by
  simp [dGamma,sub_mul,Finset.sum_sub_distrib]

theorem matrixTrace_max_entry {S : Type*} [Fintype S] (D : Matrix S S ℂ)
    {ε : ℝ} (hD : ∀ i j, ‖D i j‖≤ε) : ‖D.trace‖ ≤ (Fintype.card S:ℝ)*ε := by
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ?_
  simpa [nsmul_eq_mul,Matrix.diag] using
    (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset S)) => hD i i))

set_option maxHeartbeats 1000000 in
theorem shifted_detector_norm_error {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) {ε : ℝ} (hε : 0≤ε)
    (hD : ∀ i j, ‖(A-B) i j‖≤ε) (ψ : (I → spinOrb m) → ℂ) (hn : (∑ x, ‖ψ x‖^2)=1)
    (g : Fin (m+1) × Fin (m+1)) :
    (∑ x, ‖detectorShiftTerm A ψ g x - detectorShiftTerm B ψ g x‖^2) ≤
      2*((Fintype.card I:ℝ)*(2*((m:ℝ)+1))*ε)^2 + 2*(((m:ℝ)+1)*ε)^2 := by
  let D := spinMatrix (shifted (A-B) g.1 g.2)
  have hE (i j : spinOrb m) : ‖D i j‖≤ε := by
    unfold D spinMatrix
    split
    · unfold shifted
      rw [norm_mul,norm_pow,char_norm,one_pow,one_mul]
      exact hD _ _
    · simpa using hε
  have H := dGamma_max_entry_error D hε hE ψ
  rw [hn,mul_one] at H
  have HD : (Fintype.card (spinOrb m):ℝ) = 2*((m:ℝ)+1) := by
    change (Fintype.card (Fin (m+1) × Fin 2):ℝ) = _
    simp [Fintype.card_prod,mul_comm]
  rw [HD] at H
  have htr : ‖A.trace-B.trace‖≤((m:ℝ)+1)*ε := by
    have T := matrixTrace_max_entry (A-B) hD
    simpa [Matrix.trace_sub] using T
  have hidentity (x : I → spinOrb m) :
      detectorShiftTerm A ψ g x - detectorShiftTerm B ψ g x =
      dGamma D ψ x - (A.trace-B.trace)*ψ x := by
    unfold detectorShiftTerm
    have hD' : D = spinMatrix (shifted A g.1 g.2) - spinMatrix (shifted B g.1 g.2) := by
      ext i j
      unfold D spinMatrix shifted
      by_cases h : i.2=j.2 <;> simp [h,mul_sub]
    rw [hD',dGamma_sub]
    ring
  calc
    _ ≤ ∑ x, (2*‖dGamma D ψ x‖^2+2*‖(A.trace-B.trace)*ψ x‖^2) := by
      apply Finset.sum_le_sum
      intro x _
      rw [hidentity]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
      nlinarith [sq_nonneg (‖dGamma D ψ x‖-‖(A.trace-B.trace)*ψ x‖)]
    _ = 2*(∑ x, ‖dGamma D ψ x‖^2)+2*‖A.trace-B.trace‖^2 := by
      simp only [Finset.sum_add_distrib,norm_mul,mul_pow,← Finset.mul_sum,hn,mul_one]
    _ ≤ _ := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) htr 2]

#print axioms shifted_detector_norm_error
end
end LLLCharge

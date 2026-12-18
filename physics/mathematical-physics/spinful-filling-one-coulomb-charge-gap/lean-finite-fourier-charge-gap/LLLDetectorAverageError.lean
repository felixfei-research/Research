import LLLShiftErrorTransfer
open scoped BigOperators
namespace LLLCharge
noncomputable section

def averageDetector {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (ψ : (I → spinOrb m) → ℂ) :=
  (∑ g : Fin (m+1) × Fin (m+1), ∑ x, ‖detectorShiftTerm A ψ g x‖^2) / ((m:ℝ)+1)^2

theorem detector_average_error {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) {ε : ℝ} (hε : 0≤ε)
    (hD : ∀ i j, ‖(A-B) i j‖≤ε) (ψ : (I → spinOrb m) → ℂ) (hn : (∑ x, ‖ψ x‖^2)=1) :
    averageDetector B ψ ≤ 2*(averageDetector A ψ +
      (2*((Fintype.card I:ℝ)*(2*((m:ℝ)+1))*ε)^2 + 2*(((m:ℝ)+1)*ε)^2)) := by
  let E := 2*((Fintype.card I:ℝ)*(2*((m:ℝ)+1))*ε)^2 + 2*(((m:ℝ)+1)*ε)^2
  have h (g : Fin (m+1) × Fin (m+1)) :
      (∑ x, ‖detectorShiftTerm B ψ g x‖^2) ≤ 2*((∑ x, ‖detectorShiftTerm A ψ g x‖^2)+E) := by
    have H := shifted_detector_norm_error A B hε hD ψ hn g
    calc
      _ ≤ ∑ x, (2*(‖detectorShiftTerm A ψ g x‖^2 +
        ‖detectorShiftTerm A ψ g x - detectorShiftTerm B ψ g x‖^2)) := by
          apply Finset.sum_le_sum
          intro x _
          have E₀ := norm_sub_le (detectorShiftTerm A ψ g x)
            (detectorShiftTerm A ψ g x-detectorShiftTerm B ψ g x)
          rw [sub_sub_cancel] at E₀
          have H₀ := pow_le_pow_left₀ (norm_nonneg _) E₀ 2
          nlinarith [sq_nonneg (‖detectorShiftTerm A ψ g x‖ -
            ‖detectorShiftTerm A ψ g x-detectorShiftTerm B ψ g x‖)]
      _ ≤ _ := by simp only [← Finset.mul_sum,Finset.sum_add_distrib]; linarith
  unfold averageDetector
  have hm : (0:ℝ)<(m:ℝ)+1 := by positivity
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun g _ => h g)) (sq_nonneg _)).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_succ]
  change 2*((∑ g : Fin (m+1) × Fin (m+1), ∑ x, ‖detectorShiftTerm A ψ g x‖^2) +
      ((m:ℝ)+1)*((m:ℝ)+1)*E)/((m:ℝ)+1)^2 = _
  field_simp
  <;> ring

#print axioms detector_average_error
end
end LLLCharge

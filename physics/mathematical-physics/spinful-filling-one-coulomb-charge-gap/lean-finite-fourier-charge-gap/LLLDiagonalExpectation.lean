import LLLDiagonalDetector
open scoped BigOperators
namespace LLLCharge
noncomputable section

def occupationConst (r : ℝ) : ℝ := (1-r)^2/((1-r^2)*(1-2*r)^2)

theorem diagonal_detector_expectation {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {ψ : (I → spinOrb m) → ℂ} (hψ : Antisymmetric ψ) (J : ℕ) {r : ℝ}
    (hr : 0<r) (hr' : r<1/2) :
    ‖∑ x, (starRingEnd ℂ) (ψ x) *
      centeredSpinDetector (weightedDiagonal m r J * weightedDiagonal m r J) ψ x‖ ≤
    occupationConst r * ∑ x, ‖centeredSpinDetector (weightedDiagonal m r J) ψ x‖^2 := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
  rw [weightedDiagonal_sq,centeredSpinDetector_diagonal,centeredSpinDetector_diagonal]
  by_cases h : ψ x=0
  · simp [h]
  · have H := actual_Pauli_weighted_detector hψ h J hr hr'
    simp only [pow_mul,occupationConst] at H
    simp only [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    calc
      _ = |∑ j ∈ Finset.range (m+1), (r^2)^j*PauliDigit x J j| * ‖ψ x‖^2 := by ring
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right H (sq_nonneg _)

#print axioms diagonal_detector_expectation
end
end LLLCharge

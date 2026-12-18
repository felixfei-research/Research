import GibbsCyclicBond
import Mathlib.Analysis.Calculus.MeanValue
open scoped BigOperators NNReal
open Function Set
namespace GibbsFit.Binary
theorem logistic_deriv_exact (z : ℝ) :
    HasDerivAt logistic (Real.exp z/(1+Real.exp z)^2) z := by
  have h := (Real.hasDerivAt_exp z).div
    ((hasDerivAt_const z (1:ℝ)).add (Real.hasDerivAt_exp z))
    (show 1+Real.exp z ≠ 0 by positivity)
  convert h using 1
  simp
  ring
theorem logistic_Lipschitz_quarter : LipschitzWith (1/4 : ℝ≥0) logistic := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun z => (logistic_deriv_exact z).differentiableAt)
  intro z
  rw [(logistic_deriv_exact z).deriv]
  change ‖(Real.exp z/(1+Real.exp z)^2 : ℝ)‖ ≤ ((1/4 : ℝ≥0):ℝ)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  push_cast
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg (Real.exp z-1)]
theorem logistic_inverse_equiv (z : ℝ) : (1+Real.exp z)⁻¹ = logistic (-z) := by
  unfold logistic
  rw [Real.exp_neg]
  have hp := Real.exp_pos z
  field_simp
  <;> ring
theorem logistic_diff_le (a b : ℝ) : |logistic a-logistic b|≤(1/4)*|a-b| := by
  simpa [Real.dist_eq] using (logistic_Lipschitz_quarter.dist_le_mul a b)
end GibbsFit.Binary


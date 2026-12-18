import LLLPairFourierDecay
import Mathlib.Analysis.Fourier.PoissonSummation

open MeasureTheory
open scoped FourierTransform
namespace LLLCharge
noncomputable section

theorem actual_fourier_dilate (f : ℝ → ℂ) {a : ℝ} (ha : 0<a) (u : ℝ) :
    𝓕 (fun x => f (a*x)) u = (a : ℂ)⁻¹ * 𝓕 f (u/a) := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul,
    Real.fourierIntegral_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  let g : ℝ → ℂ := fun y => Complex.exp (↑(-2*Real.pi*y*(u/a)) * Complex.I)*f y
  have E (x : ℝ) : Complex.exp (↑(-2*Real.pi*x*u) * Complex.I) * f (a*x) = g (a*x) := by
    dsimp [g]
    congr 2
    norm_cast
    field_simp
  simp_rw [E]
  rw [Measure.integral_comp_mul_left]
  simp [g, abs_of_pos (inv_pos.mpr ha)]

#print axioms actual_fourier_dilate
end
end LLLCharge

import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Tactic

namespace LLLCharge
noncomputable section

/-- The exact shifted Gaussian sampling identity used for the midpoint
phase in the torus Weyl expansion. -/
theorem gaussian_phase_alias (a b : ℝ) (ha : 0<a) :
    (∑' j : ℤ, Complex.exp
      (-(Real.pi : ℂ) * (a : ℂ) * (j : ℂ)^2 +
        2*(Real.pi : ℂ)*Complex.I*(b : ℂ)*(j : ℂ))) =
      1 / (a : ℂ)^(1/2 : ℂ) * ∑' j : ℤ, Complex.exp
        (-(Real.pi : ℂ)/(a : ℂ)*((j : ℂ) - (b : ℂ))^2) := by
  have H := Complex.tsum_exp_neg_quadratic (a := (a : ℂ))
    (by simpa using ha) (Complex.I*(b : ℂ))
  convert H using 1
  · congr 1
    funext j
    congr 1
    ring
  · congr 2
    funext j
    congr 1
    rw [show Complex.I * (Complex.I * (b : ℂ)) = -(b : ℂ) by
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]]
    ring

theorem gaussian_alias_prefactor {M : ℕ} (hM : 0<M)
    (a L : ℝ) (ha : 0<a) (_hL : 0<L) (h : (M : ℝ)*a=L)
    (hdual : a*L=2*Real.pi) :
    1 / ((M : ℝ)*a) = a / (2*Real.pi) := by
  rw [h, ← hdual, div_mul_eq_div_div, div_self ha.ne']

#print axioms gaussian_phase_alias
end
end LLLCharge

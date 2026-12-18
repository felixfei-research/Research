import LLLGaussianPoisson

open MeasureTheory
namespace LLLCharge
noncomputable section

/-- Ground state removed Gaussian transition kernel multiplied by the
physicists' Hermite generating function. The exact action changes t to rt. -/
theorem gaussian_hermite_generating_action (x t r : ℝ) (hr : 0<1-r^2) :
    (∫ y : ℝ, Complex.exp
      ((- (1 : ℂ)/(1-(r : ℂ)^2)) * (y : ℂ)^2 +
        (2*(r : ℂ)*(x : ℂ)/(1-(r : ℂ)^2)+2*(t : ℂ))*(y : ℂ) +
        (-(r : ℂ)^2*(x : ℂ)^2/(1-(r : ℂ)^2)-(t : ℂ)^2))) =
    ((Real.pi : ℂ)*(1-(r : ℂ)^2))^(1/2 : ℂ) *
      Complex.exp (2*(r : ℂ)*(x : ℂ)*(t : ℂ)-(r : ℂ)^2*(t : ℂ)^2) := by
  let v : ℂ := 1-(r : ℂ)^2
  have hvreal : v = ((1-r^2 : ℝ) : ℂ) := by push_cast; rfl
  have hv : v ≠ 0 := by rw [hvreal]; exact_mod_cast hr.ne'
  have hb : (- (1 : ℂ)/v).re < 0 := by
    rw [hvreal, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_neg_of_neg_of_pos (by norm_num) hr
  change (∫ y : ℝ, Complex.exp ((-1/v) * (y : ℂ)^2 +
    (2*(r : ℂ)*(x : ℂ)/v+2*(t : ℂ))*(y : ℂ) +
    (-(r : ℂ)^2*(x : ℂ)^2/v-(t : ℂ)^2))) =
    ((Real.pi : ℂ)*v)^(1/2 : ℂ) *
      Complex.exp (2*(r : ℂ)*(x : ℂ)*(t : ℂ)-(r : ℂ)^2*(t : ℂ)^2)
  rw [integral_cexp_quadratic hb]
  have h₁ : (Real.pi : ℂ) / -(-1/v) = (Real.pi : ℂ)*v := by
    field_simp
  have h₂ : -(r : ℂ)^2*(x : ℂ)^2/v-(t : ℂ)^2 -
      (2*(r : ℂ)*(x : ℂ)/v+2*(t : ℂ))^2/(4*(-1/v)) =
      2*(r : ℂ)*(x : ℂ)*(t : ℂ)-(r : ℂ)^2*(t : ℂ)^2 := by
    dsimp [v] at hv ⊢
    field_simp
    ring
  rw [h₁,h₂]

#print axioms gaussian_hermite_generating_action
end
end LLLCharge

import LLLMehlerGen

open MeasureTheory
namespace LLLCharge
noncomputable section

def mehlerBeta (r : ℝ) : ℝ := (1-r)/(1+r)
def mehlerAlpha (r : ℝ) : ℝ := (1+r)/(4*(1-r))

theorem mehler_beta_pos {r : ℝ} (hr : 0<r) (hr' : r<1) :
    0 < mehlerBeta r := by unfold mehlerBeta; exact div_pos (sub_pos.mpr hr') (by linarith)

def gaussianWeylCharacteristic (r u v : ℝ) : ℂ :=
  ((1-(r : ℂ))⁻¹) * Complex.exp (-(mehlerAlpha r : ℂ)*((u : ℂ)^2+(v : ℂ)^2))

/-- Mehler's closed Gaussian kernel in Weyl coordinates. The
ground-state-conjugated generating action is checked separately. -/
def closedGaussianKernel (r x y : ℝ) : ℂ :=
  (1-(r : ℂ))⁻¹ / ((Real.pi : ℂ)/(mehlerBeta r : ℂ))^(1/2 : ℂ) *
    Complex.exp (-(mehlerBeta r : ℂ)*(((x+y)/2 : ℝ) : ℂ)^2 -
      (mehlerAlpha r : ℂ)*((y-x : ℝ) : ℂ)^2)

theorem gaussian_kernel_characteristic {r : ℝ} (hr : 0<r) (hr' : r<1) (u v : ℝ) :
    (∫ x : ℝ, closedGaussianKernel r (x-v/2) (x+v/2) *
      Complex.exp (-Complex.I*(u : ℂ)*(x : ℂ))) =
      gaussianWeylCharacteristic r u v := by
  let B : ℂ := (mehlerBeta r : ℂ)
  let A : ℂ := (mehlerAlpha r : ℂ)
  let C := ((Real.pi : ℂ)/B)^(1/2 : ℂ)
  have hB : 0 < B.re := by simpa [B] using mehler_beta_pos hr hr'
  have hBn : B ≠ 0 := by intro H; rw [H,Complex.zero_re] at hB; exact (lt_irrefl _) hB
  have hP : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hC : C ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero hP hBn))
  have hf (x : ℝ) :
      closedGaussianKernel r (x-v/2) (x+v/2) * Complex.exp (-Complex.I*(u : ℂ)*(x : ℂ)) =
      ((1-(r : ℂ))⁻¹/C) *
        Complex.exp (-B*(x : ℂ)^2 + (-Complex.I*(u : ℂ))*(x : ℂ) -
          A*(v : ℂ)^2) := by
    unfold closedGaussianKernel
    rw [mul_assoc,← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hf,integral_const_mul, sub_eq_add_neg]
  rw [integral_cexp_quadratic (by simpa using (neg_lt_zero.mpr hB)), neg_neg]
  rw [← mul_assoc, div_mul_cancel₀ _ hC]
  unfold gaussianWeylCharacteristic
  congr 2
  have hBA : 4*B*A = 1 := by
    simp only [A,B, mehlerAlpha, mehlerBeta]
    push_cast
    have h1 : (1-(r : ℂ)) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hr'.ne')
    have h2 : (1+(r : ℂ)) ≠ 0 := by exact_mod_cast (show 1+r≠0 by linarith)
    field_simp
  have hI : (-Complex.I*(u : ℂ))^2 = -(u : ℂ)^2 := by
    rw [mul_pow, neg_sq, Complex.I_sq, neg_one_mul]
  rw [hI]
  have hA : A = 1/(4*B) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hBn)).mpr
    linear_combination hBA
  change -(A*(v : ℂ)^2) - (-(u : ℂ)^2)/(4*(-B)) =
    -A*((u : ℂ)^2+(v : ℂ)^2)
  rw [hA]
  ring

#print axioms gaussian_kernel_characteristic
end
end LLLCharge

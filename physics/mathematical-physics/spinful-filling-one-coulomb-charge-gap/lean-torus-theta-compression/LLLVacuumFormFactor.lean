import LLLDistinctPair
open MeasureTheory
namespace LLLCharge
noncomputable section

theorem oscillator_vacuum_product (x y : ℝ) :
    oscillator 0 x * oscillator 0 y =
      Real.exp (-(x^2+y^2)/2)/Real.sqrt Real.pi := by
  rw [osc_product]
  simp [GinibreWall.herm]

/-- The true normalized cyclotron vacuum has Gaussian Weyl characteristic.
This refers to the oscillator itself, not the positive-temperature detector. -/
theorem oscillator_vacuum_weyl_form_factor (u v : ℝ) :
    (∫ x : ℝ, ((oscillator 0 (x-v/2)*oscillator 0 (x+v/2):ℝ):ℂ) *
      Complex.exp (Complex.I*(u:ℂ)*(x:ℂ))) =
    Complex.exp (-(((u:ℂ)^2+(v:ℂ)^2)/4)) := by
  let p : ℂ := (Real.sqrt Real.pi:ℂ)
  have hp : p≠0 := by dsimp [p]; exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hx (x : ℝ) :
      ((oscillator 0 (x-v/2)*oscillator 0 (x+v/2):ℝ):ℂ) *
        Complex.exp (Complex.I*(u:ℂ)*(x:ℂ)) =
      p⁻¹ * Complex.exp ((-1:ℂ)*(x:ℂ)^2+(Complex.I*(u:ℂ))*(x:ℂ) + (-(v:ℂ)^2/4)) := by
    rw [oscillator_vacuum_product]
    push_cast
    rw [div_eq_mul_inv,mul_comm (Complex.exp _),mul_assoc,← Complex.exp_add]
    congr 2
    ring
  simp_rw [hx,integral_const_mul]
  rw [integral_cexp_quadratic (by norm_num : ((-1:ℂ).re < 0))]
  have hs : ((Real.pi:ℂ)/(-(-1:ℂ)))^(1/2:ℂ) = p := by
    simp only [neg_neg,div_one]
    simpa [p] using complex_sqrt_cast Real.pi_pos.le
  rw [hs,← mul_assoc,inv_mul_cancel₀ hp,one_mul]
  congr 1
  rw [mul_pow,Complex.I_sq]
  ring

theorem oscillator_vacuum_shifted_fourier_overlap (u x₀ x₁ : ℝ) :
    (∫ x : ℝ, ((oscillator 0 (x-x₀)*oscillator 0 (x-x₁):ℝ):ℂ) *
      Complex.exp (Complex.I*(u:ℂ)*(x:ℂ))) =
    Complex.exp (-(((u:ℂ)^2+((x₁-x₀:ℝ):ℂ)^2)/4)) *
      Complex.exp (Complex.I*(u:ℂ)*(((x₀+x₁)/2:ℝ):ℂ)) := by
  let t := (x₀+x₁)/2
  let v := x₁-x₀
  let f := fun x : ℝ => ((oscillator 0 (x-x₀)*oscillator 0 (x-x₁):ℝ):ℂ) *
    Complex.exp (Complex.I*(u:ℂ)*(x:ℂ))
  change (∫ x : ℝ, f x) = _
  rw [← integral_add_right_eq_self f t]
  have H (x : ℝ) : f (x+t) =
      Complex.exp (Complex.I*(u:ℂ)*(t:ℂ)) *
      (((oscillator 0 (x-v/2)*oscillator 0 (x+v/2):ℝ):ℂ) *
      Complex.exp (Complex.I*(u:ℂ)*(x:ℂ))) := by
    have h0 : x+t-x₀=x+v/2 := by dsimp [t,v]; ring
    have h1 : x+t-x₁=x-v/2 := by dsimp [t,v]; ring
    unfold f
    rw [h0,h1,mul_comm (oscillator 0 (x+v/2))]
    push_cast
    rw [mul_add,Complex.exp_add]
    ring
  simp_rw [H,integral_const_mul]
  rw [oscillator_vacuum_weyl_form_factor,mul_comm]

#print axioms oscillator_vacuum_weyl_form_factor
#print axioms oscillator_vacuum_shifted_fourier_overlap
end
end LLLCharge

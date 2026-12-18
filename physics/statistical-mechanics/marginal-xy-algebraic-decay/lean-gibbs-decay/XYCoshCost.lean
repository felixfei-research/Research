import XYShellAssembly
open Set
noncomputable section
namespace MarginalXY

theorem cosh_excess_quadratic (x : ℝ) : Real.cosh x-1 ≤ x^2 * Real.exp |x| := by
  wlog hx : 0 ≤ x generalizing x
  · have hh := this (-x) (by linarith)
    simpa [Real.cosh_neg,neg_sq,abs_neg] using hh
  by_cases hx0 : x = 0
  · simp [hx0]
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope Real.cosh hx'
    (Real.continuous_cosh.continuousOn) (Real.differentiable_cosh.differentiableOn)
  rw [(Real.hasDerivAt_cosh u).deriv,Real.cosh_zero,sub_zero] at he
  have hc : Real.cosh x-1 ≤ x*Real.sinh x := by
    have h := Real.sinh_le_sinh.mpr hu.2.le
    have hh := (div_le_iff₀ hx').1 (he ▸ h)
    linarith
  obtain ⟨v,hv,hf⟩ := exists_deriv_eq_slope Real.sinh hx'
    (Real.continuous_sinh.continuousOn) (Real.differentiable_sinh.differentiableOn)
  rw [(Real.hasDerivAt_sinh v).deriv, Real.sinh_zero, sub_zero, sub_zero] at hf
  have hvx : Real.cosh v ≤ Real.exp x := by
    rw [Real.cosh_eq]
    have h1 := Real.exp_le_exp.mpr hv.2.le
    have h2 := Real.exp_le_exp.mpr (show -v ≤ x by linarith [hv.1])
    linarith
  have hs : Real.sinh x ≤ x * Real.exp x := by
    have hh := (div_le_iff₀ hx').1 (hf ▸ hvx)
    linarith
  rw [abs_of_nonneg hx]
  calc
    _ ≤ x * Real.sinh x := hc
    _ ≤ x * (x * Real.exp x) := mul_le_mul_of_nonneg_left hs hx
    _ = _ := by ring

#print axioms cosh_excess_quadratic
end MarginalXY

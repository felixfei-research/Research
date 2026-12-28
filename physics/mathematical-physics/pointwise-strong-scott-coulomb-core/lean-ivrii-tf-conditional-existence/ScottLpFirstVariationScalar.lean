import ScottLpFunctionalMinimizer

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators

/-- Derivative of |a+t b|^(5/2)/(5/2), including at the zero crossing. -/
theorem sc_scalar_dual_potential_derivative (a b t:ℝ):
    HasDerivAt (fun s:ℝ=>|a+s*b|^((5:ℝ)/2)/(5/2))
      ((a+t*b)*|a+t*b|^((1:ℝ)/2)*b) t:=by
  have h:HasDerivAt (fun s:ℝ=>a+s*b) b t:=by
    simpa using (((hasDerivAt_id t).mul_const b).const_add a)
  have hpow:=h.pow 2
  have hr:=hpow.rpow_const (p:=5/4) (Or.inr (by norm_num))
  have H:=hr.div_const (5/2)
  simp only [sc_abs_rpow_5_2_eq_sq]
  convert H using 1
  simp only [Pi.pow_apply]
  norm_num
  rw [show ((a+t*b)^2)^((1:ℝ)/4)=|a+t*b|^((1:ℝ)/2) by
      rw [show (1:ℝ)/2=2*(1/4) by norm_num,Real.rpow_mul (abs_nonneg _),Real.rpow_two,sq_abs]]
  ring

/-- On |t|≤1, an integrable L^(5/2)-power dominator suffices for the derivative. -/
theorem sc_scalar_dual_derivative_bound (a b t:ℝ)(ht:|t|≤1):
    ‖(a+t*b)*|a+t*b|^((1:ℝ)/2)*b‖≤(|a|+|b|)^((5:ℝ)/2):=by
  let M:=|a|+|b|
  have hM:0≤M:=add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hA:|a+t*b|≤M:=by
    exact (abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg b])
  have hB:|b|≤M:=by dsimp [M];linarith [abs_nonneg a]
  have hp:|a+t*b|^((1:ℝ)/2)≤M^((1:ℝ)/2):=Real.rpow_le_rpow (abs_nonneg _) hA (by norm_num)
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc
    _≤(M*M^((1:ℝ)/2))*M:=mul_le_mul (mul_le_mul hA hp (Real.rpow_nonneg (abs_nonneg _) _) hM) hB (abs_nonneg _) (mul_nonneg hM (Real.rpow_nonneg hM _))
    _=M^((5:ℝ)/2):=by
      rw [show (5:ℝ)/2=1+1/2+1 by norm_num,Real.rpow_add_of_nonneg hM (by norm_num) (by norm_num),
        Real.rpow_add_of_nonneg hM (by norm_num) (by norm_num),Real.rpow_one]

end
end ScottKinetic
#print axioms ScottKinetic.sc_scalar_dual_potential_derivative
#print axioms ScottKinetic.sc_scalar_dual_derivative_bound

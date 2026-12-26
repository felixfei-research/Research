import LondonActualCompactGradientZero

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Actual far-field inverse-distance difference, with the exact
second-power decay from subtracting the kernel at the origin. -/
theorem actual_london_far_coulomb_difference (x y:E){R:ℝ}(hR:0<R)
    (hx:2*R≤‖x‖)(hy:‖y‖≤R):
    |londonCoulombKernel x y-londonCoulombKernel x 0|≤2*R/‖x‖^2:=by
  let a:=‖x-y‖
  let b:=‖x‖
  have hb:0<b:=by unfold b;linarith
  have H:|a-b|≤R:=by
    unfold a b
    have H1:=abs_norm_sub_norm_le (x-y) x
    rw [show x-y-x=-y by abel,norm_neg] at H1
    exact H1.trans hy
  have ha:0<a:=by
    have H1:-(a-b)≤R:=(neg_le_abs _).trans H
    change 2*R≤b at hx
    linarith only [H1,hx,hR]
  have Hab:b≤2*a:=by
    have H1:-(a-b)≤R:=(neg_le_abs _).trans H
    change 2*R≤b at hx
    linarith only [H1,hx]
  unfold londonCoulombKernel
  rw [sub_zero x]
  change |a⁻¹-b⁻¹|≤2*R/b^2
  rw [show a⁻¹-b⁻¹=(b-a)/(a*b) by field_simp [ha.ne',hb.ne'],abs_div,abs_of_pos (mul_pos ha hb),abs_sub_comm]
  refine (div_le_div_of_nonneg_right H (mul_nonneg ha.le hb.le)).trans ?_
  apply (div_le_div_iff₀ (mul_pos ha hb) (sq_pos_of_pos hb)).2
  nlinarith only [mul_le_mul_of_nonneg_right Hab (mul_nonneg hR.le hb.le)]

theorem actual_london_vector_potential_shift (f:E→E)(x:E):
    londonShiftedCoulomb μ f x=∫y,londonCoulombKernel x y • f y ∂μ:=by
  unfold londonShiftedCoulomb
  rw [←integral_add_left_eq_self x (μ:=μ) (f:=fun y=>londonCoulombKernel x y • f y)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  change ‖(0:E)-z‖⁻¹ • f (x+z)=‖x-(x+z)‖⁻¹ • f (x+z)
  rw [show (0:E)-z=-z by abel,show x-(x+z)=-z by abel]

/-- Actual vector Coulomb potential of a compactly supported
zero-total-mass vector source has inverse-square far decay.
This applies to the genuine gradient of a compact smooth charge
by the translation-derivative identity. -/
theorem actual_london_zero_total_gradient_far
    (hDim:Module.finrank ℝ E=3)(f:E→E)(hf:Continuous f)(hI:Integrable f μ)
    {B R:ℝ}(hR:0<R)(hBound:∀v,‖f v‖≤B)(hSupp:∀v,R≤‖v‖→f v=0)
    (hZero:(∫v,f v ∂μ)=0)(x:E)(hx:2*R≤‖x‖):
    ‖londonShiftedCoulomb μ f x‖≤(2*R/‖x‖^2)*(∫v,‖f v‖ ∂μ):=by
  let F:=fun y:E=>londonCoulombKernel x y • f y
  let A:=fun y:E=>londonCoulombKernel x 0 • f y
  let k:=2*R/‖x‖^2
  have hX:0<‖x‖:=by linarith
  have hK:0≤k:=by unfold k;positivity
  have hFM:Measurable F:=(actual_london_coulomb_kernel_measurable x).smul hf.measurable
  have hD(y:E):‖(londonCoulombKernel x y-londonCoulombKernel x 0)•f y‖≤k*‖f y‖:=by
    by_cases hy:‖y‖≤R
    · rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (actual_london_far_coulomb_difference x y hR hx hy) (norm_nonneg _)
    · rw [hSupp y (le_of_lt (lt_of_not_ge hy)),smul_zero,norm_zero,mul_zero]
  have hSubI:Integrable (fun y=>F y-A y) μ:=by
    apply (hI.norm.const_mul k).mono' (hFM.sub (measurable_const.smul hf.measurable)).aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    change ‖londonCoulombKernel x y • f y-londonCoulombKernel x 0 • f y‖≤k*‖f y‖
    rw [←sub_smul]
    exact hD y
  have hAI:Integrable A μ:=hI.smul _
  have hFI:Integrable F μ:=by
    convert hSubI.add hAI using 1
    funext y
    change F y=(F y-A y)+A y
    abel
  have hA0:(∫y,A y ∂μ)=0:=by
    unfold A
    rw [integral_smul,hZero,smul_zero]
  have hEq:londonShiftedCoulomb μ f x=∫y,F y-A y ∂μ:=by
    rw [actual_london_vector_potential_shift,integral_sub hFI hAI,hA0,sub_zero]
  have HB:(∫y,‖F y-A y‖ ∂μ)≤∫y,k*‖f y‖ ∂μ:=by
    apply integral_mono hSubI.norm (hI.norm.const_mul k)
    intro y
    change ‖londonCoulombKernel x y • f y-londonCoulombKernel x 0 • f y‖≤k*‖f y‖
    rw [←sub_smul]
    exact hD y
  rw [hEq]
  exact (norm_integral_le_integral_norm _).trans (HB.trans_eq (integral_const_mul k _))

#print axioms actual_london_far_coulomb_difference
#print axioms actual_london_vector_potential_shift
#print axioms actual_london_zero_total_gradient_far
end
end LondonLower

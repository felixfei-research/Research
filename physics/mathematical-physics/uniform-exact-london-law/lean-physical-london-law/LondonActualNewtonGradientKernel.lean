import LondonActualInverseSquareNear

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- The actual x-gradient of |x−y|⁻¹ off the diagonal, defined as
zero at x=y. It has locally integrable inverse-square norm. -/
def londonNewtonGradient (x y:E):E:=(londonCoulombKernel x y)^3 • (y-x)

theorem actual_london_newton_gradient_norm (x y:E):
    ‖londonNewtonGradient x y‖=(londonCoulombKernel x y)^2:=by
  unfold londonNewtonGradient londonCoulombKernel
  rw [norm_smul,Real.norm_of_nonneg (by positivity),norm_sub_rev y x]
  by_cases hn:‖x-y‖=0
  · simp [hn]
  · field_simp

theorem actual_london_inverse_square_weighted_bound
    (hDim:Module.finrank ℝ E=3)(f:E→ℝ)(hf:Continuous f)(hI:Integrable f μ)
    {B:ℝ}(_hB:0≤B)(hBound:∀v,‖f v‖≤B)(y:E):
    Integrable (fun x=>(londonCoulombKernel y x)^2*‖f x‖) μ ∧
      (∫x,(londonCoulombKernel y x)^2*‖f x‖ ∂μ)≤
        B*(∫x in closedBall y 1,(londonCoulombKernel y x)^2 ∂μ)+∫x,‖f x‖ ∂μ:=by
  let S:=closedBall y 1
  let K:=fun x=>(londonCoulombKernel y x)^2
  let A:=fun x=>K x*‖f x‖
  let D:=fun x=>B*S.indicator K x+‖f x‖
  have hk:Integrable (S.indicator K) μ:=(integrable_indicator_iff measurableSet_closedBall).mpr
    (actual_london_unit_inverse_square_integrable μ hDim y)
  have hd:Integrable D μ:=(hk.const_mul B).add hI.norm
  have hM:Measurable A:=((actual_london_coulomb_kernel_measurable y).pow_const 2).mul hf.norm.measurable
  have ha(x:E):0≤A x:=by unfold A K;positivity
  have hDom(x:E):A x≤D x:=by
    unfold A D
    by_cases hx:x∈S
    · rw [indicator_of_mem hx,mul_comm B]
      have H:=mul_le_mul_of_nonneg_left (hBound x) (sq_nonneg (londonCoulombKernel y x))
      exact H.trans (le_add_of_nonneg_right (norm_nonneg _))
    · rw [indicator_of_notMem hx,mul_zero,zero_add]
      have H:1≤‖y-x‖:=by
        have h:¬dist x y≤1:=fun H=>hx (mem_closedBall.mpr H)
        rw [dist_eq_norm,norm_sub_rev] at h
        exact (lt_of_not_ge h).le
      have H1:londonCoulombKernel y x≤1:=inv_le_one_of_one_le₀ H
      have H2:K x≤1:=by
        unfold K
        simpa using pow_le_pow_left₀ (actual_london_coulomb_kernel_nonneg y x) H1 2
      exact (mul_le_mul_of_nonneg_right H2 (norm_nonneg _)).trans_eq (one_mul _)
  have hAi:Integrable A μ:=hd.mono' hM.aestronglyMeasurable
    (Eventually.of_forall (fun x=>by simpa only [Real.norm_of_nonneg (ha x)] using hDom x))
  refine ⟨hAi,?_⟩
  have H:=integral_mono hAi hd hDom
  unfold D at H
  rw [integral_add (hk.const_mul B) hI.norm,integral_const_mul,integral_indicator measurableSet_closedBall] at H
  exact H

theorem actual_london_newton_gradient_source_integrable
    (hDim:Module.finrank ℝ E=3)(f:E→ℝ)(hf:Continuous f)(hI:Integrable f μ)
    {B:ℝ}(hB:0≤B)(hBound:∀v,‖f v‖≤B)(x:E):
    Integrable (fun y=>f y • londonNewtonGradient x y) μ:=by
  have H:Integrable (fun y=>(londonCoulombKernel x y)^2*‖f y‖) μ:=
    (actual_london_inverse_square_weighted_bound μ hDim f hf hI hB hBound x).1
  have hm:Measurable (fun y=>f y • londonNewtonGradient x y):=by
    unfold londonNewtonGradient londonCoulombKernel
    fun_prop
  apply H.mono' hm.aestronglyMeasurable
  exact Eventually.of_forall (fun y=>by rw [norm_smul,actual_london_newton_gradient_norm,mul_comm])

/-- Translation identity for the actual shifted gradient-source
potential. The classical distributional first derivative of the
point kernel can then identify it with the direct vector field. -/
theorem actual_london_shifted_gradient_unshift (gd:E→E)(x:E):
    londonShiftedCoulomb μ gd x=(∫y,londonCoulombKernel x y • gd y ∂μ):=by
  unfold londonShiftedCoulomb
  rw [←integral_add_left_eq_self x (μ:=μ) (f:=fun y=>londonCoulombKernel x y • gd y)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y=>by
    change ‖(0:E)-y‖⁻¹ • gd (x+y)=‖x-(x+y)‖⁻¹ • gd (x+y)
    rw [show x-(x+y)=-y by abel,show (0:E)-y=-y by abel])

def LondonPointKernelFirstWeak (ρ:E→ℝ)(gd:E→E):Prop:=
  ∀x,(∫y,londonCoulombKernel x y • gd y ∂μ)=∫y,ρ y • londonNewtonGradient x y ∂μ

theorem actual_london_direct_charge_field (ρ:E→ℝ)(gd:E→E)
    (hFirst:LondonPointKernelFirstWeak μ ρ gd)(x:E):
    londonShiftedCoulomb μ gd x=∫y,ρ y • londonNewtonGradient x y ∂μ:=by
  rw [actual_london_shifted_gradient_unshift μ gd x,hFirst x]

#print axioms actual_london_newton_gradient_norm
#print axioms actual_london_inverse_square_weighted_bound
#print axioms actual_london_newton_gradient_source_integrable
#print axioms actual_london_shifted_gradient_unshift
#print axioms actual_london_direct_charge_field
end
end LondonLower

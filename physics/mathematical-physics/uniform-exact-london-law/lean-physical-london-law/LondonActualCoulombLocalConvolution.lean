import LondonActualSmearReservedMain

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- The actual inverse distance kernel has finite local integral
on every physical bounded ball, not merely off its diagonal. -/
theorem actual_london_coulomb_ball_integrable
    (hDim:Module.finrank ℝ E=3)(R:ℝ):
    Integrable ((closedBall (0:E) R).indicator (londonCoulombKernel 0)) μ:=by
  let S:=closedBall (0:E) R
  let U:=closedBall (0:E) 1
  have hS:MeasurableSet S:=measurableSet_closedBall
  have hU:MeasurableSet U:=measurableSet_closedBall
  have H1:Integrable (U.indicator (londonCoulombKernel 0)) μ:=
    (integrable_indicator_iff hU).mpr (actual_london_unit_coulomb_integrable μ hDim 0)
  have H2:Integrable (S.indicator (fun _=>(1:ℝ))) μ:=
    (integrable_indicator_iff hS).mpr (integrableOn_const measure_closedBall_lt_top.ne (by simp))
  have hm:AEStronglyMeasurable (S.indicator (londonCoulombKernel 0)) μ:= ((actual_london_coulomb_kernel_measurable (0:E)).indicator hS).aestronglyMeasurable
  apply (H1.add H2).mono' hm
  apply Eventually.of_forall
  intro x
  change ‖S.indicator (londonCoulombKernel 0) x‖≤U.indicator (londonCoulombKernel 0) x+S.indicator (fun _=>(1:ℝ)) x
  by_cases hx:x∈S
  · rw [indicator_of_mem hx,indicator_of_mem hx,Real.norm_of_nonneg (actual_london_coulomb_kernel_nonneg 0 x)]
    by_cases hu:x∈U
    · rw [indicator_of_mem hu];linarith
    · rw [indicator_of_notMem hu,zero_add]
      have H:1≤‖(0:E)-x‖:=by
        rw [show (0:E)-x=-x by abel,norm_neg]
        have hh:¬dist x (0:E)≤1:=fun h=>hu (mem_closedBall.mpr h)
        rw [dist_zero_right] at hh
        exact le_of_lt (lt_of_not_ge hh)
      exact inv_le_one_of_one_le₀ H
  · rw [indicator_of_notMem hx,norm_zero]
    by_cases hu:x∈U
    · rw [indicator_of_mem hu,indicator_of_notMem hx,add_zero]
      exact actual_london_coulomb_kernel_nonneg _ _
    · rw [indicator_of_notMem hu,indicator_of_notMem hx,zero_add]

def londonShiftedCoulomb (f:E→V)(x:E):V:=
  ∫z,londonCoulombKernel 0 z • f (x+z) ∂μ

def londonChargePotential (ρ:E→ℝ)(x:E):ℝ:=
  ∫z,ρ z*londonCoulombKernel x z ∂μ

theorem actual_london_charge_potential_shift (ρ:E→ℝ)(x:E):
    londonChargePotential μ ρ x=londonShiftedCoulomb μ ρ x:=by
  unfold londonChargePotential londonShiftedCoulomb
  rw [←integral_add_left_eq_self x (μ:=μ) (f:=fun z=>ρ z*londonCoulombKernel x z)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z=>by
    change ρ (x+z)*‖x-(x+z)‖⁻¹=‖(0:E)-z‖⁻¹*ρ (x+z)
    rw [show x-(x+z)=-z by abel,show (0:E)-z=-z by abel,mul_comm])

/-- Actual uniform local domination of the translated compact support,
used for both the scalar potential and its vector derivative. -/
theorem actual_london_shifted_kernel_dom
    (f:E→V){B R:ℝ}(hBound:∀v,‖f v‖≤B)
    (hSupp:∀v,R≤‖v‖→f v=0)(x u z:E)(hu:u∈ball x 1):
    ‖londonCoulombKernel 0 z • f (u+z)‖≤
      B*((closedBall (0:E) (R+‖x‖+2)).indicator (londonCoulombKernel 0) z):=by
  let S:=closedBall (0:E) (R+‖x‖+2)
  by_cases hz:z∈S
  · rw [indicator_of_mem hz,norm_smul,Real.norm_of_nonneg (actual_london_coulomb_kernel_nonneg 0 z),mul_comm B]
    exact mul_le_mul_of_nonneg_left (hBound _) (actual_london_coulomb_kernel_nonneg 0 z)
  · have H:R+‖x‖+2<‖z‖:=by
      have hn:¬dist z (0:E)≤R+‖x‖+2:=fun h=>hz (mem_closedBall.mpr h)
      rw [dist_zero_right] at hn
      exact lt_of_not_ge hn
    have hu':‖u-x‖<1:=by simpa [dist_eq_norm] using hu
    have Hu:‖u‖≤‖u-x‖+‖x‖:=by
      simpa only [sub_add_cancel] using norm_add_le (u-x) x
    have Hv:‖z‖≤‖u+z‖+‖u‖:=by
      simpa only [add_sub_cancel_left,norm_neg] using norm_sub_le (u+z) u
    rw [hSupp _ (by linarith only [H,hu',Hu,Hv]),smul_zero,norm_zero,indicator_of_notMem hz,mul_zero]

theorem actual_london_shifted_coulomb_integrable
    (hDim:Module.finrank ℝ E=3)(f:E→V)(hf:Continuous f)
    {B R:ℝ}(hBound:∀v,‖f v‖≤B)(hSupp:∀v,R≤‖v‖→f v=0)(x:E):
    Integrable (fun z=>londonCoulombKernel 0 z • f (x+z)) μ:=by
  have hM:Measurable (fun z=>londonCoulombKernel 0 z • f (x+z)):=
    (actual_london_coulomb_kernel_measurable (0:E)).smul (hf.comp (continuous_const.add continuous_id)).measurable
  apply ((actual_london_coulomb_ball_integrable μ hDim (R+‖x‖+2)).const_mul B).mono' hM.aestronglyMeasurable
  exact Eventually.of_forall (fun z=>actual_london_shifted_kernel_dom f hBound hSupp x x z (mem_ball_self zero_lt_one))

theorem actual_london_shifted_coulomb_continuous
    (hDim:Module.finrank ℝ E=3)(f:E→V)(hf:Continuous f)
    {B R:ℝ}(hBound:∀v,‖f v‖≤B)(hSupp:∀v,R≤‖v‖→f v=0):
    Continuous (londonShiftedCoulomb μ f):=by
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold ContinuousAt londonShiftedCoulomb
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z=>B*((closedBall (0:E) (R+‖x‖+2)).indicator (londonCoulombKernel 0) z)) ?_ ?_
    ((actual_london_coulomb_ball_integrable μ hDim _).const_mul B) ?_
  · apply Eventually.of_forall
    intro u
    exact ((actual_london_coulomb_kernel_measurable (0:E)).smul
      (hf.comp (continuous_const.add continuous_id)).measurable).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds x zero_lt_one] with u hu
    exact Eventually.of_forall (fun z=>actual_london_shifted_kernel_dom f hBound hSupp x u z hu)
  · apply Eventually.of_forall
    intro z
    exact ((continuous_const.smul (hf.comp (continuous_id.add continuous_const))).continuousAt).tendsto

#print axioms actual_london_coulomb_ball_integrable
#print axioms actual_london_charge_potential_shift
#print axioms actual_london_shifted_kernel_dom
#print axioms actual_london_shifted_coulomb_integrable
#print axioms actual_london_shifted_coulomb_continuous
end
end LondonLower

import LondonActualSoftNewtonIBP

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

theorem actual_london_newton_grad_source_norm_integrable
    (hDim:Module.finrank ℝ E=3)(gd:E→E)(hgd:Continuous gd)
    {C R:ℝ}(hgdB:∀y,‖gd y‖≤C)(hgdS:∀y,R≤‖y‖→gd y=0)(x:E):
    Integrable (fun y=>londonCoulombKernel x y*‖gd y‖) μ:=by
  have H:=actual_london_shifted_coulomb_integrable μ hDim (fun y=>‖gd y‖) hgd.norm (R:=R)
    (fun y=>by simpa using hgdB y) (fun y hy=>by simp [hgdS y hy]) x
  have H1:=H.comp_sub_right x
  convert H1 using 1
  funext y
  unfold londonCoulombKernel
  change ‖x-y‖⁻¹*‖gd y‖=‖(0:E)-(y-x)‖⁻¹*‖gd (x+(y-x))‖
  rw [show (0:E)-(y-x)=x-y by abel,show x+(y-x)=y by abel]

/-- Actual distributional first derivative of the point Coulomb
kernel on a genuine compact C¹ charge. Soft regularization plus
two real local singular dominations remove the previously supplied
point-kernel first weak identity. -/
theorem actual_london_point_kernel_first_weak
    (hDim:Module.finrank ℝ E=3)
    (ρ:E→ℝ)(gd:E→E)(hρ:Continuous ρ)(hgd:Continuous gd)
    (hD:∀y,HasFDerivAt ρ (innerSL ℝ (gd y)) y)
    (hρI:Integrable ρ μ)(hgdI:Integrable gd μ)
    {B C R:ℝ}(hB:0≤B)(hC:0≤C)
    (hρB:∀y,‖ρ y‖≤B)(hgdB:∀y,‖gd y‖≤C)
    (hρS:∀y,R≤‖y‖→ρ y=0)(hgdS:∀y,R≤‖y‖→gd y=0):
    LondonPointKernelFirstWeak μ ρ gd:=by
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  intro x
  let δ:=fun n:ℕ=>1/((n:ℝ)+1)
  have hd(n:ℕ):0<δ n:=by unfold δ;positivity
  have hn:∀ᵐ y ∂μ,y≠x:=by simp [ae_iff,measure_singleton]
  have hAi:=actual_london_newton_grad_source_norm_integrable μ hDim gd hgd hgdB hgdS x
  have hBi:Integrable (fun y=>(londonCoulombKernel x y)^2*‖ρ y‖) μ:=
    (actual_london_inverse_square_weighted_bound μ hDim ρ hρ hρI hB hρB x).1
  have HL:Tendsto (fun n=>∫y,londonSoftCoulomb (δ n) x y • gd y ∂μ) atTop
      (𝓝 (∫y,londonCoulombKernel x y • gd y ∂μ)):=by
    refine tendsto_integral_filter_of_dominated_convergence (fun y=>londonCoulombKernel x y*‖gd y‖) ?_ ?_ hAi ?_
    · exact Eventually.of_forall (fun n=>((actual_london_soft_newton_continuous (hd n) x).1.smul hgd).aestronglyMeasurable)
    · apply Eventually.of_forall
      intro n
      filter_upwards [hn] with y hy
      rw [norm_smul,Real.norm_of_nonneg (actual_london_soft_newton_bounds (hd n) x y).1]
      exact mul_le_mul_of_nonneg_right (((actual_london_soft_newton_bounds (hd n) x y).2.2.2 hy).1) (norm_nonneg _)
    · filter_upwards [hn] with y hy
      exact (actual_london_soft_newton_limit x y hy).1.smul_const _
  have HR:Tendsto (fun n=>∫y,ρ y • londonSoftNewtonGradient (δ n) x y ∂μ) atTop
      (𝓝 (∫y,ρ y • londonNewtonGradient x y ∂μ)):=by
    refine tendsto_integral_filter_of_dominated_convergence (fun y=>(londonCoulombKernel x y)^2*‖ρ y‖) ?_ ?_ hBi ?_
    · exact Eventually.of_forall (fun n=>(hρ.smul (actual_london_soft_newton_continuous (hd n) x).2).aestronglyMeasurable)
    · apply Eventually.of_forall
      intro n
      filter_upwards [hn] with y hy
      rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_right (((actual_london_soft_newton_bounds (hd n) x y).2.2.2 hy).2) (norm_nonneg _)
    · filter_upwards [hn] with y hy
      exact tendsto_const_nhds.smul (actual_london_soft_newton_limit x y hy).2
  have HE:(fun n=>∫y,londonSoftCoulomb (δ n) x y • gd y ∂μ)=
      fun n=>∫y,ρ y • londonSoftNewtonGradient (δ n) x y ∂μ:=by
    funext n
    exact actual_london_soft_newton_ibp μ ρ gd hρ hgd hD hρI hgdI hB hC (hd n) hρB hgdB hρS hgdS x
  rw [HE] at HL
  exact tendsto_nhds_unique HL HR

#print axioms actual_london_newton_grad_source_norm_integrable
#print axioms actual_london_point_kernel_first_weak
end
end LondonLower

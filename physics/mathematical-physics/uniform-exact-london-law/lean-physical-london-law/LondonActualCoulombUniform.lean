import LondonActualChargePotentialDerivative

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- Actual global scalar or vector convolution bound: the singular
unit-ball part is bounded by the physical Haar integral, and the
far kernel by one. No arbitrary cutoff or uniform density needed. -/
theorem actual_london_shifted_coulomb_uniform
    (hDim:Module.finrank ℝ E=3)(f:E→V)(hf:Continuous f)(hI:Integrable f μ)
    {B:ℝ}(hB:0≤B)(hBound:∀v,‖f v‖≤B)(x:E):
    Integrable (fun z=>londonCoulombKernel 0 z • f (x+z)) μ ∧
    ‖londonShiftedCoulomb μ f x‖≤
      B*(8/3:ℝ)*μ.real (closedBall (0:E) 1)+∫z,‖f z‖ ∂μ:=by
  let S:=closedBall (0:E) 1
  let F:=fun z=>londonCoulombKernel (0:E) z • f (x+z)
  let G:=fun z=>B*(S.indicator (londonCoulombKernel 0) z)+‖f (x+z)‖
  have hS:MeasurableSet S:=measurableSet_closedBall
  have hN:Integrable (S.indicator (londonCoulombKernel 0)) μ:=
    (integrable_indicator_iff hS).mpr (actual_london_unit_coulomb_integrable μ hDim 0)
  have hT:Integrable (fun z=>f (x+z)) μ:=by
    simpa only [Function.comp_def,add_comm x] using hI.comp_add_right x
  have hG:Integrable G μ:=(hN.const_mul B).add hT.norm
  have hF:Measurable F:=(actual_london_coulomb_kernel_measurable (0:E)).smul
    (hf.comp (continuous_const.add continuous_id)).measurable
  have hD(z:E):‖F z‖≤G z:=by
    unfold F G
    rw [norm_smul,Real.norm_of_nonneg (actual_london_coulomb_kernel_nonneg 0 z)]
    by_cases hz:z∈S
    · rw [indicator_of_mem hz]
      have H:=mul_le_mul_of_nonneg_left (hBound (x+z)) (actual_london_coulomb_kernel_nonneg (0:E) z)
      linarith only [H,norm_nonneg (f (x+z))]
    · rw [indicator_of_notMem hz,mul_zero,zero_add]
      have hy:1≤‖(0:E)-z‖:=by
        rw [show (0:E)-z=-z by abel,norm_neg]
        have hh:¬dist z (0:E)≤1:=fun H=>hz (mem_closedBall.mpr H)
        rw [dist_zero_right] at hh
        exact le_of_lt (lt_of_not_ge hh)
      have hK:londonCoulombKernel (0:E) z≤1:=inv_le_one_of_one_le₀ hy
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (norm_nonneg (f (x+z)))
  have hFi:Integrable F μ:=hG.mono' hF.aestronglyMeasurable (Eventually.of_forall hD)
  refine ⟨hFi,?_⟩
  have HB:=integral_mono hFi.norm hG hD
  unfold G at HB
  rw [integral_add (hN.const_mul B) hT.norm,integral_const_mul,integral_indicator hS,
      integral_add_left_eq_self x (μ:=μ) (f:=fun z=>‖f z‖)] at HB
  have H:=mul_le_mul_of_nonneg_left (actual_london_unit_coulomb_real μ hDim (0:E)) hB
  change ‖∫z,F z ∂μ‖≤_
  exact (norm_integral_le_integral_norm F).trans (HB.trans (by linarith only [H]))

#print axioms actual_london_shifted_coulomb_uniform
end
end LondonLower

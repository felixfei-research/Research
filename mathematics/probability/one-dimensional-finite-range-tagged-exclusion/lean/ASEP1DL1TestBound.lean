import ASEP1DClipWeakLimit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem boundedTest_integrable {α:Type*} [MeasurableSpace α] (μ:Measure α) (u f:α→ℝ)
    (hu:Integrable u μ) (hf:Measurable f) (C:ℝ) (hC:∀x,|f x|≤C):
    Integrable (fun x=>f x*u x) μ:=by
  simpa only [mul_comm] using hu.bdd_mul hf.stronglyMeasurable.aestronglyMeasurable ⟨C,fun x=>by rw [Real.norm_eq_abs];exact hC x⟩
theorem boundedTest_diff_bound {α:Type*} [MeasurableSpace α] (μ:Measure α) (u v f:α→ℝ)
    (hu:Integrable u μ) (hv:Integrable v μ) (hf:Measurable f) (C:ℝ) (hC:∀x,|f x|≤C):
    |(∫x,f x*u x∂μ)-(∫x,f x*v x∂μ)|≤C*(∫x,|u x-v x|∂μ):=by
  rw [←integral_sub (boundedTest_integrable μ u f hu hf C hC) (boundedTest_integrable μ v f hv hf C hC),←Real.norm_eq_abs]
  rw [←integral_const_mul]
  apply norm_integral_le_of_norm_le ((hu.sub hv).abs.const_mul C)
  apply Eventually.of_forall
  intro x
  change ‖f x*u x-f x*v x‖≤C*|u x-v x|
  rw [←mul_sub,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)
theorem LpOne_dist_integral {α:Type*} [MeasurableSpace α] (μ:Measure α) (u v:Lp ℝ 1 μ):
    dist u v=∫x,|u x-v x|∂μ:=by
  rw [dist_eq_norm]
  let h:MemLp ((u:α→ℝ)-(v:α→ℝ)) 1 μ:=(Lp.memLp u).sub (Lp.memLp v)
  have E:h.toLp _=u-v:=by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp h,Lp.coeFn_sub u v] with x hx hy
    exact hx.trans hy.symm
  rw [←E,actualPalmRealLpOneIntegral]
  rfl
theorem boundedTest_LpOne_tendsto {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    (U:ℕ→Lp ℝ 1 μ) (u:Lp ℝ 1 μ) (hU:Tendsto U atTop (𝓝 u))
    (f:α→ℝ) (hf:Measurable f) (C:ℝ) (hC:∀x,|f x|≤C):
    Tendsto (fun n=>∫x,f x*U n x∂μ) atTop (𝓝 (∫x,f x*u x∂μ)):=by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have e(n:ℕ):dist (∫x,f x*U n x∂μ) (∫x,f x*u x∂μ)≤C*dist (U n) u:=by
    rw [Real.dist_eq,LpOne_dist_integral]
    exact boundedTest_diff_bound μ _ _ f ((Lp.memLp (U n)).integrable (by norm_num)) ((Lp.memLp u).integrable (by norm_num)) hf C hC
  have H:=((tendsto_iff_dist_tendsto_zero.mp hU).const_mul C)
  simp only [mul_zero] at H
  exact squeeze_zero (fun _=>dist_nonneg) e H
#print axioms boundedTest_integrable
#print axioms boundedTest_diff_bound
#print axioms LpOne_dist_integral
#print axioms boundedTest_LpOne_tendsto
end
end ASEP1D

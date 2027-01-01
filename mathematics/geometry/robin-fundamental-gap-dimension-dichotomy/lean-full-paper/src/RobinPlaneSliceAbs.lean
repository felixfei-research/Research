import RobinPlaneFubini
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal InnerProductSpace Topology
namespace RobinFull
set_option maxHeartbeats 600000
theorem planar_zero_norm (K : Region 2) (F : Point 2→ℝ) (z : ℝ×ℝ) :
    |planarZeroFunc K F z|=planarZeroFunc K (fun x=>|F x|) z := by
  unfold planarZeroFunc
  rw [Function.comp_apply,Function.comp_apply]
  by_cases hz : robinPlaneCLE.symm z∈K.carrier
  · rw [indicator_of_mem hz,indicator_of_mem hz]
  · rw [indicator_of_notMem hz,indicator_of_notMem hz,abs_zero]
theorem planar_slice_abs_bound (K : Region 2) {F : Point 2→ℝ} (hF : Integrable F (BulkMeasure K.carrier)) :
    (∫ x,|planarSliceIntegral K F x|)≤∫ z,|F z| ∂BulkMeasure K.carrier := by
  have hI : Integrable (planarZeroFunc K (fun z=>|F z|)) volume :=
    planar_zero_func_integrable K hF.norm
  have hR : Integrable (fun x=>∫ y : ℝ,planarZeroFunc K (fun z=>|F z|) (x,y)) volume := hI.integral_prod_left
  rw [←planar_zero_func_integral K (fun z=>|F z|)]
  change (∫ x,|planarSliceIntegral K F x|)≤∫ z,planarZeroFunc K (fun z=>|F z|) z ∂(volume:Measure ℝ).prod volume
  rw [integral_prod _ hI]
  apply integral_mono_ae (planar_slice_integrable K hF).norm hR
  filter_upwards with x
  have H := norm_integral_le_integral_norm (μ:=(volume:Measure ℝ)) (fun y : ℝ=>planarZeroFunc K F (x,y))
  simpa only [Real.norm_eq_abs,planarSliceIntegral,planar_zero_norm] using H
#print axioms planar_zero_norm
#print axioms planar_slice_abs_bound
end RobinFull

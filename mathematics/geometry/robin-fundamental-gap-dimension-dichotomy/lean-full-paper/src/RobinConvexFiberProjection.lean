import RobinConvexFiberVariance
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology Interval
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1100000
theorem convex_fiber_remainder_memLp (K : Region 2) {f : Point 2→ℝ}
    (hm : Measurable f) (hf : MemLp f 2 (BulkMeasure K.carrier)) :
    MemLp (convexFiberRemainder K f) 2 (BulkMeasure K.carrier) := by
  let R:=convexFiberRemainder K f
  let F:=planarZeroFunc K (fun z=>R z^2)
  have hMeas : Measurable F:=
    (((convex_fiber_remainder_measurable K hm).pow_const 2).indicator K.open_carrier.measurableSet).comp robinPlaneCLE.symm.continuous.measurable
  have hProd : Integrable F ((volume:Measure ℝ).prod volume) := by
    apply (integrable_prod_iff hMeas.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [convex_fiber_l2_ae K hm hf] with x hF
      change Integrable (fun y=>planarZeroFunc K (fun z=>R z^2) (x,y)) volume
      rw [convex_fiber_zero_func,integrable_indicator_iff (convex_open_fiber_open K x).measurableSet]
      exact (convex_fiber_remainder_at K x hF).1.integrable_sq
    · have hI:=planar_slice_integrable K hf.integrable_sq
      apply hI.mono' (StronglyMeasurable.integral_prod_right (ν:=volume) (f:=fun x y=>‖F (x,y)‖) hMeas.norm.stronglyMeasurable).aestronglyMeasurable
      filter_upwards [convex_fiber_l2_ae K hm hf] with x hF
      have hN : (fun y=>‖F (x,y)‖)=fun y=>F (x,y) := by
        funext y
        rw [Real.norm_eq_abs,abs_of_nonneg]
        change 0≤K.carrier.indicator (fun z=>R z^2) (planeCart x y)
        exact indicator_nonneg (fun _ _=>sq_nonneg _) _
      rw [hN,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun y=>by
        change 0≤K.carrier.indicator (fun z=>R z^2) (planeCart x y)
        exact indicator_nonneg (fun _ _=>sq_nonneg _) _))]
      change planarSliceIntegral K (fun z=>R z^2) x≤planarSliceIntegral K (fun z=>f z^2) x
      rw [convex_fiber_integral,convex_fiber_integral]
      exact (convex_fiber_remainder_at K x hF).2
  have hProd' : Integrable F (volume:Measure (ℝ×ℝ)) := hProd
  have hInd : Integrable (K.carrier.indicator (fun z=>R z^2)) volume :=
    ((euclideanCoordinates_volumePreserving.symm euclideanCoordinates).integrable_comp_emb
      euclideanCoordinates.symm.measurableEmbedding).mp hProd'
  exact (memLp_two_iff_integrable_sq ((convex_fiber_remainder_measurable K hm).aestronglyMeasurable)).mpr
    ((integrable_indicator_iff K.open_carrier.measurableSet).mp hInd)
theorem convex_fiber_remainder_contract (K : Region 2) {f : Point 2→ℝ}
    (hm : Measurable f) (hf : MemLp f 2 (BulkMeasure K.carrier)) :
    (∫ z,(convexFiberRemainder K f z)^2 ∂BulkMeasure K.carrier)≤∫ z,f z^2 ∂BulkMeasure K.carrier := by
  let R:=convexFiberRemainder K f
  have hR:= (convex_fiber_remainder_memLp K hm hf).integrable_sq
  rw [←planar_zero_func_integral,←planar_zero_func_integral]
  change (∫ z,planarZeroFunc K (fun z=>R z^2) z ∂((volume:Measure ℝ).prod volume))≤
    ∫ z,planarZeroFunc K (fun z=>f z^2) z ∂((volume:Measure ℝ).prod volume)
  rw [integral_prod _ (planar_zero_func_integrable K hR),integral_prod _ (planar_zero_func_integrable K hf.integrable_sq)]
  apply integral_mono_ae (planar_slice_integrable K hR) (planar_slice_integrable K hf.integrable_sq)
  filter_upwards [convex_fiber_l2_ae K hm hf] with x hF
  change planarSliceIntegral K (fun z=>R z^2) x≤planarSliceIntegral K (fun z=>f z^2) x
  rw [convex_fiber_integral,convex_fiber_integral]
  exact (convex_fiber_remainder_at K x hF).2
#print axioms convex_fiber_remainder_memLp
#print axioms convex_fiber_remainder_contract
end RobinFull

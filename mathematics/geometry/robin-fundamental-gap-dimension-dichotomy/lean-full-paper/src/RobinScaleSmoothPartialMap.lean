import RobinScaleGraphOperators
import RobinScaleGenericSmoothPull
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 600000

theorem scale_smooth_partial_map (K : Region dim) (a : ℝ) (ha : 0<a) {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) (i : Fin dim) :
    a⁻¹ • scaleBulkPull K a ha (partialMap K.carrier i (regionJet K f hf)) =
      partialMap (scaledRegion K a ha).carrier i (regionJet (scaledRegion K a ha) (scaleSmoothFun a f) (scale_smooth_contDiff a hf)) := by
  let D := scaledRegion K a ha
  let g := scaleSmoothFun a f
  let h := (fun z : Point dim=>bulkPartial i f (a⁻¹•z))
  have hg : ContDiff ℝ 1 g := scale_smooth_contDiff a hf
  have hm : Measurable (fun z : Point dim=>a⁻¹•z) := measurable_const_smul _
  have hmap := scale_bulk_inverse_measure K a ha
  have hcont : Continuous h := (partial_continuous hf i).comp (continuous_const_smul _)
  have h1 : MemLp (bulkPartial i f) 2 (BulkMeasure K.carrier) :=
    cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet (partial_continuous hf i)
  have h2 : MemLp h 2 (BulkMeasure D.carrier) :=
    cont_memLp_bounded_region D.compactClosure subset_closure D.open_carrier.measurableSet hcont
  have h3 : MemLp (bulkPartial i g) 2 (BulkMeasure D.carrier) :=
    cont_memLp_bounded_region D.compactClosure subset_closure D.open_carrier.measurableSet (partial_continuous hg i)
  rw [regionJet_partial,regionJet_partial]
  change a⁻¹ • measurePullCLM (BulkMeasure K.carrier) (BulkMeasure D.carrier)
    (fun z=>a⁻¹•z) hm (pow_nonneg ha.le dim) hmap (h1.toLp (bulkPartial i f))=h3.toLp (bulkPartial i g)
  rw [measure_pull_toLp _ _ _ hm (pow_nonneg ha.le dim) hmap h1 h2 (ae_of_all _ fun z=>rfl)]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (a⁻¹) (h2.toLp h),h2.coeFn_toLp,h3.coeFn_toLp] with z h0 h1z h3z
  rw [h0,Pi.smul_apply,h1z,smul_eq_mul,h3z]
  have H := scale_smooth_partial a ha hf (a⁻¹•z) i
  rw [smul_inv_smul₀ ha.ne'] at H
  exact H.symm
#print axioms scale_smooth_partial_map
end RobinFull

import RobinScaleGraphOperators
import RobinScaleGenericSmoothPull
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 500000

theorem scale_smooth_mass_map (K : Region dim) (a : ℝ) (ha : 0<a) {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) :
    scaleBulkPull K a ha (massMap K.carrier (regionJet K f hf)) =
      massMap (scaledRegion K a ha).carrier (regionJet (scaledRegion K a ha) (scaleSmoothFun a f) (scale_smooth_contDiff a hf)) := by
  let D := scaledRegion K a ha
  let g := scaleSmoothFun a f
  have hg : ContDiff ℝ 1 g := scale_smooth_contDiff a hf
  have hm : Measurable (fun z : Point dim=>a⁻¹•z) := measurable_const_smul _
  have hmap := scale_bulk_inverse_measure K a ha
  have h1 : MemLp f 2 (BulkMeasure K.carrier) :=
    cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet hf.continuous
  have h2 : MemLp g 2 (BulkMeasure D.carrier) :=
    cont_memLp_bounded_region D.compactClosure subset_closure D.open_carrier.measurableSet hg.continuous
  rw [regionJet_mass,regionJet_mass]
  change measurePullCLM (BulkMeasure K.carrier) (BulkMeasure D.carrier)
    (fun z=>a⁻¹•z) hm (pow_nonneg ha.le dim) hmap (h1.toLp f)=h2.toLp g
  exact measure_pull_toLp _ _ _ hm (pow_nonneg ha.le dim) hmap h1 h2 (ae_of_all _ fun z=>rfl)
#print axioms scale_smooth_mass_map
end RobinFull

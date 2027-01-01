import RobinMulSmoothLp
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 600000
theorem bulk_partial_product {f g : Point dim→ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (z : Point dim) (i : Fin dim) :
    bulkPartial i (fun z=>f z*g z) z = f z*bulkPartial i g z+bulkPartial i f z*g z := by
  unfold bulkPartial
  change fderiv ℝ (f*g) z _ = _
  rw [fderiv_mul (hf.differentiable (by norm_num)).differentiableAt (hg.differentiable (by norm_num)).differentiableAt]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem mul_smooth_partial_map (K : Region dim) (m : SmoothMultiplier dim) {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) (i : Fin dim) :
    mulBulkMass K m (partialMap K.carrier i (regionJet K f hf))+
      mulBulkDerivative K m i (massMap K.carrier (regionJet K f hf))=
      partialMap K.carrier i (regionJet K (fun z=>m.f z*f z) (m.diff.mul hf)) := by
  let g := fun z=>m.f z*f z
  let v := fun z=>m.f z*bulkPartial i f z
  let w := fun z=>bulkPartial i m.f z*f z
  have hg : ContDiff ℝ 1 g := m.diff.mul hf
  have hF : MemLp f 2 (BulkMeasure K.carrier) :=
    cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet hf.continuous
  have hP : MemLp (bulkPartial i f) 2 (BulkMeasure K.carrier) :=
    cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet (partial_continuous hf i)
  have hv : MemLp v 2 (BulkMeasure K.carrier) :=
    cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet (m.diff.continuous.mul (partial_continuous hf i))
  have hw : MemLp w 2 (BulkMeasure K.carrier) :=
    cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet ((partial_continuous m.diff i).mul hf.continuous)
  have hG : MemLp (bulkPartial i g) 2 (BulkMeasure K.carrier) :=
    cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet (partial_continuous hg i)
  have h1 : mulBulkMass K m (hP.toLp (bulkPartial i f))=hv.toLp v :=
    robin_mul_toLp _ m.f m.diff.continuous.aestronglyMeasurable m.C m.nonneg
      (Eventually.of_forall m.bound) hP hv (ae_of_all _ fun z=>rfl)
  have h2 : mulBulkDerivative K m i (hF.toLp f)=hw.toLp w :=
    robin_mul_toLp _ (bulkPartial i m.f) (partial_continuous m.diff i).aestronglyMeasurable m.C m.nonneg
      (Eventually.of_forall (m.gradBound i)) hF hw (ae_of_all _ fun z=>rfl)
  rw [regionJet_partial,regionJet_mass,regionJet_partial,h1,h2]
  exact robin_mul_add_toLp _ hv hw hG (ae_of_all _ fun z=>(bulk_partial_product m.diff hf z i).symm)
#print axioms bulk_partial_product
#print axioms mul_smooth_partial_map
end RobinFull

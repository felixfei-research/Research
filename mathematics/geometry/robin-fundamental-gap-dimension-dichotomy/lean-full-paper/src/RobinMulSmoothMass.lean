import RobinMulSmoothLp
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 600000
theorem mul_smooth_mass_map (K : Region dim) (m : SmoothMultiplier dim) {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) :
    mulBulkMass K m (massMap K.carrier (regionJet K f hf))=
      massMap K.carrier (regionJet K (fun z=>m.f z*f z) (m.diff.mul hf)) := by
  let g := fun z=>m.f z*f z
  have hg : ContDiff ℝ 1 g := m.diff.mul hf
  have h1 : MemLp f 2 (BulkMeasure K.carrier) :=
    cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet hf.continuous
  have h2 : MemLp g 2 (BulkMeasure K.carrier) :=
    cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet hg.continuous
  rw [regionJet_mass,regionJet_mass]
  exact robin_mul_toLp _ m.f m.diff.continuous.aestronglyMeasurable m.C m.nonneg
    (Eventually.of_forall m.bound) h1 h2 (ae_of_all _ fun z=>rfl)
#print axioms mul_smooth_mass_map
end RobinFull

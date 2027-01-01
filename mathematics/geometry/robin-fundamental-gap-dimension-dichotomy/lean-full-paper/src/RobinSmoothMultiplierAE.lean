import RobinFluxCancellation
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal InnerProductSpace Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 800000
theorem smooth_mul_mass_ae (K : Region dim) (m : SmoothMultiplier dim) (u : H1 K) :
    (fun z=>H1Mass K (mulH1 K m u) z)=ᵐ[BulkMeasure K.carrier] fun z=>m.f z*H1Mass K u z := by
  rw [mul_H1_mass_map]
  exact robin_mul_ae (BulkMeasure K.carrier) m.f m.diff.continuous.aestronglyMeasurable m.C m.nonneg (Eventually.of_forall m.bound) (H1Mass K u)
theorem smooth_mul_partial_ae (K : Region dim) (m : SmoothMultiplier dim) (u : H1 K) (i : Fin dim) :
    (fun z=>partialMap K.carrier i (mulH1 K m u).val z)=ᵐ[BulkMeasure K.carrier]
      fun z=>m.f z*partialMap K.carrier i u.val z+bulkPartial i m.f z*H1Mass K u z := by
  rw [mul_H1_partial_map]
  filter_upwards [Lp.coeFn_add (mulBulkMass K m (partialMap K.carrier i u.val)) (mulBulkDerivative K m i (massMap K.carrier u.val)),
    robin_mul_ae (BulkMeasure K.carrier) m.f m.diff.continuous.aestronglyMeasurable m.C m.nonneg (Eventually.of_forall m.bound) (partialMap K.carrier i u.val),
    robin_mul_ae (BulkMeasure K.carrier) (bulkPartial i m.f) (partial_continuous m.diff i).aestronglyMeasurable m.C m.nonneg
      (Eventually.of_forall (m.gradBound i)) (massMap K.carrier u.val)] with z h1 h2 h3
  exact h1.trans (congrArg₂ (·+·) h2 h3)
theorem smooth_mul_trace_ae (K : CenteredRegion dim) (m : SmoothMultiplier dim) (u : H1 K.region) :
    (fun z=>H1Trace K (mulH1 K.region m u) z)=ᵐ[surfaceMeasure K] fun z=>m.f z*H1Trace K u z := by
  rw [mul_H1_trace]
  exact robin_mul_ae (surfaceMeasure K) m.f m.diff.continuous.aestronglyMeasurable m.C m.nonneg (Eventually.of_forall m.bound) (H1Trace K u)
theorem smooth_mul_double_mass_ae (K : Region dim) (m : SmoothMultiplier dim) (u : H1 K) :
    (fun z=>H1Mass K (mulH1 K m (mulH1 K m u)) z)=ᵐ[BulkMeasure K.carrier] fun z=>m.f z^2*H1Mass K u z := by
  filter_upwards [smooth_mul_mass_ae K m (mulH1 K m u),smooth_mul_mass_ae K m u] with z h1 h2
  rw [h1,h2]
  ring
theorem smooth_mul_double_partial_ae (K : Region dim) (m : SmoothMultiplier dim) (u : H1 K) (i : Fin dim) :
    (fun z=>partialMap K.carrier i (mulH1 K m (mulH1 K m u)).val z)=ᵐ[BulkMeasure K.carrier]
      fun z=>m.f z^2*partialMap K.carrier i u.val z+2*m.f z*bulkPartial i m.f z*H1Mass K u z := by
  filter_upwards [smooth_mul_partial_ae K m (mulH1 K m u) i,smooth_mul_partial_ae K m u i,smooth_mul_mass_ae K m u] with z h1 h2 h3
  rw [h1,h2,h3]
  ring
theorem smooth_mul_double_trace_ae (K : CenteredRegion dim) (m : SmoothMultiplier dim) (u : H1 K.region) :
    (fun z=>H1Trace K (mulH1 K.region m (mulH1 K.region m u)) z)=ᵐ[surfaceMeasure K] fun z=>m.f z^2*H1Trace K u z := by
  filter_upwards [smooth_mul_trace_ae K m (mulH1 K.region m u),smooth_mul_trace_ae K m u] with z h1 h2
  rw [h1,h2]
  ring
#print axioms smooth_mul_mass_ae
#print axioms smooth_mul_partial_ae
#print axioms smooth_mul_trace_ae
#print axioms smooth_mul_double_mass_ae
#print axioms smooth_mul_double_partial_ae
#print axioms smooth_mul_double_trace_ae
end RobinFull

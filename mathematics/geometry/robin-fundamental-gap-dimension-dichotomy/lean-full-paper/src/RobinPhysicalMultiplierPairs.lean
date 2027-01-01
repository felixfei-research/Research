import RobinMultiplierPair
import RobinMulTraceH1
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal InnerProductSpace Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 600000
theorem mul_bulk_mass_inner (K : Region dim) (m : SmoothMultiplier dim) (u v : BulkL2 K.carrier) :
    ⟪u,mulBulkMass K m v⟫_ℝ=∫ z,m.f z*u z*v z ∂BulkMeasure K.carrier :=
  robin_mul_inner _ m.f m.diff.continuous.aestronglyMeasurable m.C m.nonneg (Eventually.of_forall m.bound) u v
theorem mul_bulk_partial_inner (K : Region dim) (m : SmoothMultiplier dim) (i : Fin dim) (u v : BulkL2 K.carrier) :
    ⟪u,mulBulkDerivative K m i v⟫_ℝ=∫ z,bulkPartial i m.f z*u z*v z ∂BulkMeasure K.carrier :=
  robin_mul_inner _ (bulkPartial i m.f) (partial_continuous m.diff i).aestronglyMeasurable m.C m.nonneg (Eventually.of_forall (m.gradBound i)) u v
theorem mul_bulk_mass_inner_swap (K : Region dim) (m : SmoothMultiplier dim) (u v : BulkL2 K.carrier) :
    ⟪u,mulBulkMass K m v⟫_ℝ=⟪v,mulBulkMass K m u⟫_ℝ :=
  robin_mul_inner_swap _ m.f m.diff.continuous.aestronglyMeasurable m.C m.nonneg (Eventually.of_forall m.bound) u v
theorem mul_trace_inner_swap (K : CenteredRegion dim) (m : SmoothMultiplier dim) (u v : TraceL2 K) :
    ⟪u,mulTraceValue K m v⟫_ℝ=⟪v,mulTraceValue K m u⟫_ℝ :=
  robin_mul_inner_swap _ m.f m.diff.continuous.aestronglyMeasurable m.C m.nonneg (Eventually.of_forall m.bound) u v
#print axioms mul_bulk_mass_inner
#print axioms mul_bulk_partial_inner
#print axioms mul_bulk_mass_inner_swap
#print axioms mul_trace_inner_swap
end RobinFull

import RobinScaleGraphOperators
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem scale_bulk_pull_norm_sq (K : Region dim) (a : ℝ) (ha : 0<a) (u : BulkL2 K.carrier) :
    ‖scaleBulkPull K a ha u‖^2=a^dim*‖u‖^2 := by
  exact measure_pull_norm_sq _ _ _ (measurable_const_smul _) (pow_nonneg ha.le dim)
    (scale_bulk_inverse_measure K a ha) u

#print axioms scale_bulk_pull_norm_sq
end RobinFull

import RobinScaleBulkEnergy
import RobinScaleGraphMap
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 600000
theorem scale_graph_norm_lower (K : Region dim) (a : ℝ) (ha : 0<a) (u : BulkGraph K.carrier) :
    min (a^dim) (a^dim*a⁻¹^2)*‖u‖^2≤‖scaleBulkGraph K a ha u‖^2 := by
  rw [bulk_graph_norm_sq K.carrier u,bulk_graph_norm_sq (scaledRegion K a ha).carrier (scaleBulkGraph K a ha u)]
  rw [scale_graph_mass_sq]
  simp_rw [scale_graph_partial_sq]
  rw [mul_add,←Finset.mul_sum]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  · 
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Finset.sum_nonneg fun _ _=>sq_nonneg _)
#print axioms scale_graph_norm_lower
end RobinFull

import RobinScaleGraphNorm
import RobinScaleTraceSmooth
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem scale_graph_antilip (K : Region dim) (a : ℝ) (ha : 0<a) :
    AntilipschitzWith ⟨(Real.sqrt (min (a^dim) (a^dim*a⁻¹^2)))⁻¹,by positivity⟩ (scaleBulkGraph K a ha) := by
  let c := min (a^dim) (a^dim*a⁻¹^2)
  have hc : 0<c := lt_min (by positivity) (by positivity)
  have hs : 0<Real.sqrt c := Real.sqrt_pos.2 hc
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  change ‖x-y‖≤(Real.sqrt c)⁻¹*‖scaleBulkGraph K a ha (x-y)‖
  have H := scale_graph_norm_lower K a ha (x-y)
  change c*‖x-y‖^2≤_ at H
  apply (le_inv_mul_iff₀ hs).2
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,Real.sq_sqrt hc.le]
  exact H
#print axioms scale_graph_antilip
end RobinFull

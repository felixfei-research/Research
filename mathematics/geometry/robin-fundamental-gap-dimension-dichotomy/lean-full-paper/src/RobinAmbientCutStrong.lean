import RobinAmbientCutConvergence
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 600000
theorem ambient_cut_strong (A : Region dim) (D : ℕ→Region dim) (D₀ : Region dim)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator D₀ z)))
    (u : ℕ→BulkL2 A.carrier) (v : BulkL2 A.carrier) (h : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n=>ambientCut (D n) A (u n)) atTop (𝓝 (ambientCut D₀ A v)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp h
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (ambient_cut_fixed_strong A D D₀ hD v)
  have h3 := h1.add h2
  simp only [add_zero] at h3
  apply squeeze_zero_norm (fun n=>?_ ) h3
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have H := norm_sub_le_norm_sub_add_norm_sub (ambientCut (D n) A (u n)) (ambientCut (D n) A v) (ambientCut D₀ A v)
  rw [←map_sub] at H
  exact H.trans (add_le_add_right (ambient_cut_norm (D n) A (u n-v)) _)
#print axioms ambient_cut_strong
end RobinFull

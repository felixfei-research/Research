import RobinTraceCompact
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
set_option maxHeartbeats 850000
theorem Lp_uniform_error_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (u : ℕ→Lp ℝ 2 μ) (v : Lp ℝ 2 μ) (δ : ℕ→ℝ)
    (hδ : ∀ n,0≤δ n) (hLim : Tendsto δ atTop (𝓝 0))
    (hE : ∀ n,∀ᵐ x ∂μ,|u n x-v x| ≤δ n) :
    Tendsto u atTop (𝓝 v) := by
  have H : Tendsto (fun n=>‖u n-v‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun n=>norm_nonneg _) _ (show Tendsto (fun n=>(measureUnivNNReal μ:ℝ)^((2:ENNReal).toReal⁻¹)*δ n) atTop (𝓝 0) from by simpa using hLim.const_mul _)
    intro n
    apply Lp.norm_le_of_ae_bound (hδ n)
    filter_upwards [hE n,Lp.coeFn_sub (u n) v] with x hx h
    rw [h,Pi.sub_apply,Real.norm_eq_abs]
    exact hx
  exact tendsto_iff_norm_sub_tendsto_zero.mpr H
#print axioms Lp_uniform_error_tendsto
end RobinFull

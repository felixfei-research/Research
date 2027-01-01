import RobinMulLpConvergence
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
set_option maxHeartbeats 900000
variable {X:Type*} [MeasurableSpace X]
theorem variable_mul_strong (μ:Measure X) (a:ℕ→X→ℝ) (b:X→ℝ)
    (ha:∀ n,AEStronglyMeasurable (a n) μ) (hb:AEStronglyMeasurable b μ)
    {C:ℝ} (hC:0≤C) (hA:∀ n,∀ᵐ z ∂μ,|a n z|≤C) (hB:∀ᵐ z ∂μ,|b z|≤C)
    (h:∀ᵐ z ∂μ,Tendsto (fun n=>a n z) atTop (𝓝 (b z)))
    (u:ℕ→Lp ℝ 2 μ) (v:Lp ℝ 2 μ) (hU:Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n=>robinMulLp μ (a n) (ha n) C hC (hA n) (u n)) atTop (𝓝 (robinMulLp μ b hb C hC hB v)) := by
  let T (n:ℕ):=robinMulCLM μ (a n) (ha n) C hC (hA n)
  let V:=robinMulLp μ b hb C hC hB v
  have hF:=robin_mul_Lp_tendsto μ a b ha hb C hC hA hB h v
  change Tendsto (fun n=>T n v) atTop (𝓝 V) at hF
  have hD:Tendsto (fun n=>T n (u n)-T n v) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n=>norm_nonneg _) _ (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hU).const_mul C)
    intro n
    rw [←map_sub]
    exact robin_mul_norm_le μ (a n) (ha n) C hC (hA n) (u n-v)
  have HH:=hD.add hF
  simpa only [sub_add_cancel,zero_add] using HH
#print axioms variable_mul_strong
end RobinFull

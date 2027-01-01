import RobinBoundedMulLp
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal InnerProductSpace Topology
namespace RobinFull
variable {X : Type*} [MeasurableSpace X]
theorem robin_mul_inner (m : Measure X) (c : X→ℝ) (hc : AEStronglyMeasurable c m) (C : ℝ) (hC : 0≤C)
    (h : ∀ᵐ z ∂m,|c z|≤C) (u v : Lp ℝ 2 m) :
    ⟪u,robinMulCLM m c hc C hC h v⟫_ℝ=∫ z,c z*u z*v z ∂m := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [robin_mul_ae m c hc C hC h v] with z hz
  change ⟪u z,robinMulLp m c hc C hC h v z⟫_ℝ=_
  rw [hz]
  change (c z*v z)*u z=_
  ring
theorem robin_mul_inner_swap (m : Measure X) (c : X→ℝ) (hc : AEStronglyMeasurable c m) (C : ℝ) (hC : 0≤C)
    (h : ∀ᵐ z ∂m,|c z|≤C) (u v : Lp ℝ 2 m) :
    ⟪u,robinMulCLM m c hc C hC h v⟫_ℝ=⟪v,robinMulCLM m c hc C hC h u⟫_ℝ := by
  rw [robin_mul_inner,robin_mul_inner]
  apply integral_congr_ae
  exact ae_of_all _ fun z=>by ring
#print axioms robin_mul_inner
#print axioms robin_mul_inner_swap
end RobinFull

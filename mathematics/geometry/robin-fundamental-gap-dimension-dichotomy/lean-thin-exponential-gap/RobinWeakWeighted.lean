import RobinThinWeights

open Set Filter MeasureTheory
open scoped Topology
namespace RobinThin

noncomputable def robinSquareMass {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (ψ w : P→ℝ) : ℝ := ∫ z, (w z*ψ z)^2 ∂μ

noncomputable def robinWeakProductBulk {P : Type*} (ψ gx gy w w' : P→ℝ) (z : P) : ℝ :=
  (w z)^2*((gx z)^2+(gy z)^2)+2*w z*w' z*ψ z*gx z

noncomputable def robinWeightedGradient {P : Type*} (ψ gx gy w w' : P→ℝ) (z : P) : ℝ :=
  (w z*gx z+w' z*ψ z)^2+(w z*gy z)^2

noncomputable def robinWeightedForm {P : Type*} [MeasurableSpace P]
    (μ σ : Measure P) (b : ℝ) (ψ traceψ gx gy w w' : P→ℝ) : ℝ :=
  (∫ z,robinWeightedGradient ψ gx gy w w' z ∂μ)+b*(∫ z,(w z*traceψ z)^2 ∂σ)

structure RobinWeightAdmissible {P : Type*} [MeasurableSpace P] (μ σ : Measure P)
    (b E : ℝ) (ψ traceψ gx gy w w' : P→ℝ) : Prop where
  bulk : Integrable (robinWeakProductBulk ψ gx gy w w') μ
  defect : Integrable (fun z => (w' z*ψ z)^2) μ
  mass : Integrable (fun z => (w z*ψ z)^2) μ
  trace : Integrable (fun z => (w z*traceψ z)^2) σ
  weak : (∫ z,robinWeakProductBulk ψ gx gy w w' z ∂μ)+b*(∫ z,(w z*traceψ z)^2 ∂σ)
           = E*robinSquareMass μ ψ w

theorem robin_weighted_ground_identity {P : Type*} [MeasurableSpace P] {μ σ : Measure P}
    {b E : ℝ} {ψ traceψ gx gy w w' : P→ℝ}
    (h : RobinWeightAdmissible μ σ b E ψ traceψ gx gy w w') :
    robinWeightedForm μ σ b ψ traceψ gx gy w w' - E*robinSquareMass μ ψ w =
      ∫ z,(w' z*ψ z)^2 ∂μ := by
  have hid : robinWeightedGradient ψ gx gy w w' =
      robinWeakProductBulk ψ gx gy w w' + (fun z => (w' z*ψ z)^2) := by
    funext z
    unfold robinWeightedGradient robinWeakProductBulk
    rw [Pi.add_apply]
    ring
  unfold robinWeightedForm
  rw [hid]
  simp only [Pi.add_apply]
  rw [integral_add h.bulk h.defect,add_right_comm, h.weak]
  ring

theorem robin_shifted_transverse_weak {P : Type*} [MeasurableSpace P]
    {μ σ : Measure P} {b E : ℝ} {ψ traceψ gx gy w w' V : P→ℝ}
    (h : RobinWeightAdmissible μ σ b E ψ traceψ gx gy w w')
    (hV : Integrable (fun z => V z*(w z*ψ z)^2) μ)
    (hL : (∫ z, V z*(w z*ψ z)^2 ∂μ)≤robinWeightedForm μ σ b ψ traceψ gx gy w w') :
    (∫ z,(V z-E)*((w z*ψ z)^2) ∂μ) ≤ ∫ z,(w' z*ψ z)^2 ∂μ := by
  rw [← robin_weighted_ground_identity h]
  have hid : (fun z => (V z-E)*((w z*ψ z)^2)) =
      (fun z => V z*(w z*ψ z)^2)-(fun z => E*(w z*ψ z)^2) := by
    ext z
    simp only [Pi.sub_apply,sub_mul]
  rw [hid]
  change (∫ z,V z*(w z*ψ z)^2-E*(w z*ψ z)^2 ∂μ) ≤ _
  rw [integral_sub hV (h.mass.const_mul E),integral_const_mul]
  exact sub_le_sub_right hL _

end RobinThin

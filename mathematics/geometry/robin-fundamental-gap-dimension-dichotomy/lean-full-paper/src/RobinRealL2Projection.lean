import RobinAlignedFiberIntegrated
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
set_option maxHeartbeats 800000
theorem real_l2_projection_mass {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X→ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hG : 0<∫ x,g x^2 ∂μ) :
    let c:=(∫ x,f x*g x ∂μ)/(∫ x,g x^2 ∂μ)
    (∫ x,(f x-c*g x)^2 ∂μ) + (∫ x,(c*g x)^2 ∂μ)=∫ x,f x^2 ∂μ := by
  intro c
  have hX : Integrable (fun x=>f x*g x) μ:=hf.integrable_mul hg
  have h1:=hf.integrable_sq
  have h2:=hg.integrable_sq
  have H : ∀ x,(f x-c*g x)^2=f x^2-2*c*(f x*g x)+c^2*g x^2:=by intro;ring
  simp_rw [H]
  have hA : Integrable (fun x=>f x^2-2*c*(f x*g x)) μ := h1.sub (hX.const_mul (2*c))
  rw [integral_add hA (h2.const_mul (c^2)),integral_sub h1 (hX.const_mul (2*c)),
    integral_const_mul,integral_const_mul]
  simp_rw [mul_pow]
  rw [integral_const_mul]
  dsimp [c]
  field_simp [hG.ne']
  <;> ring
theorem real_l2_remainder_contract {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X→ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hG : 0<∫ x,g x^2 ∂μ) :
    (∫ x,(f x-((∫ y,f y*g y ∂μ)/(∫ y,g y^2 ∂μ))*g x)^2 ∂μ)≤∫ x,f x^2 ∂μ := by
  have H:=real_l2_projection_mass hf hg hG
  dsimp at H
  linarith [integral_nonneg (μ:=μ) (f:=fun x=>(((∫ y,f y*g y ∂μ)/(∫ y,g y^2 ∂μ))*g x)^2) (fun _=>sq_nonneg _)]
#print axioms real_l2_projection_mass
#print axioms real_l2_remainder_contract
end RobinFull

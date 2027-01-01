import RobinAlignedRemainderL2
import RobinBoundedMulLp
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 800000
theorem real_L2_weight_continuous {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {w : X→ℝ} (hm : Measurable w) {C : ℝ} (hC : 0≤C) (h0 : ∀ x,0≤w x) (hB : ∀ x,w x≤C) :
    Continuous (fun u : Lp ℝ 2 μ=>∫ x,w x*(u x)^2 ∂μ) := by
  let a:=fun x=>Real.sqrt (w x)
  have ha : AEStronglyMeasurable a μ:=(Real.continuous_sqrt.measurable.comp hm).aestronglyMeasurable
  have hA : ∀ᵐ x ∂μ,|a x|≤Real.sqrt C := ae_of_all _ fun x=>by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hB x)
  let M:=robinMulCLM μ a ha (Real.sqrt C) (Real.sqrt_nonneg _) hA
  have he : (fun u : Lp ℝ 2 μ=>∫ x,w x*(u x)^2 ∂μ)=fun u=>‖M u‖^2 := by
    funext u
    rw [EndoConnected.endo_Lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [robin_mul_ae μ a ha (Real.sqrt C) (Real.sqrt_nonneg _) hA u] with x hx
    change w x*(u x)^2=(robinMulLp μ a ha (Real.sqrt C) (Real.sqrt_nonneg _) hA u x)^2
    rw [hx,mul_pow,Real.sq_sqrt (h0 x)]
  rw [he]
  exact M.continuous.norm.pow 2
theorem real_memLp_weight_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X→ℝ}
    (hf : MemLp f 2 μ) (w : X→ℝ) :
    (∫ x,w x*(hf.toLp f x)^2 ∂μ)=∫ x,w x*(f x)^2 ∂μ := by
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
#print axioms real_L2_weight_continuous
#print axioms real_memLp_weight_integral
end RobinFull

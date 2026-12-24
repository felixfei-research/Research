import LiebActualJointFiniteRootNorm

/-! Uniformly bounded varying signed scalar coefficients acting on
genuine Hilbert L² vectors, with all output integrability. -/
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem actual_varying_Hilbert_multiplier_strong (μ : Measure X)
    (a : ℕ→X→ℝ) (a0 : X→ℝ) (F : ℕ→X→H) (F0 : X→H)
    (C : ℝ) (hC : 0≤C) (hA : ∀ n x,|a n x|≤C) (hA0 : ∀ x,|a0 x|≤C)
    (hAM : ∀ n,Measurable (a n)) (hA0M : Measurable a0)
    (hPt : ∀ x,Tendsto (fun n=>a n x) atTop (𝓝 (a0 x)))
    (hF : ∀ n,MemLp (F n) 2 μ) (hF0 : MemLp F0 2 μ)
    (hS : Tendsto (fun n=>∫ x,‖F n x-F0 x‖^2 ∂μ) atTop (𝓝 0)) :
    (∀ n,MemLp (fun x=>a n x • F n x) 2 μ) ∧ MemLp (fun x=>a0 x • F0 x) 2 μ ∧
      Tendsto (fun n=>∫ x,‖a n x • F n x-a0 x • F0 x‖^2 ∂μ) atTop (𝓝 0) := by
  have hM (g : X→ℝ) (v : X→H) (hg : Measurable g) (hv : MemLp v 2 μ) (hB : ∀ x,|g x|≤C) :
      MemLp (fun x=>g x • v x) 2 μ := by
    apply hv.of_le_mul (hg.aestronglyMeasurable.smul hv.aestronglyMeasurable) (c:=C)
    filter_upwards [] with x
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  refine ⟨fun n=>hM _ _ (hAM n) (hF n) (hA n),hM _ _ hA0M hF0 hA0,?_⟩
  let L : H→L[ℝ]H := ContinuousLinearMap.id ℝ H
  have hL : ‖L‖≤1 := ContinuousLinearMap.norm_id_le
  let B n x := a n x • L
  let B0 x := a0 x • L
  have hB n x : ‖B n x‖≤C := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hL).trans (hA n x)
  have hB0 x : ‖B0 x‖≤C := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hL).trans (hA0 x)
  have h := actual_bounded_CLM_L2_strong μ B B0 F F0 C hC hB hB0
    (fun n=>(hAM n).aestronglyMeasurable.smul aestronglyMeasurable_const)
    (hA0M.aestronglyMeasurable.smul aestronglyMeasurable_const) hF hF0 hS
    (Eventually.of_forall fun x=>(hPt x).smul (tendsto_const_nhds (x:=L)))
  simpa only [B,B0,L,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply] using h

theorem actual_Hilbert_L2_add_mem_strong (μ : Measure X) (F G : ℕ→X→H) (F0 G0 : X→H)
    (hF : ∀ n,MemLp (F n) 2 μ) (hG : ∀ n,MemLp (G n) 2 μ) (hF0 : MemLp F0 2 μ) (hG0 : MemLp G0 2 μ)
    (hS : Tendsto (fun n=>∫ x,‖F n x-F0 x‖^2 ∂μ) atTop (𝓝 0))
    (hT : Tendsto (fun n=>∫ x,‖G n x-G0 x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖(F n x+G n x)-(F0 x+G0 x)‖^2 ∂μ) atTop (𝓝 0) :=
  actual_L2_addition_from_strong μ F G F0 G0 (fun n=>(hF n).aestronglyMeasurable) (fun n=>(hG n).aestronglyMeasurable)
    hF0.aestronglyMeasurable hG0.aestronglyMeasurable
    (fun n=>(memLp_two_iff_integrable_sq_norm (hF n).aestronglyMeasurable).mp (hF n))
    (fun n=>(memLp_two_iff_integrable_sq_norm (hG n).aestronglyMeasurable).mp (hG n))
    ((memLp_two_iff_integrable_sq_norm hF0.aestronglyMeasurable).mp hF0)
    ((memLp_two_iff_integrable_sq_norm hG0.aestronglyMeasurable).mp hG0) hS hT

theorem actual_Hilbert_L2_sub_mem_strong (μ : Measure X) (F G : ℕ→X→H) (F0 G0 : X→H)
    (hF : ∀ n,MemLp (F n) 2 μ) (hG : ∀ n,MemLp (G n) 2 μ) (hF0 : MemLp F0 2 μ) (hG0 : MemLp G0 2 μ)
    (hS : Tendsto (fun n=>∫ x,‖F n x-F0 x‖^2 ∂μ) atTop (𝓝 0))
    (hT : Tendsto (fun n=>∫ x,‖G n x-G0 x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖(F n x-G n x)-(F0 x-G0 x)‖^2 ∂μ) atTop (𝓝 0) := by
  have hT' : Tendsto (fun n=>∫ x,‖(-G n x)-(-G0 x)‖^2 ∂μ) atTop (𝓝 0) := by
    simpa only [neg_sub_neg,norm_sub_rev] using hT
  simpa only [←sub_eq_add_neg] using actual_Hilbert_L2_add_mem_strong μ F (fun n x=>-G n x) F0 (fun x=>-G0 x)
    hF (fun n=>(hG n).neg) hF0 hG0.neg hS hT'

#print axioms actual_varying_Hilbert_multiplier_strong
#print axioms actual_Hilbert_L2_add_mem_strong
#print axioms actual_Hilbert_L2_sub_mem_strong
end LiebFiniteSpinSewing

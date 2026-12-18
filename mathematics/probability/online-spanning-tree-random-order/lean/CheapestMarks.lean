import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Set MeasureTheory
open scoped Interval
namespace OnlineSpanningTree
noncomputable def controlMass (M : ℝ) (α : ℝ → ℝ) : ℝ := ∫ a in 0..M, α a
noncomputable def controlCost (M : ℝ) (α : ℝ → ℝ) : ℝ := ∫ a in 0..M, a * α a
noncomputable def thresholdControl (θ : ℝ) (a : ℝ) : ℝ :=
  (Iic θ).indicator (fun _ : ℝ => (1 : ℝ)) a

theorem integral_id_zero (b : ℝ) : (∫ x in 0..b, x) = b^2/2 := by
  have h (x : ℝ) : HasDerivAt (fun y : ℝ => y^2/2) x x := by
    convert ((hasDerivAt_id x).pow 2).div_const 2 using 1 <;> simp <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (continuous_id.intervalIntegrable _ _)]
  norm_num

theorem actual_threshold (M θ : ℝ) (hθ : θ ∈ Icc 0 M) :
    Measurable (thresholdControl θ) ∧
    (∀ a ∈ Icc 0 M, 0 ≤ thresholdControl θ a ∧ thresholdControl θ a ≤ 1) ∧
    controlMass M (thresholdControl θ) = θ ∧
    controlCost M (thresholdControl θ) = θ^2/2 := by
  classical
  refine ⟨measurable_const.indicator measurableSet_Iic, ?_, ?_, ?_⟩
  · intro a _
    by_cases ha : a ≤ θ <;> simp [thresholdControl,Set.indicator,ha]
  · unfold controlMass thresholdControl
    change (∫ a in 0..M, Set.indicator {x : ℝ | x ≤ θ} (fun _ => (1 : ℝ)) a) = θ
    rw [intervalIntegral.integral_indicator hθ]
    simp
  · unfold controlCost
    have h (a : ℝ) : a * thresholdControl θ a = (Iic θ).indicator (fun x : ℝ => x) a := by
      by_cases ha : a ≤ θ <;> simp [thresholdControl,Set.indicator,ha]
    simp_rw [h]
    change (∫ a in 0..M, Set.indicator {x : ℝ | x ≤ θ} (fun x => x) a) = θ^2/2
    rw [intervalIntegral.integral_indicator hθ, integral_id_zero]

theorem actual_lower_control_minimizer {M : ℝ} (hM : 0 ≤ M) {α : ℝ → ℝ}
    (hαm : Measurable α) (hα : ∀ a ∈ Icc 0 M, 0 ≤ α a ∧ α a ≤ 1) :
    let θ := controlMass M α
    θ ∈ Icc 0 M ∧
      controlMass M (thresholdControl θ) = θ ∧
      controlCost M (thresholdControl θ) = θ^2/2 ∧
      controlCost M (thresholdControl θ) ≤ controlCost M α := by
  intro θ
  have hOne : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 M :=
    continuous_const.intervalIntegrable _ _
  have hi : IntervalIntegrable α volume 0 M := by
    apply hOne.mono_fun hαm.aestronglyMeasurable
    change ∀ᵐ a ∂volume.restrict (uIoc 0 M), ‖α a‖ ≤ ‖(1 : ℝ)‖
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with a ha
    rw [uIoc_of_le hM] at ha
    have hh := hα a (Ioc_subset_Icc_self ha)
    simpa [Real.norm_eq_abs,abs_of_nonneg hh.1] using hh.2
  have hzero : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 M :=
    continuous_const.intervalIntegrable _ _
  have ht0 : 0 ≤ θ := by
    have hh := intervalIntegral.integral_mono_on hM hzero hi (fun a ha => (hα a ha).1)
    simpa [θ,controlMass] using hh
  have htM : θ ≤ M := by
    have hh := intervalIntegral.integral_mono_on hM hi hOne (fun a ha => (hα a ha).2)
    simpa [θ,controlMass] using hh
  obtain ⟨_,_,hm,hc⟩ := actual_threshold M θ ⟨ht0,htM⟩
  refine ⟨⟨ht0,htM⟩,hm,hc,?_⟩
  rw [hc]
  let g := fun x : ℝ => (x-θ)*α x
  have hg : IntervalIntegrable g volume 0 M :=
    hi.continuousOn_mul (continuous_id.sub continuous_const).continuousOn
  have h0t := hg.mono_set (show uIcc 0 θ ⊆ uIcc 0 M by
    rw [uIcc_of_le ht0,uIcc_of_le hM]; exact Icc_subset_Icc_right htM)
  have ht1 := hg.mono_set (show uIcc θ M ⊆ uIcc 0 M by
    rw [uIcc_of_le htM,uIcc_of_le hM]; exact Icc_subset_Icc_left ht0)
  have hleft := intervalIntegral.integral_mono_on ht0
    ((continuous_id.sub continuous_const).intervalIntegrable 0 θ) h0t (by
      intro x hx
      change x-θ ≤ (x-θ)*α x
      have ha := hα x ⟨hx.1,hx.2.trans htM⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr ha.2)])
  have hright := intervalIntegral.integral_mono_on htM
    (continuous_const.intervalIntegrable θ M : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume θ M)
    ht1 (by
      intro x hx
      exact mul_nonneg (sub_nonneg.mpr hx.1) (hα x ⟨ht0.trans hx.1,hx.2⟩).1)
  have hshift : (∫ x in 0..M, g x) = controlCost M α - θ * θ := by
    simp only [g,sub_mul]
    have hh : IntervalIntegrable (fun x => x * α x) volume 0 M :=
      hi.continuousOn_mul continuous_id.continuousOn
    rw [intervalIntegral.integral_sub hh
      (hi.const_mul θ), intervalIntegral.integral_const_mul]
    rfl
  have hl : (∫ x in 0..θ, x - θ) = -(θ^2/2) := by
    have hh : IntervalIntegrable (fun x : ℝ => x) volume 0 θ := continuous_id.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hh
      (continuous_const.intervalIntegrable _ _), integral_id_zero, intervalIntegral.integral_const]
    simp <;> ring
  change (∫ x in 0..θ, x - θ) ≤ ∫ x in 0..θ, g x at hleft
  rw [hl] at hleft
  have hjoin := intervalIntegral.integral_add_adjacent_intervals h0t ht1
  simp only [intervalIntegral.integral_zero] at hright
  rw [hshift] at hjoin
  nlinarith
#print axioms actual_threshold
#print axioms actual_lower_control_minimizer
end OnlineSpanningTree

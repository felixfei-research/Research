import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace SemidiskModel
open Set MeasureTheory Filter
open scoped Topology NNReal

theorem lipschitz_integral_lineDeriv_FTC {C : ℝ≥0} {f : ℝ→ℝ}
    (hf : LipschitzWith C f) {a b : ℝ} (hab : a≤b) :
    (∫ x in a..b,lineDeriv ℝ f x 1) = f b-f a := by
  let g : ℝ→ℝ := (Ioc a b).indicator (fun _=>1)
  have hg : Integrable g volume := integrableOn_const (by simp) |>.integrable_indicator measurableSet_Ioc
  have hc : ∀ x y,IntervalIntegrable f volume x y := fun x y=>hf.continuous.intervalIntegrable x y
  have h₁ := hf.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul
    (μ:=volume) hg (1:ℝ)
  have H (F : ℝ→ℝ) : (∫ x,F x*g x) = ∫ x in a..b,F x := by
    rw [intervalIntegral.integral_of_le hab,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x∈Ioc a b <;> simp [g,h]
  simp only [H,smul_eq_mul,mul_one] at h₁
  have hAux (p : ℝ) : Tendsto (fun t : ℝ=>t⁻¹*(∫ x in p..p+t,f x))
      (𝓝[>] 0) (𝓝 (f p)) := by
    have hh := intervalIntegral.integral_hasDerivAt_right (hc p p)
      hf.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
    simpa only [intervalIntegral.integral_same,sub_zero,smul_eq_mul]
      using hh.tendsto_slope_zero_right
  have h₂ := (hAux b).sub (hAux a)
  refine tendsto_nhds_unique h₁ (h₂.congr (fun t => ?_))
  have hcont : Continuous (fun x => f (x+t)) := hf.continuous.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (hcont.intervalIntegrable a b) (hc a b),intervalIntegral.integral_comp_add_right]
  have hI₁ := intervalIntegral.integral_add_adjacent_intervals (hc a b) (hc b (b+t))
  have hI₂ := intervalIntegral.integral_add_adjacent_intervals (hc a (a+t)) (hc (a+t) (b+t))
  linear_combination t⁻¹*(hI₁-hI₂)

#print axioms lipschitz_integral_lineDeriv_FTC
end SemidiskModel

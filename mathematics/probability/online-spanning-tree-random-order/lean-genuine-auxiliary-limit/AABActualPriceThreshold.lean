import AABActualControlPath
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1300000

theorem unitUniform_word_price_integral {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (∫ w, (Set.Iic q).indicator id w ∂unitUniform) = q^2/2 := by
  rw [integral_indicator measurableSet_Iic,unitUniform,Measure.restrict_restrict measurableSet_Iic]
  have he : Set.Iic q ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 q := by
    ext t
    simp only [mem_inter_iff,Set.mem_Iic,Set.mem_Icc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hq1⟩⟩
  rw [he,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hq]
  simpa using (integral_id (a:=0) (b:=q))

theorem unitUniform_cheapest_adaptive_mark (f : ℝ → ℝ) (hf : Measurable f)
    (h0 : ∀ w, 0 ≤ f w) (h1 : ∀ w, f w ≤ 1) :
    (∫ w,f w ∂unitUniform)^2/2 ≤ ∫ w,w*f w ∂unitUniform := by
  let q := ∫ w,f w ∂unitUniform
  have hi : Integrable f unitUniform :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun w =>
     by simpa [Real.norm_eq_abs,abs_of_nonneg (h0 w)] using h1 w)
  have hq0 : 0 ≤ q := integral_nonneg h0
  have hq1 : q ≤ 1 := (integral_mono hi (integrable_const 1) h1).trans_eq (by simp)
  let g := (Set.Iic q).indicator (fun _ : ℝ => (1:ℝ))
  have hg : Integrable g unitUniform := (integrable_const 1).indicator measurableSet_Iic
  have hgm : (∫ w,g w ∂unitUniform) = q := by
    simp only [g,integral_indicator measurableSet_Iic,integral_const,smul_eq_mul,mul_one,
      Measure.real,Measure.restrict_apply_univ,unitUniform_price_mass hq0 hq1,
      ENNReal.toReal_ofReal hq0]
  have hs : ∀ᵐ w ∂unitUniform, w ∈ Set.Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hfg : ∀ w, (w-q)*(g w) ≤ (w-q)*(f w) := by
    intro w
    by_cases h : w ≤ q
    · simp only [g,Set.indicator_of_mem (Set.mem_Iic.mpr h)]
      exact mul_le_mul_of_nonpos_left (h1 w) (sub_nonpos.mpr h)
    · simp only [g,Set.indicator_of_notMem (fun hh => h (Set.mem_Iic.mp hh)),mul_zero]
      exact mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))) (h0 w)
  have hig : Integrable (fun w => w*g w) unitUniform := by
    refine Integrable.of_bound ((measurable_id.mul (measurable_const.indicator measurableSet_Iic)).aestronglyMeasurable) 1 ?_
    filter_upwards [hs] with w hw
    by_cases h : w ≤ q
    · simp [g,h,Real.norm_eq_abs,abs_of_nonneg hw.1,hw.2]
    · simp [g,h]
  have hif : Integrable (fun w => w*f w) unitUniform := by
    refine Integrable.of_bound ((measurable_id.mul hf).aestronglyMeasurable) 1 ?_
    filter_upwards [hs] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw.1 (h0 w))]
    exact mul_le_one₀ hw.2 (h0 w) (h1 w)
  have hle : (∫ w,w*g w-q*g w ∂unitUniform) ≤ ∫ w,w*f w-q*f w ∂unitUniform := by
    apply integral_mono (hig.sub (hg.const_mul q)) (hif.sub (hi.const_mul q))
    intro w
    simpa only [sub_mul] using hfg w
  rw [integral_sub hig (hg.const_mul q),integral_sub hif (hi.const_mul q),integral_const_mul,
    integral_const_mul,hgm] at hle
  change (∫ w,w*g w ∂unitUniform)-q*q ≤ (∫ w,w*f w ∂unitUniform)-q*q at hle
  have hgEq (w : ℝ) : w*g w = (Set.Iic q).indicator id w := by
    by_cases h : w ≤ q <;> simp [g,h]
  simpa only [hgEq,unitUniform_word_price_integral hq0 hq1] using (sub_le_sub_iff_right (q*q)).mp hle

#print axioms unitUniform_cheapest_adaptive_mark

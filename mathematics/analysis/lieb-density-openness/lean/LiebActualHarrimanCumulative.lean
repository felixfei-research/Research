import LiebActualResidualH1Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The actual Harriman cumulative coordinate of the manuscript. Its
integer Fourier moments vanish by the whole-line fundamental theorem
of calculus, including intervals where the marginal density is zero.
The continuous 1D marginal root is the Sobolev representative supplied
by the one-dimensional Sobolev embedding. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

def harrimanCDF (a : ℝ→ℝ) (m t : ℝ) : ℝ :=
  (∫ z in Iic t,(a z)^2)/m

theorem actual_harriman_CDF_derivative
    (a : ℝ→ℝ) (m : ℝ) (ha : Continuous a) (hI : Integrable (fun t=>(a t)^2)) (t : ℝ) :
    HasDerivAt (harrimanCDF a m) ((a t)^2/m) t := by
  have hcont : Continuous (fun z=>(a z)^2) := ha.pow 2
  have hEq (u : ℝ) : (∫ z in Iic u,(a z)^2)=
      (∫ z in Iic (0:ℝ),(a z)^2)+(∫ z in (0:ℝ)..u,(a z)^2) := by
    have h := intervalIntegral.integral_Iic_sub_Iic (a:=0) (b:=u) hI.integrableOn hI.integrableOn
    linarith only [h]
  have h := intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=t)
    (hcont.intervalIntegrable _ _) hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hh := (h.const_add (∫ z in Iic (0:ℝ),(a z)^2)).div_const m
  have hf : harrimanCDF a m = fun u=>((∫ z in Iic (0:ℝ),(a z)^2)+(∫ z in (0:ℝ)..u,(a z)^2))/m := by
    funext u
    unfold harrimanCDF
    rw [hEq]
  rw [hf]
  exact hh

theorem actual_harriman_CDF_limits
    (a : ℝ→ℝ) (m : ℝ) (hm : 0<m) (hI : Integrable (fun t=>(a t)^2))
    (hMass : (∫ t,(a t)^2)=m) :
    Tendsto (harrimanCDF a m) atBot (𝓝 0) ∧ Tendsto (harrimanCDF a m) atTop (𝓝 1) := by
  have hbot : Tendsto (fun t : ℝ=>∫ z in t..(0:ℝ),(a z)^2) atBot
      (𝓝 (∫ z in Iic (0:ℝ),(a z)^2)) :=
    intervalIntegral_tendsto_integral_Iic 0 hI.integrableOn tendsto_id
  have htop : Tendsto (fun t : ℝ=>∫ z in (0:ℝ)..t,(a z)^2) atTop
      (𝓝 (∫ z in Ioi (0:ℝ),(a z)^2)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hI.integrableOn tendsto_id
  have hCbot := ((tendsto_const_nhds (x:=(∫ z in Iic (0:ℝ),(a z)^2))).sub hbot).div_const m
  have hCtop := ((tendsto_const_nhds (x:=(∫ z in Iic (0:ℝ),(a z)^2))).add htop).div_const m
  rw [sub_self,zero_div] at hCbot
  rw [intervalIntegral.integral_Iic_add_Ioi hI.integrableOn hI.integrableOn,hMass,div_self hm.ne'] at hCtop
  constructor
  · apply hCbot.congr'
    filter_upwards [] with t
    unfold harrimanCDF
    congr 1
    have ht := intervalIntegral.integral_Iic_sub_Iic (a:=t) (b:=0) hI.integrableOn hI.integrableOn
    linarith only [ht]
  · apply hCtop.congr'
    filter_upwards [] with t
    unfold harrimanCDF
    congr 1
    have ht := intervalIntegral.integral_Iic_sub_Iic (a:=0) (b:=t) hI.integrableOn hI.integrableOn
    linarith only [ht]

theorem actual_harriman_CDF_integer_moments
    (a : ℝ→ℝ) (m : ℝ) (hm : 0<m) (ha : Continuous a)
    (hI : Integrable (fun t=>(a t)^2)) (hMass : (∫ t,(a t)^2)=m)
    (k : ℤ) (hk : k≠0) :
    (∫ t,Real.cos ((k:ℝ)*(2*Real.pi)*harrimanCDF a m t)*(a t)^2)=0 ∧
    (∫ t,Real.sin ((k:ℝ)*(2*Real.pi)*harrimanCDF a m t)*(a t)^2)=0 := by
  let C := harrimanCDF a m
  let c : ℝ := (k:ℝ)*(2*Real.pi)
  have hc : c≠0 := mul_ne_zero (by exact_mod_cast hk) (by positivity)
  have hD (t) : HasDerivAt C ((a t)^2/m) t := actual_harriman_CDF_derivative a m ha hI t
  have hC : Continuous C := continuous_iff_continuousAt.mpr fun t=>(hD t).continuousAt
  have hDc (t) : HasDerivAt (fun t=>c*C t) (c*((a t)^2/m)) t := (hD t).const_mul c
  have hl := actual_harriman_CDF_limits a m hm hI hMass
  have hCc : Continuous (fun t=>c*C t) := continuous_const.mul hC
  have hcos : Integrable (fun t=>Real.cos (c*C t)*(a t)^2) := by
    apply hI.mono' ((Real.continuous_cos.comp hCc).mul (ha.pow 2)).aestronglyMeasurable
    filter_upwards [] with t
    change ‖Real.cos (c*C t)*(a t)^2‖≤(a t)^2
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (a t))]
    exact mul_le_of_le_one_left (sq_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
  have hsin : Integrable (fun t=>Real.sin (c*C t)*(a t)^2) := by
    apply hI.mono' ((Real.continuous_sin.comp hCc).mul (ha.pow 2)).aestronglyMeasurable
    filter_upwards [] with t
    change ‖Real.sin (c*C t)*(a t)^2‖≤(a t)^2
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (a t))]
    exact mul_le_of_le_one_left (sq_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)
  have hsinD (t) : HasDerivAt (fun t=>Real.sin (c*C t))
      ((c/m)*(Real.cos (c*C t)*(a t)^2)) t := by
    convert (hDc t).sin using 1
    ring
  have hcosD (t) : HasDerivAt (fun t=>Real.cos (c*C t))
      ((-(c/m))*(Real.sin (c*C t)*(a t)^2)) t := by
    convert (hDc t).cos using 1
    ring
  have hC0 : Tendsto (fun t=>c*C t) atBot (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=c)).mul hl.1
  have hC1 : Tendsto (fun t=>c*C t) atTop (𝓝 c) := by
    simpa only [mul_one] using (tendsto_const_nhds (x:=c)).mul hl.2
  have hs0 : Tendsto (fun t=>Real.sin (c*C t)) atBot (𝓝 0) := by
    simpa only [Real.sin_zero] using (Real.continuous_sin.tendsto 0).comp hC0
  have hc0 : Tendsto (fun t=>Real.cos (c*C t)) atBot (𝓝 1) := by
    simpa only [Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp hC0
  have hc1 : Tendsto (fun t=>Real.cos (c*C t)) atTop (𝓝 1) := by
    simpa only [c,Real.cos_int_mul_two_pi] using (Real.continuous_cos.tendsto c).comp hC1
  have hsC : Real.sin c=0 := by
    have h := Real.sin_int_mul_two_pi_sub (0:ℝ) k
    simpa [c] using h
  have hs1 : Tendsto (fun t=>Real.sin (c*C t)) atTop (𝓝 0) := by
    simpa only [hsC] using (Real.continuous_sin.tendsto c).comp hC1
  have hcos0 := integral_of_hasDerivAt_of_tendsto hsinD (hcos.const_mul (c/m)) hs0 hs1
  rw [integral_const_mul,sub_self] at hcos0
  have hsin0 := integral_of_hasDerivAt_of_tendsto hcosD (hsin.const_mul (-(c/m))) hc0 hc1
  rw [integral_const_mul,sub_self] at hsin0
  exact ⟨(mul_eq_zero.mp hcos0).resolve_left (div_ne_zero hc hm.ne'),
    (mul_eq_zero.mp hsin0).resolve_left (neg_ne_zero.mpr (div_ne_zero hc hm.ne'))⟩

#print axioms actual_harriman_CDF_derivative
#print axioms actual_harriman_CDF_limits
#print axioms actual_harriman_CDF_integer_moments
end
end LiebFiniteSpinSewing

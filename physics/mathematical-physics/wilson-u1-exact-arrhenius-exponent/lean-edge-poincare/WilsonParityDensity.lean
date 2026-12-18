import WilsonEdgePoincare
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace WilsonUpper
open Set MeasureTheory intervalIntegral
open scoped ENNReal

def centeredAngleWeight (β x : ℝ) := Real.exp (β*(Real.cos x-1))

def centeredAngleZ (β : ℝ) := ∫ x in (-Real.pi)..Real.pi, centeredAngleWeight β x

theorem centeredWeight_cont (β : ℝ) : Continuous (centeredAngleWeight β) := by
  unfold centeredAngleWeight
  fun_prop

theorem centeredZ_eq (β : ℝ) : centeredAngleZ β = Real.exp (-β) * angleZ β := by
  have H (x : ℝ) : centeredAngleWeight β x = Real.exp (-β) * vonMisesWeight β x := by
    rw [centeredAngleWeight,vonMisesWeight,← Real.exp_add]
    congr 1
    ring
  unfold centeredAngleZ angleZ
  simp_rw [H]
  rw [intervalIntegral.integral_const_mul]

theorem centeredZ_pos (β : ℝ) : 0 < centeredAngleZ β := by
  rw [centeredZ_eq]
  exact mul_pos (Real.exp_pos _) (angleZ_pos _)

theorem centeredAngle_integral (β : ℝ) (g : ℝ → ℝ) :
    (∫ t, g t ∂angleLaw β) =
      (centeredAngleZ β)⁻¹ * ∫ x in (-Real.pi)..Real.pi, centeredAngleWeight β x * g x := by
  rw [angleLaw_integral, centeredZ_eq]
  have H (x : ℝ) : centeredAngleWeight β x = Real.exp (-β) * vonMisesWeight β x := by
    rw [centeredAngleWeight,vonMisesWeight,← Real.exp_add]
    congr 1
    ring
  simp_rw [H,mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  field_simp [(Real.exp_pos (-β)).ne', (angleZ_pos β).ne']

theorem centeredZ_lower (β a : ℝ) (hβ : 0 ≤ β) (ha : 0 ≤ a) (hpa : a ≤ Real.pi) :
    a * Real.exp (-β*a^2/2) ≤ centeredAngleZ β := by
  let w := centeredAngleWeight β
  have H (x : ℝ) (hx : x ∈ Icc 0 a) :
      Real.exp (-β*a^2/2) ≤ w x := by
    apply Real.exp_le_exp.mpr
    have hC := Real.one_sub_sq_div_two_le_cos (x := x)
    have hS : x^2 ≤ a^2 := by nlinarith [hx.1,hx.2]
    calc
      -β*a^2/2 ≤ -β*x^2/2 := by linarith [mul_le_mul_of_nonneg_left hS hβ]
      _ ≤ β*(Real.cos x-1) := by linarith [mul_le_mul_of_nonneg_left hC hβ]
  have he := intervalIntegral.integral_mono_on (μ := volume) ha intervalIntegral.intervalIntegrable_const
    ((centeredWeight_cont β).intervalIntegrable _ _) (fun x hx => H x hx)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at he
  apply he.trans
  rw [centeredAngleZ, intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  exact setIntegral_mono_set ((centeredWeight_cont β).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))
    (Filter.Eventually.of_forall (fun _ hx => ⟨lt_of_lt_of_le (by linarith [Real.pi_pos]) hx.1.le,
      hx.2.trans hpa⟩))

theorem centeredWeight_quadratic_tail (β r x : ℝ) (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (hx : |x| ≤ Real.pi) (hrx : r ≤ |x|) :
    centeredAngleWeight β x ≤ Real.exp (-2*β*r^2/Real.pi^2) := by
  unfold centeredAngleWeight
  apply Real.exp_le_exp.mpr
  have hC := Real.cos_le_one_sub_mul_cos_sq hx
  have hR : r^2 ≤ x^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hr hrx 2
  have hCoef : 0 ≤ 2 / Real.pi^2 := by positivity
  have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hCoef) hβ
  have K := mul_le_mul_of_nonneg_left hC hβ
  calc
    β*(Real.cos x-1) ≤ -(β*(2/Real.pi^2*x^2)) := by linarith
    _ ≤ -(β*(2/Real.pi^2*r^2)) := neg_le_neg H
    _ = _ := by ring

#print axioms centeredZ_lower
#print axioms centeredWeight_quadratic_tail
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open Set MeasureTheory intervalIntegral
open scoped ENNReal

theorem centeredWeight_cut_band (β d x : ℝ) (hβ : 0 ≤ β) (hd : 0 ≤ d)
    (hx : |x| ≤ Real.pi) (hrx : Real.pi-d ≤ |x|) :
    centeredAngleWeight β x ≤ Real.exp (-2*β+β*d^2/2) := by
  unfold centeredAngleWeight
  apply Real.exp_le_exp.mpr
  have hp : 0 ≤ Real.pi - |x| := sub_nonneg.mpr hx
  have hpd : Real.pi - |x| ≤ d := by linarith
  have hS := pow_le_pow_left₀ hp hpd 2
  have hh := Real.one_sub_sq_div_two_le_cos (x := Real.pi - |x|)
  rw [Real.cos_pi_sub, Real.cos_abs] at hh
  calc
    β*(Real.cos x-1) ≤ β*(-2+(Real.pi-|x|)^2/2) := by
      exact mul_le_mul_of_nonneg_left (by linarith) hβ
    _ ≤ -2*β+β*d^2/2 := by linarith [mul_le_mul_of_nonneg_left hS hβ]

theorem angleLaw_event_bound (β a K : ℝ) (hβ : 0 ≤ β) (ha : 0 < a) (hpa : a ≤ Real.pi)
    (S : Set ℝ) (hS : MeasurableSet S) (hK : 0 ≤ K)
    (hs : ∀ x ∈ S ∩ Ioc (-Real.pi) Real.pi, centeredAngleWeight β x ≤ K) :
    (angleLaw β S).toReal ≤ (2*Real.pi)*K / (a*Real.exp (-β*a^2/2)) := by
  let g := S.indicator (fun _ : ℝ => (1 : ℝ))
  have H := centeredAngle_integral β g
  rw [show (∫ t, g t ∂angleLaw β) = (angleLaw β S).toReal by
    simp only [g,MeasureTheory.integral_indicator hS,MeasureTheory.integral_const,Measure.real,smul_eq_mul,mul_one,
      Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]] at H
  rw [H]
  have hz : 0 < a*Real.exp (-β*a^2/2) := mul_pos ha (Real.exp_pos _)
  have hw : Integrable (centeredAngleWeight β) angleVolume :=
    (centeredWeight_cont β).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hgi : Integrable (fun x => centeredAngleWeight β x * g x) angleVolume := by
    have E : (fun x => centeredAngleWeight β x * g x) = S.indicator (centeredAngleWeight β) := by
      funext x
      by_cases hx : x ∈ S <;> simp [g,hx]
    rw [E]
    exact hw.indicator hS
  have AE : ∀ᵐ x ∂angleVolume, centeredAngleWeight β x * g x ≤ K := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (-Real.pi) Real.pi))]
      with x hx
    by_cases h : x ∈ S
    · simpa [g,h] using hs x ⟨h,hx⟩
    · simpa [g,h] using hK
  haveI : IsFiniteMeasure angleVolume := ⟨by simp [angleVolume,Real.volume_Ioc]⟩
  have B := MeasureTheory.integral_mono_ae hgi (integrable_const K) AE
  change (∫ x in Ioc (-Real.pi) Real.pi, centeredAngleWeight β x * g x) ≤ _ at B
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at B
  have hd : (∫ x, K ∂angleVolume) = (2*Real.pi)*K := by
    rw [angleVolume,MeasureTheory.integral_const,Measure.real,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  rw [hd] at B
  apply (mul_le_mul_of_nonneg_left B (inv_nonneg.mpr (centeredZ_pos _).le)).trans
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ hz (centeredZ_lower β a hβ ha.le hpa)) (by positivity)

#print axioms centeredWeight_cut_band
#print axioms angleLaw_event_bound
end WilsonUpper
end

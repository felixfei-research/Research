import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace BBMConvergent

noncomputable def heatVariance (t : ℝ) := (2*t).toNNReal
noncomputable def heatCeil (t : ℝ) := (Real.sqrt (4*Real.pi*t))⁻¹

theorem positive_heatVariance {t : ℝ} (ht : 0<t) : 0<heatVariance t := by
  unfold heatVariance
  exact Real.toNNReal_pos.2 (by positivity)

theorem driftless_heat_density_upper {t : ℝ} (ht : 0<t) (x : ℝ) :
    gaussianPDFReal 0 (heatVariance t) x ≤ heatCeil t := by
  have ht0 : 0≤2*t := by positivity
  unfold gaussianPDFReal heatVariance heatCeil
  rw [Real.coe_toNNReal _ ht0]
  simp only [sub_zero,show 2*Real.pi*(2*t)=4*Real.pi*t by ring]
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg x)) (by positivity))
 
theorem reflected_heat_survival_bound {t z : ℝ} (ht : 0<t) (hz : 0≤z) :
    gaussianReal 0 (heatVariance t) (Icc (-z) z) ≤ ENNReal.ofReal (2*z*heatCeil t) := by
  rw [gaussianReal_apply_eq_integral 0 (positive_heatVariance ht).ne']
  apply ENNReal.ofReal_le_ofReal
  have hm : (∫ x in Icc (-z) z, gaussianPDFReal 0 (heatVariance t) x) ≤
        ∫ _ in Icc (-z) z,heatCeil t :=
    integral_mono (integrable_gaussianPDFReal _ _).restrict
      (integrableOn_const isCompact_Icc.measure_lt_top.ne) (driftless_heat_density_upper ht)
  refine hm.trans_eq ?_
  simp only [integral_const,MeasureTheory.measureReal_def,Measure.restrict_apply_univ,Real.volume_Icc,smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by linarith : 0≤z- -z)]
  ring

/-- Three equal-time blocks of the actual killed Brownian endpoint kernel.
The central unrestricted heat step costs one heat maximum; the last block
is controlled after integrating its starts by the reflected survival law. -/
theorem three_block_endpoint_bound (a0 : Measure ℝ)
    (mid final : ℝ→ℝ→ℝ≥0∞) {C t z : ℝ}
    (hC : 0≤C) (ht : 0<t) (hz : 0≤z)
    (hFirst : a0 univ ≤ ENNReal.ofReal (C*heatCeil t))
    (hMid : ∀ x y, mid x y≤ENNReal.ofReal (heatCeil t))
    (hLast : (∫⁻ y,final y z)≤gaussianReal 0 (heatVariance t) (Icc (-z) z)) :
    ∫⁻ x, (∫⁻ y,mid x y*final y z) ∂a0 ≤
      ENNReal.ofReal (2*C*z*(heatCeil t)^3) := by
  have hn : 0≤heatCeil t := by unfold heatCeil; positivity
  have h2 : 0≤2*z*heatCeil t := by positivity
  have hInner (x) : (∫⁻ y,mid x y*final y z) ≤
      ENNReal.ofReal (heatCeil t)*ENNReal.ofReal (2*z*heatCeil t) := by
    calc
      _ ≤ ∫⁻ y,ENNReal.ofReal (heatCeil t)*final y z :=
        lintegral_mono fun y => mul_le_mul_right' (hMid x y) _
      _ = _ * (∫⁻ y,final y z) := by
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul_left' (hLast.trans (reflected_heat_survival_bound ht hz)) _
  refine (lintegral_mono hInner).trans ?_
  rw [lintegral_const]
  refine (mul_le_mul_left' hFirst _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hn,← ENNReal.ofReal_mul (mul_nonneg hn h2)]
  congr 1
  ring

theorem heatCeil_third {s : ℝ} (hs : 0<s) :
    heatCeil (s/3)=heatCeil (1/3)*(Real.sqrt s)⁻¹ := by
  unfold heatCeil
  rw [show 4*Real.pi*(s/3) = (4*Real.pi*(1/3))*s by ring,
    Real.sqrt_mul (by positivity),mul_inv]

theorem endpoint_inverse_power {s : ℝ} (hs : 0<s) :
    (Real.sqrt s)⁻¹^3=s^(-(3/2:ℝ)) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_neg hs.le,← Real.rpow_natCast _ 3,← Real.rpow_mul hs.le]
  norm_num
end BBMConvergent

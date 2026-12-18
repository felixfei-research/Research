import GinibreFiniteLog
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage

open Set Real MeasureTheory
open scoped Real

namespace GinibreWall

theorem circle_factor_norm (b θ : ℝ) :
    ‖Complex.exp ((θ:ℂ)*Complex.I) - (b:ℂ)*Complex.I‖^2 =
      1+b^2-2*b*Real.sin θ := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.exp_re,Complex.exp_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im, mul_zero,
    zero_mul,sub_zero,zero_sub,neg_zero,mul_one,zero_add,add_zero,Real.exp_zero,one_mul]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Circular mean in the printed O(N) coefficient, away from the endpoint.
At the critical wall this is sufficient for almost every radial parameter. -/
theorem circular_log_mean (a r : ℝ) (hr : 0 ≤ r) (ha : r < a) :
    (2*Real.pi)⁻¹ * (∫ θ in (0:ℝ)..2*Real.pi, Real.log (2*(a-r*Real.sin θ))) =
      Real.log (a+Real.sqrt (a^2-r^2)) := by
  let A := a+Real.sqrt (a^2-r^2)
  let b := r/A
  have ha0 : 0 < a := hr.trans_lt ha
  have hdisc : 0 ≤ a^2-r^2 := by nlinarith
  have hp : 0 < A := by exact add_pos_of_pos_of_nonneg ha0 (Real.sqrt_nonneg _)
  have hA : r < A := ha.trans_le (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hb0 : 0 ≤ b := div_nonneg hr hp.le
  have hb1 : b < 1 := (div_lt_one hp).2 hA
  have hAn : A ≠ 0 := hp.ne'
  have hA2 : A^2+r^2 = 2*a*A := by
    dsimp [A]
    nlinarith [Real.sq_sqrt hdisc]
  have hAb : A*b = r := by dsimp [b]; field_simp
  have hAb2 : A*(1+b^2)=2*a := by
    dsimp [b]
    field_simp
    nlinarith
  let z : ℝ → ℂ := fun θ => Complex.exp ((θ:ℂ)*Complex.I)-(b:ℂ)*Complex.I
  have hne (θ : ℝ) : ‖z θ‖ ≠ 0 := by
    intro hz
    have hzero := norm_eq_zero.mp hz
    have he := sub_eq_zero.mp hzero
    have h1 := congrArg norm he
    rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,Real.exp_zero,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb0,Complex.norm_I,mul_one] at h1
    linarith
  have he (θ : ℝ) : 2*(a-r*Real.sin θ) = A*‖z θ‖^2 := by
    rw [show ‖z θ‖^2 = _ from circle_factor_norm b θ]
    calc
      _ = A*(1+b^2)-2*(A*b)*Real.sin θ := by rw [hAb,hAb2]; ring
      _ = _ := by ring
  have hlog (θ : ℝ) : Real.log (2*(a-r*Real.sin θ)) =
      Real.log A + 2*Real.log ‖z θ‖ := by rw [he,Real.log_mul hAn (pow_ne_zero 2 (hne θ)),Real.log_pow]; norm_num
  have hbN : ‖(b:ℂ)*Complex.I‖ < 1 := by
    simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb0] using hb1
  have hcir := circleAverage_log_norm_sub_const₀ (a := (b:ℂ)*Complex.I) hbN
  rw [circleAverage_def,smul_eq_mul] at hcir
  have hm : (2*Real.pi)⁻¹ * (∫ θ in (0:ℝ)..2*Real.pi, Real.log ‖z θ‖) = 0 := by
    simpa only [circleMap_zero,Complex.ofReal_one,one_mul,z] using hcir
  have hc : Continuous (fun θ => Real.log ‖z θ‖) := by
    exact (show Continuous z by unfold z; fun_prop).norm.log hne
  simp_rw [hlog]
  have hv : 0 < 2*Real.pi := by positivity
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_const.mul hc).intervalIntegrable (μ := volume) _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,sub_zero,smul_eq_mul,
    mul_add,inv_mul_cancel_left₀ hv.ne',mul_left_comm ((2*Real.pi)⁻¹) 2,hm,mul_zero,add_zero]


noncomputable def trueDiskInfiniteScalar (a t θ : ℝ) : ℝ := (2*(a-(diskSymbol t θ).im))⁻¹

theorem diskSymbol_im (t θ : ℝ) : (diskSymbol t θ).im = Real.sqrt (2*t)*Real.sin θ := by
  unfold diskSymbol
  simp [Complex.mul_im,Complex.exp_im,Complex.mul_re]

theorem circular_log_infinite_at_radius (a t : ℝ) (ha : Real.sqrt 2 ≤ a) (ht : 0 ≤ t) (ht1 : t < 1) :
    ((2*Real.pi:ℝ):ℂ)⁻¹ * (∫ θ in (0:ℝ)..2*Real.pi,
      (Real.log (trueDiskInfiniteScalar a t θ):ℂ)) =
      (-Real.log (a+Real.sqrt (a^2-2*t)):ℂ) := by
  let r := Real.sqrt (2*t)
  have hrt : r < a := (Real.sqrt_lt_sqrt (by positivity) (by linarith)).trans_le ha
  have hc := circular_log_mean a r (Real.sqrt_nonneg _) hrt
  have he (θ : ℝ) : Real.log (trueDiskInfiniteScalar a t θ) = -Real.log (2*(a-r*Real.sin θ)) := by
    rw [trueDiskInfiniteScalar,diskSymbol_im,Real.log_inv]
  have hrsq : r^2 = 2*t := Real.sq_sqrt (by positivity)
  have hrad : a^2-r^2 = a^2-2*t := by rw [hrsq]
  simp_rw [he,Complex.ofReal_neg,intervalIntegral.integral_neg,mul_neg,neg_inj]
  have hcoe : (∫ θ in (0:ℝ)..2*Real.pi, (Real.log (2*(a-r*Real.sin θ)):ℂ)) =
      ((∫ θ in (0:ℝ)..2*Real.pi, Real.log (2*(a-r*Real.sin θ))):ℝ) := by
    simp only [intervalIntegral,Complex.ofReal_sub,integral_complex_ofReal]
  rw [hcoe,← Complex.ofReal_inv,← Complex.ofReal_mul,hc,hrad]

theorem disk_log_infinite_printed_integral (a : ℝ) (ha : Real.sqrt 2 ≤ a) :
    diskMean (fun t θ => (Real.log (trueDiskInfiniteScalar a t θ):ℂ)) =
      (- (∫ t in (0:ℝ)..1, Real.log (a+Real.sqrt (a^2-2*t))):ℂ) := by
  unfold diskMean
  have hz : (∫ t in (0:ℝ)..1, ((2*Real.pi:ℝ):ℂ)⁻¹ *
      (∫ θ in (0:ℝ)..2*Real.pi, (Real.log (trueDiskInfiniteScalar a t θ):ℂ))) =
      ∫ t in (0:ℝ)..1, (-Real.log (a+Real.sqrt (a^2-2*t)):ℂ) := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with t ht hmem
    rw [uIoc_of_le zero_le_one] at hmem
    exact circular_log_infinite_at_radius a t ha hmem.1.le (lt_of_le_of_ne hmem.2 ht)
  rw [hz,intervalIntegral.integral_neg]
  congr 1
  simp only [intervalIntegral,Complex.ofReal_sub,integral_complex_ofReal]

#print axioms circular_log_mean
#print axioms disk_log_infinite_printed_integral
end GinibreWall

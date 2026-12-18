import WassersteinFourierGlobal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1400000

theorem scale_tendsto_zero : Tendsto scale atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R:=ℝ)) (b^2))] with n hn
    have H := Real.sqrt_le_sqrt hn
    rw [Real.sqrt_sq_eq_abs] at H
    exact (le_abs_self b).trans H
  exact tendsto_inv_atTop_zero.comp h

theorem cdfFourierErr_pointwise (u : ℝ) :
    Tendsto (fun n => ‖cdfFourierErr n u‖) atTop (𝓝 0) := by
  by_cases hu : u=0
  · subst u
    simpa [cdfFourierErr,iFreq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  let r := |u|
  have hr : 0 < r := abs_pos.mpr hu
  have ht := scale_tendsto_zero
  have hZ0 : Tendsto (fun n => ‖freqStep n u‖) atTop (𝓝 0) := by
    simpa only [freqStep_norm,zero_mul,zero_div] using (ht.mul tendsto_const_nhds).div_const (Real.sqrt 2)
  have hZ : ∀ᶠ n in atTop, ‖freqStep n u‖ ≤ 1/2 :=
    (hZ0.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))).mono fun _ h => h.le
  let w (n : ℕ) := scale n * r^3+(scale n)^2*r^4/8
  have hw0 : Tendsto w atTop (𝓝 0) := by
    have h1 := ht.mul_const (r^3)
    have h2 := ((ht.pow 2).mul_const (r^4)).div_const (8:ℝ)
    simpa [w] using h1.add h2
  have hw : ∀ᶠ n in atTop, w n < 1 := hw0.eventually (Iio_mem_nhds zero_lt_one)
  let P := Real.exp (-u^2/2)*((r^3+r^4)^2+r^4/8)/r
  have hp0 : Tendsto (fun n => scale n * P) atTop (𝓝 0) := by simpa using ht.mul_const P
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hp0
  filter_upwards [hZ,hw,eventually_gt_atTop (0:ℕ)] with n hz hw' hn
  let t := scale n
  have htpos : 0<t := scale_pos n hn
  have ht1 : t≤1 := scale_le_one n hn
  have ht2 : t^2≤t := by nlinarith [mul_nonneg htpos.le (sub_nonneg.mpr ht1)]
  have hsmall : ‖edgeLeading n u + edgeRemainder n u‖ ≤ 1 :=
    ((norm_add_le _ _).trans (add_le_add (leading_norm n u) (scaled_log_remainder_bound n hn u hz))).trans hw'.le
  rw [cdfFourierErr,norm_div,norm_div,norm_iFreq,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos htpos,div_div,div_le_iff₀ (mul_pos htpos hr)]
  apply (local_edge_fourier_error n hn u hz hsmall).trans
  have hx' : t*r^3+t^2*r^4/8 ≤ t*(r^3+r^4) := by
    nlinarith only [mul_le_mul_of_nonneg_right ht2 (pow_nonneg hr.le 4),mul_nonneg htpos.le (pow_nonneg hr.le 4)]
  have hs := pow_le_pow_left₀ (by positivity : 0≤t*r^3+t^2*r^4/8) hx' 2
  have hf : (t*r^3+t^2*r^4/8)^2+t^2*r^4/8 ≤ t^2*((r^3+r^4)^2+r^4/8) := by nlinarith only [hs]
  change Real.exp (-u^2/2)*((t*r^3+t^2*r^4/8)^2+t^2*r^4/8) ≤ t*P*(t*r)
  calc
    _ ≤ Real.exp (-u^2/2)*(t^2*((r^3+r^4)^2+r^4/8)) :=
      mul_le_mul_of_nonneg_left hf (Real.exp_nonneg _)
    _ = _ := by unfold P; field_simp <;> ring

end HermiteGap

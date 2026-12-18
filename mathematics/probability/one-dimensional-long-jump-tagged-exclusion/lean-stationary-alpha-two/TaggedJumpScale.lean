import TaggedJumpSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Set Filter Finset
open scoped Topology BigOperators
namespace TaggedAlphaTwo

noncomputable def brownianScale (T : ℝ) : ℝ := Real.sqrt (T*Real.log T)

theorem log_time_eventually_pos : ∀ᶠ T : ℝ in atTop, 0<T ∧ 1≤Real.log T := by
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
  refine ⟨(Real.exp_pos _).trans_le hT,?_⟩
  exact (Real.log_exp (1:ℝ)).symm.le.trans (Real.log_le_log (Real.exp_pos _) hT)

theorem brownianScale_atTop : Tendsto brownianScale atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [log_time_eventually_pos,eventually_ge_atTop ((max b 0)^2)] with T hT hb
  have h := mul_le_mul_of_nonneg_left hT.2 hT.1.le
  have hh : (max b 0)^2≤T*Real.log T := hb.trans (by simpa using h)
  have hh' := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (le_max_right _ _)] at hh'
  exact (le_max_left _ _).trans hh'

theorem brownian_scale_ratio_zero : Tendsto (fun T : ℝ => T/(brownianScale T)^2) atTop (𝓝 0) := by
  have H : Tendsto (fun T : ℝ => 1/Real.log T) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  apply H.congr'
  filter_upwards [log_time_eventually_pos] with T hT
  have hlog : 0<Real.log T := zero_lt_one.trans_le hT.2
  rw [brownianScale,Real.sq_sqrt (mul_nonneg hT.1.le hlog.le)]
  field_simp [hT.1.ne',hlog.ne']

theorem brownian_log_ratio_half :
    Tendsto (fun T : ℝ => T*Real.log (brownianScale T)/(brownianScale T)^2) atTop (𝓝 (1/2)) := by
  have hh : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hh' := hh.comp Real.tendsto_log_atTop
  have H : Tendsto (fun T : ℝ => (1+Real.log (Real.log T)/Real.log T)/2) atTop (𝓝 (1/2)) := by
    simpa only [Function.comp_def,add_zero] using (hh'.const_add 1).div_const 2
  apply H.congr'
  filter_upwards [log_time_eventually_pos] with T hT
  have hlog : 0<Real.log T := zero_lt_one.trans_le hT.2
  rw [brownianScale,Real.sq_sqrt (mul_nonneg hT.1.le hlog.le),
    Real.log_sqrt (mul_nonneg hT.1.le hlog.le),Real.log_mul hT.1.ne' hlog.ne']
  field_simp [hT.1.ne',hlog.ne']

theorem harmonic_brownian_ratio_half :
    Tendsto (fun T : ℝ => T/(brownianScale T)^2*(harmonic ⌊brownianScale T⌋₊:ℝ))
      atTop (𝓝 (1/2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' brownian_log_ratio_half
    (show Tendsto (fun T => T*Real.log (brownianScale T)/(brownianScale T)^2+T/(brownianScale T)^2)
      atTop (𝓝 (1/2)) by simpa using brownian_log_ratio_half.add brownian_scale_ratio_zero) ?_ ?_
  · filter_upwards [log_time_eventually_pos] with T hT
    rw [show T*Real.log (brownianScale T)/(brownianScale T)^2 = (T/(brownianScale T)^2)*Real.log (brownianScale T) by ring]
    have hA : 0≤brownianScale T := Real.sqrt_nonneg _
    exact mul_le_mul_of_nonneg_left (log_le_harmonic_floor _ hA)
      (div_nonneg hT.1.le (sq_nonneg _))
  · filter_upwards [log_time_eventually_pos,brownianScale_atTop.eventually_ge_atTop (1:ℝ)] with T hT hA
    have hh := mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log _ hA)
      (div_nonneg hT.1.le (sq_nonneg (brownianScale T)))
    exact hh.trans_eq (by ring)

end TaggedAlphaTwo

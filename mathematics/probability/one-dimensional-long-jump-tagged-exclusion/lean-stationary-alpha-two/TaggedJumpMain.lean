import TaggedJumpScale

open Set Filter Finset
open scoped Topology BigOperators
namespace TaggedAlphaTwo

noncomputable def stationaryMarkedExponent (ρ cPlus cMinus θ T : ℝ) : ℂ :=
  ((1-ρ)*T:ℝ) *
    ((cPlus:ℂ)*oneSidedExponent θ (brownianScale T)+
     (cMinus:ℂ)*oneSidedExponent (-θ) (brownianScale T))

theorem scaled_one_sided_marked_jump (θ : ℝ) :
    Tendsto (fun T : ℝ => (T:ℂ)*oneSidedExponent θ (brownianScale T)) atTop
      (𝓝 ((-θ^2/4:ℝ):ℂ)) := by
  let A := brownianScale
  let K := |θ|^3*Real.exp |θ|+2*(2+|θ|)
  let error (T : ℝ) : ℂ := (T:ℂ)*(oneSidedExponent θ (A T) -
      quadraticRate θ (A T)*(harmonic ⌊A T⌋₊:ℂ))
  have hb : Tendsto (fun T : ℝ => K*(T/(A T)^2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using brownian_scale_ratio_zero.const_mul K
  have he : Tendsto error atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g:=fun T => K*(T/(A T)^2))
      (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hb
    filter_upwards [log_time_eventually_pos,brownianScale_atTop.eventually_ge_atTop (2:ℝ)] with T hT hA
    have hh := mul_le_mul_of_nonneg_left (one_sided_tsum_error θ (A T) hA) hT.1.le
    unfold error
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT.1]
    exact hh.trans_eq (by dsimp [K]; ring)
  have hH : Tendsto (fun T : ℝ => (T:ℂ)*quadraticRate θ (A T)*(harmonic ⌊A T⌋₊:ℂ)) atTop
      (𝓝 ((-θ^2/4:ℝ):ℂ)) := by
    have hreal := harmonic_brownian_ratio_half.const_mul (-θ^2/2)
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    have hh : Tendsto (fun T : ℝ => (((-θ^2/2)*(T/(A T)^2*(harmonic ⌊A T⌋₊:ℝ)):ℝ) : ℂ))
      atTop (𝓝 ((-θ^2/4:ℝ):ℂ)) := by
      simpa only [Function.comp_def,show -θ^2/2*(1/2) = -θ^2/4 by ring] using hc
    apply hh.congr'
    filter_upwards with T
    unfold quadraticRate
    norm_cast
    ring
  have main := he.add hH
  rw [zero_add] at main
  apply main.congr'
  filter_upwards with T
  dsimp [error]
  ring

theorem asymmetric_boundary_marked_exponent (ρ cPlus cMinus θ : ℝ) :
    Tendsto (stationaryMarkedExponent ρ cPlus cMinus θ) atTop
      (𝓝 ((-θ^2*(1-ρ)*(cPlus+cMinus)/4:ℝ):ℂ)) := by
  have h := (((scaled_one_sided_marked_jump θ).const_mul (cPlus:ℂ)).add
    ((scaled_one_sided_marked_jump (-θ)).const_mul (cMinus:ℂ))).const_mul ((1-ρ:ℝ):ℂ)
  have hh : Tendsto (fun T : ℝ => ((1-ρ:ℝ):ℂ)*
      ((cPlus:ℂ)*((T:ℂ)*oneSidedExponent θ (brownianScale T))+
       (cMinus:ℂ)*((T:ℂ)*oneSidedExponent (-θ) (brownianScale T)))) atTop
      (𝓝 ((-θ^2*(1-ρ)*(cPlus+cMinus)/4:ℝ):ℂ)) := by
    convert h using 1
    · push_cast; ring
  apply hh.congr'
  filter_upwards with T
  unfold stationaryMarkedExponent
  push_cast
  ring

end TaggedAlphaTwo

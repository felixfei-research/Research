import KleinGordonGGSZCanonicalMatching
import KleinGordonStokesCoefficientNormalization

open Set Filter MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1700000

/-- The original absolutely convergent Stokes-series formula for the
external GGSZ-normalized stable and unstable profiles on z=−ir.
The assumptions are precisely their explicit profile interface;
the independent existence/analyticity theorem of GGSZ is an
external mathematical input. No nonvanishing of the coefficient
or full breather-exclusion theorem is asserted. -/
theorem ggsz_stokes_series_formula_of_external_profiles
    (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (Gu Gs : ℂ→Wiener) (T κ : ℝ) (hT : 0<T) (hκ : 0≤κ)
    (hu : GGSZProfile (shiftedOddCoefficient c) Gu (-Complex.I) T κ)
    (hs : GGSZProfile (shiftedOddCoefficient c) Gs Complex.I T κ) :
    Summable (fun k=>‖stokesThirdSeriesTerm c k‖) ∧
    Tendsto (fun r:ℝ=>Complex.exp ((r:ℂ)*(firstOddResonance:ℂ)) • (Gu (r:ℂ)-Gs (r:ℂ)))
      atTop (nhds ((∑' k,stokesThirdSeriesTerm c k) • thirdSineVector)) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let μ : ℂ := (firstOddResonance:ℂ)
  obtain ⟨habs,r0,hr0,hr01,hjump⟩ := actual_borel_lateral_stokes_series_formula c C q hc3 hC hq hc
  let x := r0/4
  let Y := r0/4
  have hx : 0<x := by unfold x;positivity
  have hy : 0<Y := by unfold Y;positivity
  have hxy : x+Y<r0 := by unfold x Y;linarith
  let wp := μ+(x:ℂ)+Complex.I*(Y:ℂ)
  let wm := μ+(x:ℂ)-Complex.I*(Y:ℂ)
  let B := ‖wp‖
  let pp := (B:ℂ)⁻¹*wp
  let pm := (B:ℂ)⁻¹*wm
  have hμ : 0<firstOddResonance := by linarith [firstOddResonance_range.1]
  have hwr : wp.re=firstOddResonance+x := by unfold wp μ;simp [Complex.mul_re]
  have hwi : wp.im=Y := by unfold wp μ;simp [Complex.mul_im]
  have hwm : wm=star wp := by
    apply Complex.ext <;> simp [wm,wp,μ,Complex.mul_re,Complex.mul_im]
  have hB : 0<B := by unfold B;apply norm_pos_iff.mpr;intro h;rw [h,Complex.zero_re] at hwr;linarith
  have hB' : (B:ℂ)≠0 := by exact_mod_cast hB.ne'
  have hpn : ‖pp‖=1 := by unfold pp;rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB];change B⁻¹*B=1;exact inv_mul_cancel₀ hB.ne'
  have hmn : ‖pm‖=1 := by unfold pm;rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB,hwm,norm_star];change B⁻¹*B=1;exact inv_mul_cancel₀ hB.ne'
  have hpr : 0<pp.re := by
    unfold pp
    rw [←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hwr]
    positivity
  have hmr : 0<pm.re := by
    unfold pm
    rw [←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hwm]
    change 0<B⁻¹*wp.re
    rw [hwr];positivity
  have hpu : 0<(-Complex.I*pp).re := by
    rw [Complex.mul_re]
    simp only [Complex.neg_re,Complex.I_re,neg_zero,zero_mul,Complex.neg_im,Complex.I_im,neg_mul,one_mul,zero_sub,neg_neg]
    unfold pp
    rw [←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,hwi]
    positivity
  have hms : 0<(Complex.I*pm).re := by
    rw [Complex.mul_re]
    simp only [Complex.I_re,zero_mul,Complex.I_im,one_mul,zero_sub]
    unfold pm
    rw [←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,hwm]
    change 0< -(B⁻¹*(-wp.im))
    rw [hwi,mul_neg,neg_neg];positivity
  obtain ⟨Ru,hRu,hequ⟩ := actual_canonical_matches_ggsz_profile c C q hc3 hC hq hc Gu
    (-Complex.I) pp T κ (Or.inr rfl) hT hκ hpn hpr hpu hu
  obtain ⟨Rs,hRs,heqs⟩ := actual_canonical_matches_ggsz_profile c C q hc3 hC hq hc Gs
    Complex.I pm T κ (Or.inl rfl) hT hκ hmn hmr hms hs
  have hJ := hjump x Y hx hy hxy
  change Tendsto (fun r:ℝ=>Complex.exp ((r:ℂ)*μ) •
    (actualBorelLaplaceRay U pp (r:ℂ)-actualBorelLaplaceRay U pm (r:ℂ))) atTop _ at hJ
  refine ⟨habs,hJ.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (max Ru Rs)] with r hr
  rw [hequ r ((le_max_left _ _).trans_lt hr),heqs r ((le_max_right _ _).trans_lt hr)]

end KGActual
#print axioms KGActual.ggsz_stokes_series_formula_of_external_profiles

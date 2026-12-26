import KleinGordonAbsoluteEndpointRate

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1800000

theorem slit_nonresonant_denominator_lower (p : ℂ) (hp : ‖p-(firstOddResonance:ℂ)‖<1/2) (n : ℤ) (hn : n%2=1) (h3 : ¬(n=3 ∨ n= -3)) :
    1≤‖p^2-((n:ℂ)^2-1)‖ := by
  let μ : ℂ := (firstOddResonance:ℂ)
  have hμnorm : ‖μ‖=firstOddResonance := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [firstOddResonance_range.1])]
  have hμ2 : μ^2=8 := by change ((firstOddResonance:ℝ):ℂ)^2=8;exact_mod_cast firstOddResonance_sq
  have hμ := firstOddResonance_range
  have h1 : 1<‖p‖ := by
    have h := norm_sub_norm_le μ p
    rw [norm_sub_rev,hμnorm] at h
    linarith
  have h4 : ‖p‖<4 := by
    have h := norm_sub_norm_le p μ
    rw [hμnorm] at h
    linarith
  rcases odd_lambda_beyond_third n hn h3 with h|h
  · have hl : (n:ℂ)^2-1=0 := by exact_mod_cast h
    rw [hl,sub_zero,norm_pow]
    nlinarith [sq_nonneg (‖p‖-1)]
  · have he : ((n:ℝ)^2-1 : ℝ)=‖(n:ℂ)^2-1‖ := by
      rw [show (n:ℂ)^2-1=(((n:ℝ)^2-1:ℝ):ℂ) by push_cast;rfl,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤(n:ℝ)^2-1)]
    have hd := norm_sub_norm_le ((n:ℂ)^2-1) (p^2)
    rw [←he,norm_pow,norm_sub_rev] at hd
    nlinarith [mul_pos (sub_pos.mpr h4) (show 0<4+‖p‖ by positivity)]

theorem actual_slit_resonant_projection_bound (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p : ℂ) (hp : p∈FirstOpenDomain) (hp0 : p≠0) (hnear : ‖p-(firstOddResonance:ℂ)‖<1/2) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let G := nonlinearAnalyticSource c U
    let μ : ℂ := (firstOddResonance:ℂ)
    ‖(p-μ) • U p-(p+μ)⁻¹ • thirdResonantProjection (G p)‖≤‖p-μ‖*‖G p‖ := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let G := nonlinearAnalyticSource c U
  let μ : ℂ := (firstOddResonance:ℂ)
  have hμnorm : ‖μ‖=firstOddResonance := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [firstOddResonance_range.1])]
  have hpm : p+μ≠0 := by
    have h := norm_sub_norm_le (2*μ) (μ-p)
    rw [show 2*μ-(μ-p)=p+μ by ring,norm_mul,Complex.norm_ofNat,hμnorm,norm_sub_rev] at h
    apply norm_pos_iff.mp
    linarith [firstOddResonance_range.1]
  have hμ2 : μ^2=8 := by
    change ((firstOddResonance:ℝ):ℂ)^2=8
    exact_mod_cast firstOddResonance_sq
  have hUodd := actual_domain_field_odd c C q hc3 hC hq hc p hp hp0
  have he := actual_domain_mode_eq c C q hc3 hC hq hc p hp hp0
  let R : Wiener := (p-μ) • U p-(p+μ)⁻¹ • thirdResonantProjection (G p)
  change ‖R‖≤‖p-μ‖*‖G p‖
  rw [wiener_norm_eq,wiener_norm_eq,←tsum_mul_left]
  apply Summable.tsum_le_tsum
  · intro n
    have hR : R n=(p-μ)*U p n-(p+μ)⁻¹*((if n=3 ∨ n= -3 then 1 else 0)*G p n) := by
      simp only [R,lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,thirdResonantProjection_apply]
    rw [hR]
    by_cases hn3 : n=3 ∨ n= -3
    · have hl : (n:ℂ)^2-1=8 := by rcases hn3 with rfl|rfl <;> norm_num
      have h : (p+μ)*((p-μ)*U p n)=G p n := by
        have hEq := he n
        rw [hl] at hEq
        linear_combination hEq - hμ2*U p n
      have hres : (p-μ)*U p n=(p+μ)⁻¹*G p n := by
        apply (mul_left_cancel₀ hpm)
        rw [h,mul_inv_cancel_left₀ hpm]
      rw [if_pos hn3,one_mul,hres,sub_self,norm_zero]
      positivity
    · rw [if_neg hn3,zero_mul,mul_zero,sub_zero,norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      by_cases hn : n%2=1
      · have hd := mul_le_mul_of_nonneg_right (slit_nonresonant_denominator_lower p hnear n hn hn3) (norm_nonneg (U p n))
        rw [one_mul,←norm_mul,he n] at hd
        exact hd
      · rw [hUodd n hn,norm_zero]
        positivity
  · exact wiener_summable _
  · exact (wiener_summable _).mul_left _


theorem thirdResonantProjection_norm_le (v : Wiener) : ‖thirdResonantProjection v‖≤‖v‖ := by
  have h := wienerDiagonal_norm_bound (fun n=>if n=3 ∨ n= -3 then 1 else 0) 1 zero_le_one
    (fun n=>by dsimp only;split_ifs <;> norm_num) v
  simpa only [one_mul] using h

end KGActual
#print axioms KGActual.actual_slit_resonant_projection_bound
#print axioms KGActual.thirdResonantProjection_norm_le

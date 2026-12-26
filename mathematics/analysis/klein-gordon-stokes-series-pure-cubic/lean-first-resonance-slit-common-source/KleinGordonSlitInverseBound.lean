import KleinGordonLogSlitGeometry

open scoped ENNReal NNReal
open Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

theorem actual_domain_field_odd (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p : ℂ) (hp : p∈FirstOpenDomain) (hp0 : p≠0) :
    WienerParity (diskExtendedBorel c C q hc3 hC hq hc p) 1 := by
  obtain ⟨a,b,ha,hab,hb,W,hW,hState⟩ := actual_local_history_family c C q hc3 hC hq hc p hp hp0
  have h := (mem_of_mem_nhds hState).1
  have he := mem_of_mem_nhds (actual_history_family_aligned c C q hc3 hC hq hc p hp a b ha hab hb W hW hState) 1 ⟨zero_le_one,le_rfl⟩
  rw [Complex.ofReal_one,one_mul] at he
  intro n hn
  have hn0 := h.odd 1 n hn
  rw [he,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_eq_zero] at hn0
  exact hn0.resolve_left hp0

theorem actual_domain_mode_eq (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p : ℂ) (hp : p∈FirstOpenDomain) (hp0 : p≠0) (n : ℤ) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    (p^2-((n:ℂ)^2-1))*U p n=nonlinearAnalyticSource c U p n := by
  rcases hp with hn|hd
  · exact (actual_extended_nonreal_integral_equation c C q hc3 hC hq hc p hn).2.2 n
  · have hgood : diskRayGood 1 p := by
      refine ⟨hp0,?_⟩
      simpa only [one_pow,mul_one,firstOddResonance_sq] using (sq_lt_sq₀ (norm_nonneg p) ((norm_nonneg p).trans hd.le)).2 hd
    exact (actual_disk_integral_equation c C q hc3 hC hq hc p hgood).2.2 n

/-- The first-resonant denominator is uniformly controlled by its actual
distance from the pole in a full complex neighborhood, including the
outside of the first disk. -/
theorem slit_denominator_lower (p : ℂ) (hp : ‖p-(firstOddResonance:ℂ)‖<1/2) (n : ℤ) (hn : n%2=1) :
    ‖p-(firstOddResonance:ℂ)‖≤‖p^2-((n:ℂ)^2-1)‖ := by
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
  by_cases h3 : n=3 ∨ n= -3
  · have hl : (n:ℂ)^2-1=8 := by rcases h3 with rfl|rfl <;> norm_num
    rw [hl,←hμ2,show p^2-μ^2=(p-μ)*(p+μ) by ring,norm_mul]
    have hplus : 1≤‖p+μ‖ := by
      have h := norm_sub_norm_le (2*μ) (μ-p)
      rw [show 2*μ-(μ-p)=p+μ by ring,norm_mul,Complex.norm_ofNat,hμnorm,norm_sub_rev] at h
      linarith
    exact le_mul_of_one_le_right (norm_nonneg _) hplus
  · rcases odd_lambda_beyond_third n hn h3 with h|h
    · have hl : (n:ℂ)^2-1=0 := by exact_mod_cast h
      rw [hl,sub_zero,norm_pow]
      nlinarith [sq_nonneg (‖p‖-1)]
    · have he : ((n:ℝ)^2-1 : ℝ)=‖(n:ℂ)^2-1‖ := by
        rw [show (n:ℂ)^2-1=(((n:ℝ)^2-1:ℝ):ℂ) by push_cast;rfl,
          Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤(n:ℝ)^2-1)]
      have hd := norm_sub_norm_le ((n:ℂ)^2-1) (p^2)
      rw [←he,norm_pow,norm_sub_rev] at hd
      nlinarith [mul_pos (sub_pos.mpr h4) (show 0<4+‖p‖ by positivity)]

theorem actual_slit_inverse_bound (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p : ℂ) (hp : p∈FirstOpenDomain) (hp0 : p≠0) (hμ : p≠(firstOddResonance:ℂ))
    (hnear : ‖p-(firstOddResonance:ℂ)‖<1/2) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    ‖U p‖≤(‖p-(firstOddResonance:ℂ)‖)⁻¹*‖nonlinearAnalyticSource c U p‖ := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let G := nonlinearAnalyticSource c U
  let δ := ‖p-(firstOddResonance:ℂ)‖
  have hδ : 0<δ := norm_pos_iff.mpr (sub_ne_zero.mpr hμ)
  have hor := actual_domain_field_odd c C q hc3 hC hq hc p hp hp0
  have he := actual_domain_mode_eq c C q hc3 hC hq hc p hp hp0
  change ‖U p‖≤δ⁻¹*‖G p‖
  rw [wiener_norm_eq,wiener_norm_eq,←tsum_mul_left]
  apply Summable.tsum_le_tsum
  · intro n
    by_cases hn : n%2=1
    · have h := mul_le_mul_of_nonneg_right (slit_denominator_lower p hnear n hn) (norm_nonneg (U p n))
      change δ*‖U p n‖≤‖p^2-((n:ℂ)^2-1)‖*‖U p n‖ at h
      have he' : (p^2-((n:ℂ)^2-1))*U p n=G p n := he n
      rw [←norm_mul (p^2-((n:ℂ)^2-1)) (U p n),he'] at h
      have hD := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hδ.le)
      rw [←mul_assoc,inv_mul_cancel₀ hδ.ne',one_mul] at hD
      exact hD
    · rw [hor n hn,norm_zero]
      positivity
  · exact wiener_summable _
  · exact (wiener_summable _).mul_left _

end KGActual
#print axioms KGActual.actual_slit_inverse_bound

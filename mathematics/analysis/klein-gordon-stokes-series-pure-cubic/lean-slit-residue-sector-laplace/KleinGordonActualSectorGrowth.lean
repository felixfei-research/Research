import KleinGordonRayGrowthBootstrap

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2600000

/-- Exponential-type bound of the actual common holomorphic field and
complete source along every closed angular subsector of either nonreal
half-plane. Uniformity follows from uniform disk seed and directional
inverse loss, not from separate finite continuations. -/
theorem actual_sector_exponential_growth (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (η : ℝ) (hη : 0<η) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let G := nonlinearAnalyticSource c U
    ∃ B ν : ℝ,0<B ∧ 0<ν ∧ ∀ p : ℂ, ‖p‖=1 → η≤|p.im| →
      ∀ t : ℝ,0<t→‖U ((t:ℂ)*p)‖≤B*Real.exp (ν*t) ∧
      ‖G ((t:ℂ)*p)‖≤B*Real.exp (ν*t) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let G := nonlinearAnalyticSource c U
  let d := shiftedOddCoefficient c
  obtain ⟨A,hA,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  obtain ⟨S,hS,hseed⟩ := actual_disk_field_compact_bound c C q hc3 hC hq hc 1 (by linarith [firstOddResonance_range.1])
  let M := 1/η
  let B := 8*(S+1)
  let ν := 16*(M+1)*A*B
  have hM : 0≤M := by unfold M;positivity
  have hB : 0<B := by unfold B;positivity
  have hν : 0<ν := by unfold ν;positivity
  refine ⟨B,ν,hB,hν,?_⟩
  intro p hp hpi t ht
  have hpim : p.im≠0 := by intro h;rw [h,abs_zero] at hpi;linarith
  let f := canonicalGermRay c C q hc3 hC hq hc p
  obtain ⟨hfc,hfo,hcont,_,hfs,hmode⟩ := canonicalGermRay_spec c C q hc3 hC hq hc p hpim
  have hfEq : ∀ s : ℝ,0≤s→ f s=p • U ((s:ℂ)*p) := by
    intro s hs
    have h := complexBorelContinuation_matches_ray c C q hc3 hC hq hc p hpim s hs
    by_cases h0 : s=0
    · subst s
      simpa [f,U,diskExtendedBorel,complexBorelContinuation,diskRayGood] using h
    · have him : (((s:ℂ)*p):ℂ).im≠0 := by
        rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
        exact mul_ne_zero h0 hpim
      rw [←diskExtendedBorel_nonreal c C q hc3 hC hq hc _ him] at h
      exact h
  have hfseed : ∀ s∈Icc (0:ℝ) 1,‖f s‖≤S := by
    intro s hs
    rw [hfEq s hs.1,norm_smul,hp,one_mul]
    exact hseed _ (by rw [norm_mul,hp,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1];exact hs.2)
  have hfInv : ∀ s : ℝ,1≤s→‖f s‖≤M*‖rayNonlinear d f s‖ := by
    intro s hs
    have hfsEq : f s=rayInverseCLM p s 1 zero_lt_one hs hpim (rayNonlinear d f s) := by
      ext n
      by_cases hn : n%2=1
      · rw [rayInverseCLM_apply,←hmode s (by linarith) n,←mul_assoc,mul_comm (rayInverseMultiplier (p*(s:ℂ)) n),rayInverseMultiplier_exact p s (by linarith) hpim n hn,one_mul]
      · rw [hfo s n hn,rayInverse_even_zero p s 1 zero_lt_one hs hpim _ n hn]
    have hnorm : ‖rayInverseCLM p s 1 zero_lt_one hs hpim‖≤M := by
      refine (rayInverseCLM_opNorm p s 1 zero_lt_one hs hpim).trans ?_
      rw [hp,one_pow,mul_one,mul_one]
      exact one_div_le_one_div_of_le hη hpi
    calc
      _ = ‖rayInverseCLM p s 1 zero_lt_one hs hpim (rayNonlinear d f s)‖ := by rw [←hfsEq]
      _ ≤ ‖rayInverseCLM p s 1 zero_lt_one hs hpim‖*‖rayNonlinear d f s‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
  have hAll : ∀ s : ℝ,0≤s→‖f s‖≤B*rayGrowthWeight ν s :=
    actual_ray_growth_bootstrap d A hA hcoef f hfc hcont hfs 1 M S zero_lt_one hM hS hfseed hfInv
  have hsmall : A*B*(4/ν)≤1/2 := by
    have he : A*B*(4/ν)=1/(4*(M+1)) := by unfold ν;field_simp [show M+1≠0 by positivity,show A≠0 by linarith,hB.ne'];norm_num
    rw [he]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hnon := rayNonlinear_weighted_bound d A hA hcoef f hfc hcont ν B t hν hB.le (fun s hs=>hAll s hs.1) hsmall t ⟨ht.le,le_rfl⟩ (hfs t ht.le)
  have hk0 : 0≤A*B*(4/ν) := by positivity
  have hnon' : ‖rayNonlinear d f t‖≤B*rayGrowthWeight ν t := by
    refine hnon.trans ?_
    have hh : 2*(A*B*(4/ν))^2≤1 := by nlinarith [mul_nonneg hk0 (sub_nonneg.mpr hsmall)]
    have h := mul_le_mul_of_nonneg_right hh (mul_nonneg hB.le (rayGrowthWeight_nonnegative ν t))
    nlinarith
  have htIm : (((t:ℂ)*p):ℂ).im≠0 := by
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact mul_ne_zero ht.ne' hpim
  have hEq := actual_extended_nonreal_integral_equation c C q hc3 hC hq hc ((t:ℂ)*p) htIm
  have hGe : rayNonlinear d f t=p • G ((t:ℂ)*p) :=
    actual_ray_source_matches_complex c U p f t hfc (fun s hs=>hfEq s hs.1) t ⟨ht.le,le_rfl⟩ hEq.2.1
  have hw := rayGrowthWeight_upper ν t hν.le ht.le
  have hfU := hAll t ht.le
  rw [hfEq t ht.le,norm_smul,hp,one_mul] at hfU
  rw [hGe,norm_smul,hp,one_mul] at hnon'
  exact ⟨hfU.trans (mul_le_mul_of_nonneg_left hw hB.le),hnon'.trans (mul_le_mul_of_nonneg_left hw hB.le)⟩

end KGActual
#print axioms KGActual.actual_sector_exponential_growth

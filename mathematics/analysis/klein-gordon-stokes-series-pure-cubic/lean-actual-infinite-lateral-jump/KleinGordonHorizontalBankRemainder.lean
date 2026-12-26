import KleinGordonBankLogMajorant

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2300000

/-- Actual normalized remainder primitive on a horizontal bank segment.
The bound is independent of the nonzero height, so dominated
approximation to either bank is rigorous. -/
theorem actual_horizontal_bank_remainder (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (R : Wiener) (L r0 : ℝ) (hL : 0≤L) (hr0 : 0<r0) (hr01 : r0<1/2)
    (hR : ∀ p : ℂ,‖p-(firstOddResonance:ℂ)‖<r0→(firstOddResonance:ℂ)-p∈Complex.slitPlane→
      ‖diskExtendedBorel c C q hc3 hC hq hc p-(p-(firstOddResonance:ℂ))⁻¹ • R‖≤
        L*(1+|Real.log ‖p-(firstOddResonance:ℂ)‖|))
    (r x y : ℝ) (hr : 0≤r) (hx : 0≤x) (hy : y≠0) (hxy : x+|y|<r0) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let Q := normalizedRemainderPrimitive U (r:ℂ) R
    let a : ℂ := (firstOddResonance:ℂ)+Complex.I*(y:ℂ)
    ‖Q (a+(x:ℂ))-Q a‖≤L*bankLogIntegral r x := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let Q := normalizedRemainderPrimitive U (r:ℂ) R
  let μ : ℂ := (firstOddResonance:ℂ)
  let a : ℂ := μ+Complex.I*(y:ℂ)
  let F : ℂ→Wiener := fun p=>Complex.exp (-(r:ℂ)*(p-μ)) • (U p-(p-μ)⁻¹ • R)
  let p : ℝ→ℂ := fun s=>a+(s:ℂ)
  have hgeo (s : ℝ) (hs : s∈Icc 0 x) :
      p s∈FirstOpenDomain ∧ μ-p s∈Complex.slitPlane ∧ ‖p s-μ‖<r0 ∧ s≤‖p s-μ‖ := by
    have hi : (p s).im=y := by simp [p,a,μ,Complex.add_im,Complex.mul_im]
    have he : p s-μ=(s:ℂ)+Complex.I*(y:ℂ) := by unfold p a;ring
    refine ⟨Or.inl (hi ▸ hy),?_,?_,?_⟩
    · rw [Complex.mem_slitPlane_iff]
      right
      rw [Complex.sub_im,Complex.ofReal_im,zero_sub,hi,neg_ne_zero]
      exact hy
    · rw [he]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1,Real.norm_eq_abs]
      linarith [hs.2]
    · rw [he]
      have hh := Complex.abs_re_le_norm ((s:ℂ)+Complex.I*(y:ℂ))
      simpa [Complex.add_re,Complex.mul_re,abs_of_nonneg hs.1] using hh
  have hd (s : ℝ) (hs : s∈uIcc (0:ℝ) x) : HasDerivAt Q (F (a+(s:ℂ)*1)) (a+(s:ℂ)*1) := by
    rw [uIcc_of_le hx] at hs
    have hh := hgeo s hs
    have h := actual_normalized_remainder_primitive_deriv c C q hc3 hC hq hc (r:ℂ) R (p s) hh.1 hh.2.1
    simpa only [p,mul_one,Q,F,μ] using h
  have hFc : ContinuousOn (fun s:ℝ=>F (p s)) (Icc 0 x) := by
    intro s hs
    have hg := hgeo s hs
    have hu : ContinuousAt U (p s) := (diskExtendedBorel_analyticAt_domain c C q hc3 hC hq hc _ hg.1).continuousAt
    have hδ : p s-μ≠0 := by intro h;exact (Complex.slitPlane_ne_zero hg.2.1) (by rw [←neg_sub,h,neg_zero])
    have hpC : Continuous p := by unfold p;fun_prop
    have hF0 : ContinuousAt F (p s) :=
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).smul
        (hu.sub (((continuousAt_id.sub continuousAt_const).inv₀ hδ).smul continuousAt_const))
    exact (ContinuousAt.comp (f:=p) (g:=F) (x:=s) hF0 hpC.continuousAt).continuousWithinAt
  have hFc' : ContinuousOn (fun s:ℝ=>F (a+(s:ℂ)*1)) (uIcc 0 x) := by
    rw [uIcc_of_le hx]
    simpa only [mul_one,p] using hFc
  have hPath := affine_path_primitive_integral Q F a 1 0 x hd hFc'
  have he : (∫ s in 0..x,F (p s))=Q (a+(x:ℂ))-Q a := by simpa [p] using hPath
  have hi : IntervalIntegrable (fun s=>F (p s)) volume 0 x := by rw [←uIcc_of_le hx] at hFc;exact hFc.intervalIntegrable
  have hfBound (s : ℝ) (hs : s∈Ioc 0 x) : ‖F (p s)‖≤L*bankLogMajorant r s := by
    obtain ⟨hp,hs0,hnear,hlo⟩ := hgeo s (Ioc_subset_Icc_self hs)
    have hδ : 0<‖p s-μ‖ := hs.1.trans_le hlo
    have hδ1 : ‖p s-μ‖<1 := hnear.trans (by linarith)
    have hlog : |Real.log ‖p s-μ‖|≤|Real.log s| := by
      rw [abs_of_neg (Real.log_neg hδ hδ1),abs_of_neg (Real.log_neg hs.1 (hlo.trans_lt hδ1))]
      linarith [Real.log_le_log hs.1 hlo]
    have hRe : (-(r:ℂ)*(p s-μ)).re= -r*s := by
      simp [p,a,μ,Complex.mul_re,Complex.add_re,Complex.sub_re,Complex.neg_re]
    unfold F
    rw [norm_smul,Complex.norm_exp,hRe]
    calc
      _ ≤ Real.exp (-r*s)*(L*(1+|Real.log ‖p s-μ‖|)) :=
        mul_le_mul_of_nonneg_left (hR _ hnear hs0) (Real.exp_nonneg _)
      _ ≤ Real.exp (-r*s)*(L*(1+|Real.log s|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_left hlog _) hL) (Real.exp_nonneg _)
      _ = _ := by unfold bankLogMajorant;ring
  change ‖Q (a+(x:ℂ))-Q a‖≤L*bankLogIntegral r x
  rw [←he]
  calc
    _ ≤ ∫ s in 0..x,‖F (p s)‖ := intervalIntegral.norm_integral_le_integral_norm hx
    _ = ∫ s in Ioc (0:ℝ) x,‖F (p s)‖ := intervalIntegral.integral_of_le hx
    _ ≤ ∫ s in Ioc (0:ℝ) x,L*bankLogMajorant r s := by
      apply integral_mono_ae (hi.norm.1) ((bankLogMajorant_integrable r x hr hx).const_mul L)
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=x))] with s hs using hfBound s hs
    _ = _ := by unfold bankLogIntegral;exact MeasureTheory.integral_const_mul _ _

end KGActual
#print axioms KGActual.actual_horizontal_bank_remainder

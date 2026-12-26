import KleinGordonCommonDiskContinuation

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000

theorem actual_disk_aligned_history (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p0 : ℂ) (hp0 : diskRayGood 1 p0) :
    ∃ b≥1,∃ f : ℝ→Wiener,RayState (shiftedOddCoefficient c) p0 b f ∧
      ∀ t∈Icc 0 1, f t=p0 • diskExtendedBorel c C q hc3 hC hq hc ((t:ℂ)*p0) := by
  obtain ⟨a,b,ha,hab,hb,U,hU,hState⟩ := actual_disk_history_to_one c C q hc3 hC hq hc p0 hp0
  let g := segmentCutoff b (ha.le.trans hab) (U p0)
  let V := diskExtendedBorel c C q hc3 hC hq hc
  have hg : RayState (shiftedOddCoefficient c) p0 b g := (mem_of_mem_nhds hState).1
  refine ⟨b,hb,g,hg,?_⟩
  intro t ht
  let tt : Icc 0 b := ⟨t,ht.1,ht.2.trans hb⟩
  rw [show g t=U p0 tt from segmentCutoff_val b (ha.le.trans hab) (U p0) tt]
  have hA : AnalyticAt ℂ (fun p=>U p tt) p0 :=
    AnalyticAt.comp (g:=fun v:HistorySpace b=>v tt) (f:=U) (x:=p0)
      (ContinuousLinearMap.analyticAt (𝕜:=ℂ) (E:=HistorySpace b) (F:=Wiener) (ContinuousMap.evalCLM ℂ tt) (U p0)) hU
  have hcomp : ContinuousAt (fun p : ℂ=>(t:ℂ)*p) p0 := by fun_prop
  have hV : AnalyticAt ℂ V ((t:ℂ)*p0) := by
    by_cases ht0 : t=0
    · subst t
      rw [Complex.ofReal_zero,zero_mul]
      obtain ⟨_,hr,hgerm⟩ := actual_wiener_holomorphic_germ c C q hc3 hC hq hc
      have he := diskExtendedBorel_germ_overlap c C q hc3 hC hq hc
      exact (hgerm.analyticOnNhd 0 (by rw [EMetric.mem_ball,edist_self];exact hr)).congr he.symm
    · apply diskExtendedBorel_analyticAt_nonzero_disk c C q hc3 hC hq hc
      refine ⟨mul_ne_zero (by exact_mod_cast ht0) hp0.1,?_⟩
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1,mul_pow,one_pow,mul_one]
      have ht2 : t^2≤1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
      have hd : ‖p0‖^2<8 := by simpa using hp0.2
      nlinarith [mul_nonneg (sq_nonneg ‖p0‖) (sub_nonneg.mpr ht2)]
  have hVp : ContinuousAt (fun p:ℂ=>p • V ((t:ℂ)*p)) p0 :=
    continuousAt_id.smul (hV.continuousAt.comp hcomp)
  apply nonreal_local_extension_unique (fun p=>U p tt) (fun p=>p • V ((t:ℂ)*p)) p0 hA.continuousAt hVp
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  let d := shiftedOddCoefficient c
  have hdOdd : ∀ n,¬Odd (n+3)→d n=0 := fun n hn=>if_neg hn
  filter_upwards [hState] with p hpState hp
  obtain ⟨hs,hseed⟩ := hpState
  let h := segmentCutoff b (ha.le.trans hab) (U p)
  let Q := max L ‖U p‖
  have hQ : 1≤Q := hL.trans (le_max_left _ _)
  have hLQ : L≤Q := le_max_left _ _
  have hUQ : ‖U p‖≤Q := le_max_right _ _
  have hdQ : ∀ n,‖d n‖≤Q^(n+1) := fun n=>(hcoef n).trans (pow_le_pow_left₀ (by linarith) hLQ _)
  obtain ⟨f,hfc,hfo,hfg,hcont,hfs,hfe⟩ := actual_global_real_ray_of_seed d p hp b (ha.trans_le hab) h hs Q hQ
    (fun s _=>(segmentCutoff_bound b (ha.le.trans hab) (U p) s).trans hUQ) hdQ hdOdd
  have hf : ActualGermRay c p f := ⟨hfc,hfo,hcont,⟨a,ha,fun s hs=>(hfg s (hs.2.trans hab)).trans (hseed s hs)⟩,hfs,hfe⟩
  have hEq := actual_germ_ray_unique c C q hq hc p hp f (canonicalGermRay c C q hc3 hC hq hc p) hf (canonicalGermRay_spec c C q hc3 hC hq hc p hp)
  have hUeq : U p tt=canonicalGermRay c C q hc3 hC hq hc p t := by
    rw [←hEq,hfg t (ht.2.trans hb)]
    exact (segmentCutoff_val b (ha.le.trans hab) (U p) tt).symm
  rw [hUeq,complexBorelContinuation_matches_ray c C q hc3 hC hq hc p hp t ht.1]
  congr 1
  by_cases hz : t=0
  · subst t
    simp [V,diskExtendedBorel,complexBorelContinuation,diskRayGood]
  · have hnr : (((t:ℂ)*p):ℂ).im≠0 := by
      rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      exact mul_ne_zero hz hp
    exact (diskExtendedBorel_nonreal c C q hc3 hC hq hc _ hnr).symm

/-- The fully nonlinear complex segment equation continues through the
real interior before the first nonzero odd resonance. This is not only
analytic interpolation of the nonreal values. -/
theorem actual_disk_integral_equation (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p : ℂ) (hp : diskRayGood 1 p) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    (∀ j : ℕ,IntervalIntegrable (fun s : ℝ=>p • wienerConvolution (U ((s:ℂ)*p))
      (analyticBorelFold U j (((1-s:ℝ):ℂ)*p))) volume 0 1) ∧
    (Summable (fun j=>‖if 3≤j ∧ Odd j then c j • analyticBorelFold U j p else 0‖)) ∧
    ∀ n : ℤ,(p^2-((n:ℂ)^2-1))*U p n=nonlinearAnalyticSource c U p n := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  obtain ⟨b,hb,f,hf,hmatch⟩ := actual_disk_aligned_history c C q hc3 hC hq hc p hp
  have hp0 := hp.1
  have hfc := hf.causal
  have hfold : ∀ (j:ℕ) (t:ℝ), t∈Icc 0 1 → rayFold f j t=p • analyticBorelFold U j ((t:ℂ)*p) :=
    fun j t ht=>actual_rayFold_matches_complex U p f 1 hfc hmatch j t ht
  have hint : ∀ j : ℕ,IntervalIntegrable (fun s : ℝ=>p • wienerConvolution (U ((s:ℂ)*p))
      (analyticBorelFold U j (((1-s:ℝ):ℂ)*p))) volume 0 1 := by
    intro j
    have hi := (boundedIntegrable_convolution_exists wienerConvolutionCLM hf.bounded (rayFold_boundedIntegrable f hf.bounded j) 1).intervalIntegrable (a:=0) (b:=1)
    have his := hi.smul p⁻¹
    apply IntervalIntegrable.congr _ his
    intro s hs
    have hsm : s∈Icc 0 1 := Ioc_subset_Icc_self (by rwa [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at hs)
    have hts : 1-s∈Icc 0 1 := ⟨by linarith [hsm.2],by linarith [hsm.1]⟩
    change p⁻¹ • wienerConvolution (f s) (rayFold f j (1-s))=_
    rw [hmatch s hsm,hfold j (1-s) hts,wienerConvolution_smul_left,wienerConvolution_smul_right,smul_smul,smul_smul,inv_mul_cancel₀ hp0,one_mul]
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  obtain ⟨_,B,hB,hfb⟩ := hf.bounded
  let Q := max L B
  have hQ : 1≤Q := hL.trans (le_max_left _ _)
  have hdQ : ∀ n,‖shiftedOddCoefficient c n‖≤Q^(n+1) := fun n=>(hcoef n).trans (pow_le_pow_left₀ (by linarith) (le_max_left _ _) _)
  have hfs : Summable (fun n=>‖shiftedOddCoefficient c n • rayFold f (n+3) 1‖) :=
    (rayEnvelope_summable Q).of_nonneg_of_le (fun _=>norm_nonneg _) (rayNonlinear_term_bound f hf.bounded hfc _ Q hQ
      (fun s _=>(hfb s).trans (le_max_right _ _)) hdQ 1 ⟨zero_le_one,hQ⟩)
  let A : ℕ→Wiener := fun j=>if 3≤j ∧ Odd j then c j • analyticBorelFold U j p else 0
  have hfold1 : ∀ n,rayFold f (n+3) 1=p • analyticBorelFold U (n+3) p := by
    intro n
    simpa only [Complex.ofReal_one,one_mul] using hfold (n+3) 1 ⟨zero_le_one,le_rfl⟩
  have hterm : ∀ n,shiftedOddCoefficient c n • rayFold f (n+3) 1=p • A (n+3) := by
    intro n
    by_cases hn : Odd (n+3)
    · simp only [shiftedOddCoefficient,if_pos hn,A,show 3≤n+3 by omega,true_and]
      rw [hfold1,smul_smul,smul_smul,mul_comm]
    · simp [shiftedOddCoefficient,A,hn]
  have hs : Summable (fun j=>‖A j‖) := by
    apply (summable_nat_add_iff 3).1
    apply (hfs.mul_left ‖p‖⁻¹).congr
    intro n
    rw [hterm,norm_smul,←mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp0),one_mul]
  have hsource := actual_ray_source_matches_complex c U p f 1 hfc hmatch 1 ⟨zero_le_one,le_rfl⟩
    (by simpa only [Complex.ofReal_one,one_mul] using hs)
  have hsource' : rayNonlinear (shiftedOddCoefficient c) f 1=p • nonlinearAnalyticSource c U p := by
    simpa only [Complex.ofReal_one,one_mul] using hsource
  have hf1 : f 1=p • U p := by simpa only [Complex.ofReal_one,one_mul] using hmatch 1 ⟨zero_le_one,le_rfl⟩
  refine ⟨hint,hs,?_⟩
  intro n
  have he := hf.equation 1 ⟨zero_le_one,hb⟩ n
  change ((p*(1:ℂ))^2-((n:ℂ)^2-1))*f 1 n=rayNonlinear (shiftedOddCoefficient c) f 1 n at he
  rw [mul_one,hf1,hsource',lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,Pi.smul_apply] at he
  change (p^2-((n:ℂ)^2-1))*(p*U p n)=p*nonlinearAnalyticSource c U p n at he
  apply mul_left_cancel₀ hp0
  linear_combination he

end KGActual
#print axioms KGActual.actual_disk_aligned_history
#print axioms KGActual.actual_disk_integral_equation

import KleinGordonSlitKnownForcing

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 250000

noncomputable def logBase (R : ℝ) : ℂ := (Real.log (R/2):ℝ)

noncomputable def logSlitVolterraIntegral (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (R : ℝ) (w : ℂ) : Wiener :=
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let K := analyticPhysicalDerivativeKernel c U
  ∫ t : ℝ in 0..1,((w-logBase R)*(-Complex.exp (complexSegment (logBase R) w (t:ℂ)))) •
    wienerConvolution (U (resonancePoint (complexSegment (logBase R) w (t:ℂ))))
      (K (resonancePoint w-resonancePoint (complexSegment (logBase R) w (t:ℂ))))

theorem resonancePoint_analytic (z : ℂ) : AnalyticAt ℂ resonancePoint z := by
  unfold resonancePoint
  exact analyticAt_const.sub analyticAt_cexp

theorem logSlitVolterraIntegral_analytic (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (R : ℝ) (hR : 0<R) (hR1 : R<1/2) :
    AnalyticOnNhd ℂ (logSlitVolterraIntegral c C q hc3 hC hq hc R) (resonanceLogStrip R) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let K := analyticPhysicalDerivativeKernel c U
  let D := resonanceLogStrip R
  let w0 := logBase R
  have hw0 : w0∈D := resonanceLogStrip_real_base R hR
  have hRμ : R<firstOddResonance := by linarith [firstOddResonance_range.1]
  let v : ℂ × ℂ → ℂ := fun z=>complexSegment w0 z.1 z.2
  let F : ℂ × ℂ → Wiener := fun z=>((z.1-w0)*(-Complex.exp (v z))) •
    wienerConvolution (U (resonancePoint (v z))) (K (resonancePoint z.1-resonancePoint (v z)))
  have hF : ∀ w∈D,∀ t∈Icc (0:ℝ) 1,AnalyticAt ℂ F (w,(t:ℂ)) := by
    intro w hw t ht
    have hv : v (w,(t:ℂ))∈D := resonanceLogStrip_segment R w0 w hw0 hw t ht
    have hdom := (resonancePoint_domain R hR hRμ _ hv).1
    have hl : ‖resonancePoint w-resonancePoint (v (w,(t:ℂ)))‖<firstOddResonance := by
      change ‖(firstOddResonance:ℂ)-Complex.exp w-((firstOddResonance:ℂ)-Complex.exp (v (w,(t:ℂ))))‖<_
      rw [show (firstOddResonance:ℂ)-Complex.exp w-((firstOddResonance:ℂ)-Complex.exp (v (w,(t:ℂ))))=Complex.exp (v (w,(t:ℂ)))-Complex.exp w by ring]
      exact (norm_sub_le _ _).trans_lt (by linarith [resonanceLogStrip_exp_bound R hR _ hv,resonanceLogStrip_exp_bound R hR w hw,firstOddResonance_range.1])
    have hfst : AnalyticAt ℂ (fun z:ℂ × ℂ=>z.1) (w,(t:ℂ)) := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
    have hsnd : AnalyticAt ℂ (fun z:ℂ × ℂ=>z.2) (w,(t:ℂ)) := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
    have hvA : AnalyticAt ℂ v (w,(t:ℂ)) := by
      unfold v complexSegment
      exact analyticAt_const.add (hsnd.mul (hfst.sub analyticAt_const))
    have hP : AnalyticAt ℂ (fun z:ℂ × ℂ=>resonancePoint (v z)) (w,(t:ℂ)) := by
      exact AnalyticAt.comp (g:=resonancePoint) (f:=v) (resonancePoint_analytic (v (w,(t:ℂ)))) hvA
    have hPw : AnalyticAt ℂ (fun z:ℂ × ℂ=>resonancePoint z.1) (w,(t:ℂ)) :=
      by
        simpa only [Function.comp_apply] using (AnalyticAt.comp (g:=resonancePoint) (f:=Prod.fst) (resonancePoint_analytic w) hfst)
    have hU : AnalyticAt ℂ (fun z=>U (resonancePoint (v z))) (w,(t:ℂ)) :=
      by
        have hU0 : AnalyticAt ℂ U (resonancePoint (v (w,(t:ℂ)))) := diskExtendedBorel_analyticAt_domain c C q hc3 hC hq hc _ hdom
        exact AnalyticAt.comp (g:=U) (f:=fun z:ℂ × ℂ=>resonancePoint (v z)) hU0 hP
    have hK : AnalyticAt ℂ (fun z=>K (resonancePoint z.1-resonancePoint (v z))) (w,(t:ℂ)) :=
      by
        have hK0 : AnalyticAt ℂ K (resonancePoint w-resonancePoint (v (w,(t:ℂ)))) := actual_kernel_analyticAt_inside c C q hc3 hC hq hc _ hl
        exact AnalyticAt.comp (g:=K) (f:=fun z:ℂ × ℂ=>resonancePoint z.1-resonancePoint (v z)) hK0 (hPw.sub hP)
    have he : AnalyticAt ℂ (fun z=>Complex.exp (v z)) (w,(t:ℂ)) :=
      AnalyticAt.comp (f:=v) analyticAt_cexp hvA
    have hscalar : AnalyticAt ℂ (fun z:ℂ × ℂ=>(z.1-w0)*(-Complex.exp (v z))) (w,(t:ℂ)) :=
      (show AnalyticAt ℂ (fun z:ℂ × ℂ=>z.1-w0) (w,(t:ℂ)) from hfst.sub analyticAt_const).mul he.neg
    exact hscalar.smul (analyticAt_wienerConvolution hU hK)
  exact jointAnalytic_segment_integral_analytic D (resonanceLogStrip_open R) F hF

/-- Affine complex straight segments on the real axis give the actual
oriented real interval integral, including reversed endpoints. -/
theorem real_segment_change (g : ℝ→Wiener) (a b : ℝ) (hg : ContinuousOn g (uIcc a b)) :
    (∫ t : ℝ in 0..1,((b-a:ℝ):ℂ) • g (a+t*(b-a)))=∫ s in a..b,g s := by
  let f : ℝ→ℝ := fun t=>a+t*(b-a)
  have hf : ∀ t∈uIcc (0:ℝ) 1,HasDerivAt f (b-a) t := by
    intro t _
    exact (hasDerivAt_const t a).add ((hasDerivAt_id t).mul_const (b-a)) |>.congr_deriv (by ring)
  have himage : f '' uIcc 0 1⊆uIcc a b := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := hs
    rw [uIcc_of_le zero_le_one] at ht
    rcases le_total a b with hab|hba
    · rw [uIcc_of_le hab]
      exact ⟨by dsimp [f];nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hab)],by dsimp [f];nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hab)]⟩
    · rw [uIcc_comm,uIcc_of_le hba]
      exact ⟨by dsimp [f];nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hba)],by dsimp [f];nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hba)]⟩
  have h := intervalIntegral.integral_comp_smul_deriv' (g:=g) hf continuousOn_const (hg.mono himage)
  have h0 : f 0=a := by simp [f]
  have h1 : f 1=b := by dsimp [f];ring
  rw [h0,h1] at h
  simpa only [RCLike.real_smul_eq_coe_smul (K:=ℂ),Function.comp_apply,f] using h

/-- The physical source convolution integrand is continuous on the
nonnegative real interval strictly before the first resonance. -/
theorem actual_real_path_integrand_continuous (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p : ℝ) (hp : 0≤p) (hpμ : p<firstOddResonance) :
    ContinuousOn (fun s : ℝ=>wienerConvolution (diskExtendedBorel c C q hc3 hC hq hc (s:ℂ))
      (analyticPhysicalDerivativeKernel c (diskExtendedBorel c C q hc3 hC hq hc) ((p-s:ℝ):ℂ))) (Ico 0 firstOddResonance) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let K := analyticPhysicalDerivativeKernel c U
  have hU : ContinuousOn (fun s:ℝ=>U (s:ℂ)) (Ico 0 firstOddResonance) := by
    intro s hs
    have h := actual_diskExtendedBorel_analyticAt_inside c C q hc3 hC hq hc (s:ℂ)
      (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1];exact hs.2)
    exact (h.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hK : ContinuousOn (fun s:ℝ=>K ((p-s:ℝ):ℂ)) (Ico 0 firstOddResonance) := by
    intro s hs
    have hd : ‖((p-s:ℝ):ℂ)‖<firstOddResonance := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact abs_lt.mpr ⟨by linarith [hs.2],by linarith [hs.1]⟩
    have h := actual_kernel_analyticAt_inside c C q hc3 hC hq hc _ hd
    have hm : ContinuousAt (fun s:ℝ=>((p-s:ℝ):ℂ)) s := by fun_prop
    exact (ContinuousAt.comp (f:=fun s:ℝ=>((p-s:ℝ):ℂ)) (g:=K) (x:=s) h.continuousAt hm).continuousWithinAt
  exact (wienerConvolutionCLM.continuous.comp_continuousOn hU).clm_apply hK

end KGActual
#print axioms KGActual.logSlitVolterraIntegral_analytic

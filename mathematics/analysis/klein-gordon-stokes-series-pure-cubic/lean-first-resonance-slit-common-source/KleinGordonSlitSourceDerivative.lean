import KleinGordonMovingEndpointDerivative

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2100000

noncomputable def slitLogKernelIntegrand (c : ℕ→ℂ) (U : ℂ→Wiener) (z : ℂ × ℂ) : Wiener :=
  (-Complex.exp z.2) • wienerConvolution (U (resonancePoint z.2))
    (analyticPhysicalDerivativeKernel c U (resonancePoint z.1-resonancePoint z.2))

/-- The derivative of the actual logarithmic Volterra integral. Its moving
endpoint contributes zero, because the actual nonlinear derivative kernel
vanishes at zero. -/
theorem actual_slit_log_integral_hasDerivAt (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (R : ℝ) (hR : 0<R) (hR1 : R<1/2) (w : ℂ) (hw : w∈resonanceLogStrip R) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let K := analyticPhysicalDerivativeKernel c U
    HasDerivAt (logSlitVolterraIntegral c C q hc3 hC hq hc R)
      ((-Complex.exp w) • ∫ t : ℝ in 0..1, ((w-logBase R)*(-Complex.exp (complexSegment (logBase R) w (t:ℂ)))) •
        wienerConvolution (U (resonancePoint (complexSegment (logBase R) w (t:ℂ))))
          (deriv K (resonancePoint w-resonancePoint (complexSegment (logBase R) w (t:ℂ))))) w := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let K := analyticPhysicalDerivativeKernel c U
  let D := resonanceLogStrip R
  let a := logBase R
  let Ψ := slitLogKernelIntegrand c U
  have hRμ : R<firstOddResonance := by linarith [firstOddResonance_range.1]
  have ha : a∈D := resonanceLogStrip_real_base R hR
  have hdist (w v : ℂ) (hw : w∈D) (hv : v∈D) : ‖resonancePoint w-resonancePoint v‖<firstOddResonance := by
    rw [show resonancePoint w-resonancePoint v=Complex.exp v-Complex.exp w by unfold resonancePoint;ring]
    exact (norm_sub_le _ _).trans_lt (by linarith [resonanceLogStrip_exp_bound R hR w hw,resonanceLogStrip_exp_bound R hR v hv,firstOddResonance_range.1])
  have hΨ : ∀ w∈D,∀ v∈D,AnalyticAt ℂ Ψ (w,v) := by
    intro w hw v hv
    have hfst : AnalyticAt ℂ (fun z:ℂ × ℂ=>z.1) (w,v) := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
    have hsnd : AnalyticAt ℂ (fun z:ℂ × ℂ=>z.2) (w,v) := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
    have hPw : AnalyticAt ℂ (fun z:ℂ × ℂ=>resonancePoint z.1) (w,v) :=
      AnalyticAt.comp (g:=resonancePoint) (f:=Prod.fst) (resonancePoint_analytic w) hfst
    have hPv : AnalyticAt ℂ (fun z:ℂ × ℂ=>resonancePoint z.2) (w,v) :=
      AnalyticAt.comp (g:=resonancePoint) (f:=Prod.snd) (resonancePoint_analytic v) hsnd
    have hU0 : AnalyticAt ℂ U (resonancePoint v) :=
      diskExtendedBorel_analyticAt_domain c C q hc3 hC hq hc _ (resonancePoint_domain R hR hRμ v hv).1
    have hU : AnalyticAt ℂ (fun z:ℂ × ℂ=>U (resonancePoint z.2)) (w,v) :=
      AnalyticAt.comp (g:=U) (f:=fun z:ℂ × ℂ=>resonancePoint z.2) hU0 hPv
    have hK0 : AnalyticAt ℂ K (resonancePoint w-resonancePoint v) := actual_kernel_analyticAt_inside c C q hc3 hC hq hc _ (hdist w v hw hv)
    have hK : AnalyticAt ℂ (fun z:ℂ × ℂ=>K (resonancePoint z.1-resonancePoint z.2)) (w,v) := AnalyticAt.comp (g:=K) (f:=fun z:ℂ × ℂ=>resonancePoint z.1-resonancePoint z.2) hK0 (hPw.sub hPv)
    exact hsnd.cexp'.neg.smul (analyticAt_wienerConvolution hU hK)
  have hd := holomorphic_moving_endpoint_derivative D (resonanceLogStrip_open R) (resonanceLogStrip_convex R) a ha Ψ hΨ w hw
  obtain ⟨A,hA,hAK⟩ := actual_physical_kernel_linear_zero c C q hc3 hC hq hc
  have hKzero : K 0=0 := by
    apply norm_le_zero_iff.mp
    have hh := hAK 0 (by norm_num)
    change ‖K 0‖≤A*‖(0:ℂ)‖ at hh
    simpa only [norm_zero,mul_zero] using hh
  have hzero : Ψ (w,w)=0 := by unfold Ψ slitLogKernelIntegrand;rw [sub_self];change _ • wienerConvolution _ (K 0)=0;rw [hKzero,wienerConvolution_zero_right,smul_zero]
  have hD1 (v : ℂ) (hv : v∈D) :
    fderiv ℂ Ψ (w,v) (1,0)=(-Complex.exp w) •
      ((-Complex.exp v) • wienerConvolution (U (resonancePoint v)) (deriv K (resonancePoint w-resonancePoint v))) := by
    have h0 := (hΨ w hw v hv).differentiableAt.hasFDerivAt.comp_hasDerivAt w ((hasDerivAt_id w).prodMk (hasDerivAt_const w v))
    have hP : HasDerivAt resonancePoint (-Complex.exp w) w := by
      unfold resonancePoint;simpa using (hasDerivAt_const w (firstOddResonance:ℂ)).sub (Complex.hasDerivAt_exp w)
    have harg : HasDerivAt (fun z:ℂ=>resonancePoint z-resonancePoint v) (-Complex.exp w) w := by
      simpa only [sub_zero] using hP.sub (hasDerivAt_const w (resonancePoint v))
    have hK0 : HasDerivAt K (deriv K (resonancePoint w-resonancePoint v)) (resonancePoint w-resonancePoint v) :=
      (actual_kernel_analyticAt_inside c C q hc3 hC hq hc _ (hdist w v hw hv)).differentiableAt.hasDerivAt
    have hk := hK0.scomp w harg
    have hconv := (wienerConvolutionCLM (U (resonancePoint v))).hasFDerivAt.comp_hasDerivAt w hk
    have h1 := hconv.const_smul (-Complex.exp v)
    apply h0.unique
    apply h1.congr_deriv
    rw [map_smul,smul_comm]
    rfl
  have hfun : (fun w=>∫ t : ℝ in 0..1,(w-a) • Ψ (w,complexSegment a w (t:ℂ)))=
      logSlitVolterraIntegral c C q hc3 hC hq hc R := by
    funext w
    unfold logSlitVolterraIntegral
    apply intervalIntegral.integral_congr
    intro t _
    simp only [Ψ,slitLogKernelIntegrand,smul_smul]
    rfl
  rw [hfun,hzero,zero_add] at hd
  apply hd.congr_deriv
  rw [←intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  let v := complexSegment a w (t:ℂ)
  change (w-a) • fderiv ℂ Ψ (w,v) (1,0)=(-Complex.exp w) • (((w-a)*(-Complex.exp v)) • wienerConvolution (U (resonancePoint v)) (deriv K (resonancePoint w-resonancePoint v)))
  rw [hD1 _ (resonanceLogStrip_segment R a w ha hw t ht)]
  rw [smul_comm (w-a)]
  simp only [smul_smul]
  rfl

end KGActual
#print axioms KGActual.actual_slit_log_integral_hasDerivAt

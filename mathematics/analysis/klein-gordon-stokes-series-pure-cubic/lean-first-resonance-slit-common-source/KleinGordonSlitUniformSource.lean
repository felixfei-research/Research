import KleinGordonSlitVolterraIdentity
import KleinGordonLogPathLength

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2200000

/-- Uniform norm bound for the full nonlinear source on an actual two-bank
slit neighborhood, including points exterior to the first pole-free disk. -/
theorem actual_slit_source_uniform_bound (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    ∃ r : ℝ,0<r ∧ r<1/2 ∧ ∃ B : ℝ,0≤B ∧
      ∀ p : ℂ, ‖p-(firstOddResonance:ℂ)‖<r → (firstOddResonance:ℂ)-p∈Complex.slitPlane →
        ‖nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc) p‖≤B := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let G := nonlinearAnalyticSource c U
  let K := analyticPhysicalDerivativeKernel c U
  obtain ⟨A,hA,hK⟩ := actual_physical_kernel_linear_zero c C q hc3 hC hq hc
  let R : ℝ := min (1/4) (1/(6*(A+1)*(1+Real.pi)))
  have hR : 0<R := lt_min (by norm_num) (by positivity)
  have hR4 : R≤1/4 := min_le_left _ _
  have hR1 : R<1/2 := by linarith
  have hRμ : R<firstOddResonance := by linarith [firstOddResonance_range.1]
  have hsmall : 3*A*((1+Real.pi)*R)≤1/2 := by
    have hRle := min_le_right (1/4:ℝ) (1/(6*(A+1)*(1+Real.pi)))
    have hd : 0<6*(A+1)*(1+Real.pi) := by positivity
    have h := (le_div_iff₀ hd).mp hRle
    have hm : 0≤3*((1+Real.pi)*R) := by positivity
    nlinarith [mul_nonneg hm (show 0≤1 by norm_num)]
  let r : ℝ := 3*R/4
  have hr : 0<r := by dsimp [r];positivity
  have hrR : r<R := by dsimp [r];linarith
  have hr1 : r<1/2 := hrR.trans hR1
  let Bf := slitKnownForcing c C q hc3 hC hq hc R
  let J := logSlitVolterraIntegral c C q hc3 hC hq hc R
  let w0 := logBase R
  have hw0 : w0∈resonanceLogStrip r := by
    refine ⟨?_,?_⟩
    · change Real.log (R/2)<Real.log r
      exact Real.log_lt_log (by positivity) (by dsimp [r];linarith)
    · simp [w0,logBase,Real.pi_pos]
  have hsub : resonanceLogStrip r⊆resonanceLogStrip R := by
    intro w hw
    exact ⟨hw.1.trans (Real.log_lt_log hr hrR),hw.2⟩
  have hB := actual_slitKnownForcing_analytic c C q hc3 hC hq hc R hR hR1
  have hBc : ContinuousOn (fun p=>‖Bf p‖) (Metric.closedBall (firstOddResonance:ℂ) r) := by
    have h0 : Metric.closedBall (firstOddResonance:ℂ) r⊆Metric.ball (firstOddResonance:ℂ) R :=
      Metric.closedBall_subset_ball hrR
    exact hB.continuousOn.norm.mono h0
  obtain ⟨pB,hpB,hmaxB⟩ := (isCompact_closedBall (firstOddResonance:ℂ) r).exists_isMaxOn
    ⟨(firstOddResonance:ℂ),Metric.mem_closedBall_self hr.le⟩ hBc
  let B0 := ‖Bf pB‖
  have hB0 : 0≤B0 := norm_nonneg _
  refine ⟨r,hr,hr1,2*B0,by positivity,?_⟩
  intro p hp hs
  obtain ⟨w,hw,hpEq⟩ := resonanceLogStrip_covers_slit r hr p hp hs
  let v : ℝ→ℂ := fun t=>complexSegment w0 w (t:ℂ)
  have hv : ∀ t∈Icc (0:ℝ) 1,v t∈resonanceLogStrip r :=
    fun t ht=>resonanceLogStrip_segment r w0 w hw0 hw t ht
  have hvC : Continuous v := by unfold v complexSegment;fun_prop
  have hG : ContinuousOn (fun w=>G (resonancePoint w)) (resonanceLogStrip R) := by
    intro w hw
    obtain ⟨hd,h0⟩ := resonancePoint_domain R hR hRμ w hw
    have hG0 : AnalyticAt ℂ G (resonancePoint w) := actual_full_source_analyticAt_nonzero c C q hc3 hC hq hc _ hd h0
    exact (hG0.comp (resonancePoint_analytic w)).continuousAt.continuousWithinAt
  have hGc : ContinuousOn (fun t=>‖G (resonancePoint (v t))‖) (Icc (0:ℝ) 1) :=
    (hG.comp hvC.continuousOn (fun t ht=>hsub (hv t ht))).norm
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ)≤1)) hGc
  let M := ‖G (resonancePoint (v u))‖
  have hM : 0≤M := norm_nonneg _
  let w' := v u
  have hw' : w'∈resonanceLogStrip R := hsub (hv u hu)
  have hBbound : ‖Bf (resonancePoint w')‖≤B0 := by
    apply hmaxB
    rw [Metric.mem_closedBall,dist_eq_norm,resonancePoint_dist]
    exact (resonanceLogStrip_exp_bound r hr _ (hv u hu)).le
  let f : ℝ→Wiener := fun t=>((w'-w0)*(-Complex.exp (complexSegment w0 w' (t:ℂ)))) •
    wienerConvolution (U (resonancePoint (complexSegment w0 w' (t:ℂ))))
      (K (resonancePoint w'-resonancePoint (complexSegment w0 w' (t:ℂ))))
  let g : ℝ→ℝ := fun t=>‖w'-w0‖*‖Complex.exp (complexSegment w0 w' (t:ℂ))‖
  have hg : Continuous g := by unfold g complexSegment;fun_prop
  have hfBound : ∀ t∈Icc (0:ℝ) 1,‖f t‖≤3*A*M*g t := by
    intro t ht
    let x := complexSegment w0 w' (t:ℂ)
    have hx : x∈resonanceLogStrip R := resonanceLogStrip_segment R w0 w' (hsub hw0) hw' t ht
    have hxEq : x=v (u*t) := by unfold x w' v complexSegment;push_cast;ring
    have hut : u*t∈Icc (0:ℝ) 1 := ⟨mul_nonneg hu.1 ht.1,mul_le_one₀ hu.2 ht.1 ht.2⟩
    have hGS : ‖G (resonancePoint x)‖≤M := by rw [hxEq];exact hmax hut
    obtain ⟨hd,h0⟩ := resonancePoint_domain R hR hRμ x hx
    have hdist := resonancePoint_dist x
    have hex : 0<‖Complex.exp x‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
    have hxne : resonancePoint x≠(firstOddResonance:ℂ) := by
      intro hz;rw [hz,sub_self,norm_zero] at hdist;linarith
    have hU := actual_slit_inverse_bound c C q hc3 hC hq hc _ hd h0 hxne
      (by rw [hdist];exact (resonanceLogStrip_exp_bound R hR x hx).trans hR1)
    change ‖U (resonancePoint x)‖≤‖resonancePoint x-(firstOddResonance:ℂ)‖⁻¹*‖G (resonancePoint x)‖ at hU
    rw [hdist] at hU
    have hratio : ‖resonancePoint w'-resonancePoint x‖≤3*‖Complex.exp x‖ :=
      resonance_log_path_ratio_bound R hR w' hw' t ht
    have hk1 : ‖resonancePoint w'-resonancePoint x‖≤1 := by linarith [hratio,resonanceLogStrip_exp_bound R hR x hx]
    have hK1 : ‖K (resonancePoint w'-resonancePoint x)‖≤3*A*‖Complex.exp x‖ :=
      (hK _ hk1).trans (by nlinarith [mul_le_mul_of_nonneg_left hratio hA])
    have hU1 : ‖U (resonancePoint x)‖≤‖Complex.exp x‖⁻¹*M :=
      hU.trans (mul_le_mul_of_nonneg_left hGS (inv_nonneg.mpr hex.le))
    have hprod : ‖U (resonancePoint x)‖*‖K (resonancePoint w'-resonancePoint x)‖≤3*A*M := by
      calc
        _ ≤ (‖Complex.exp x‖⁻¹*M)*(3*A*‖Complex.exp x‖) :=
          mul_le_mul hU1 hK1 (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hex.le) hM)
        _ = _ := by field_simp
    change ‖((w'-w0)*(-Complex.exp x)) • wienerConvolution (U (resonancePoint x)) (K (resonancePoint w'-resonancePoint x))‖≤3*A*M*g t
    rw [norm_smul,norm_mul,norm_neg]
    calc
      _ ≤ (‖w'-w0‖*‖Complex.exp x‖)*(‖U (resonancePoint x)‖*‖K (resonancePoint w'-resonancePoint x)‖) :=
        mul_le_mul_of_nonneg_left (wienerConvolution_norm_le _ _) (by positivity)
      _ ≤ (‖w'-w0‖*‖Complex.exp x‖)*(3*A*M) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by change _=3*A*M*(‖w'-w0‖*‖Complex.exp x‖);ring
  have hJbound : ‖J w'‖≤3*A*M*((1+Real.pi)*R) := by
    change ‖∫ t in 0..1,f t‖≤_
    have hi := hg.intervalIntegrable (μ:=volume) (0:ℝ) 1
    calc
      _ ≤ ∫ t in 0..1, ‖f t‖ := intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ t in 0..1,3*A*M*g t := intervalIntegral.integral_mono_on zero_le_one (by
        -- Continuity of the true integrand on its compact parameter interval.
        have hseg : ∀ t∈Icc (0:ℝ) 1,complexSegment w0 w' (t:ℂ)∈resonanceLogStrip R :=
          fun t ht=>resonanceLogStrip_segment R w0 w' (hsub hw0) hw' t ht
        have hsC : Continuous (fun t:ℝ=>complexSegment w0 w' (t:ℂ)) := by unfold complexSegment;fun_prop
        have hpC : Continuous (fun t:ℝ=>resonancePoint (complexSegment w0 w' (t:ℂ))) :=
          (continuous_const.sub Complex.continuous_exp).comp hsC
        have hUc : ContinuousOn (fun t:ℝ=>U (resonancePoint (complexSegment w0 w' (t:ℂ)))) (Icc 0 1) := by
          intro t ht
          have hd := (resonancePoint_domain R hR hRμ _ (hseg t ht)).1
          have ha : AnalyticAt ℂ U _ := diskExtendedBorel_analyticAt_domain c C q hc3 hC hq hc _ hd
          exact (ContinuousAt.comp (f:=fun t:ℝ=>resonancePoint (complexSegment w0 w' (t:ℂ))) (g:=U) (x:=t) ha.continuousAt hpC.continuousAt).continuousWithinAt
        have hKc : ContinuousOn (fun t:ℝ=>K (resonancePoint w'-resonancePoint (complexSegment w0 w' (t:ℂ)))) (Icc 0 1) := by
          intro t ht
          have hn := resonance_log_path_ratio_bound R hR w' hw' t ht
          change ‖resonancePoint w'-resonancePoint (complexSegment w0 w' (t:ℂ))‖≤3*‖Complex.exp (complexSegment w0 w' (t:ℂ))‖ at hn
          have hl : ‖resonancePoint w'-resonancePoint (complexSegment w0 w' (t:ℂ))‖<firstOddResonance := by
            linarith [resonanceLogStrip_exp_bound R hR _ (hseg t ht),firstOddResonance_range.1]
          have ha : AnalyticAt ℂ K _ := actual_kernel_analyticAt_inside c C q hc3 hC hq hc _ hl
          exact (ContinuousAt.comp (f:=fun t:ℝ=>resonancePoint w'-resonancePoint (complexSegment w0 w' (t:ℂ))) (g:=K) (x:=t) ha.continuousAt (continuous_const.sub hpC).continuousAt).continuousWithinAt
        have hfc : ContinuousOn f (Icc 0 1) := by
          unfold f
          exact ((continuous_const.mul ((Complex.continuous_exp.comp hsC).neg)).continuousOn).smul
            ((wienerConvolutionCLM.continuous.comp_continuousOn hUc).clm_apply hKc)
        rw [←uIcc_of_le zero_le_one] at hfc
        exact hfc.norm.intervalIntegrable) (hi.const_mul _) hfBound
      _ = 3*A*M*(∫ t in 0..1,g t) := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (resonance_log_path_length_bound R hR w' hw') (by positivity)
  have hEq : G (resonancePoint w')=Bf (resonancePoint w')+J w' :=
    actual_slit_log_identity c C q hc3 hC hq hc R hR hR1 w' hw'
  have hMle : M≤B0+3*A*M*((1+Real.pi)*R) := by
    change ‖G (resonancePoint w')‖≤_
    rw [hEq]
    exact (norm_add_le _ _).trans (add_le_add hBbound hJbound)
  have hM2 : M≤2*B0 := by
    nlinarith [mul_le_mul_of_nonneg_right hsmall hM]
  have hv1 : v 1=w := by simp [v,complexSegment]
  rw [←hpEq,←hv1]
  exact (hmax (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)).trans hM2

end KGActual
#print axioms KGActual.actual_slit_source_uniform_bound

import KleinGordonSlitSourceDerivative

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2100000

/-- A genuine logarithmic derivative bound on the original source,
uniform in the entire open strip up to both banks. -/
theorem actual_slit_log_source_derivative_bound (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let G := fun w=>nonlinearAnalyticSource c U (resonancePoint w)
    ∃ r : ℝ,0<r ∧ r<1/2 ∧ ∃ L : ℝ,0≤L ∧
      ∀ w∈resonanceLogStrip r,
        DifferentiableAt ℂ G w ∧ ‖deriv G w‖≤L*‖Complex.exp w‖*(1+|w.re|) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let K := analyticPhysicalDerivativeKernel c U
  let G0 := nonlinearAnalyticSource c U
  let G : ℂ→Wiener := fun w=>G0 (resonancePoint w)
  obtain ⟨r0,hr0,hr01,B,hB,hbound⟩ := actual_slit_source_uniform_bound c C q hc3 hC hq hc
  let R := min (r0/2) (1/4)
  have hR : 0<R := lt_min (by positivity) (by norm_num)
  have hR0 : R<r0 := (min_le_left _ _).trans_lt (by linarith)
  have hR4 : R≤1/4 := min_le_right _ _
  have hR1 : R<1/2 := by linarith
  have hRμ : R<firstOddResonance := by linarith [firstOddResonance_range.1]
  let r := 3*R/4
  have hr : 0<r := by unfold r;positivity
  have hrR : r<R := by unfold r;linarith
  let Bf := slitKnownForcing c C q hc3 hC hq hc R
  have hBa := actual_slitKnownForcing_analytic c C q hc3 hC hq hc R hR hR1
  have hBdc : ContinuousOn (fun p=>deriv Bf p) (Metric.closedBall (firstOddResonance:ℂ) r) := by
    intro p hp
    have h : AnalyticAt ℂ Bf p := hBa p (Metric.closedBall_subset_ball hrR hp)
    exact h.deriv.continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_closedBall (firstOddResonance:ℂ) r).exists_bound_of_continuousOn hBdc
  let MB := max M 0
  have hMB : 0≤MB := le_max_right _ _
  have hKdc : ContinuousOn (fun p=>deriv K p) (Metric.closedBall (0:ℂ) 1) := by
    intro p hp
    rw [Metric.mem_closedBall,dist_zero_right] at hp
    have h : AnalyticAt ℂ K p := actual_kernel_analyticAt_inside c C q hc3 hC hq hc _ (hp.trans_lt (by linarith [firstOddResonance_range.1]))
    exact h.deriv.continuousAt.continuousWithinAt
  obtain ⟨E,hE⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hKdc
  let EK := max E 0
  have hEK : 0≤EK := le_max_right _ _
  let a := logBase R
  let L := MB+B*EK*(1+|Real.log (R/2)|+Real.pi)
  have hL : 0≤L := by unfold L;positivity
  refine ⟨r,hr,hrR.trans hR1,L,hL,?_⟩
  intro w hw
  have hwR : w∈resonanceLogStrip R := ⟨hw.1.trans (Real.log_lt_log hr hrR),hw.2⟩
  have ha : a∈resonanceLogStrip R := resonanceLogStrip_real_base R hR
  let J := logSlitVolterraIntegral c C q hc3 hC hq hc R
  let I : Wiener := ∫ t : ℝ in 0..1,((w-a)*(-Complex.exp (complexSegment a w (t:ℂ)))) •
    wienerConvolution (U (resonancePoint (complexSegment a w (t:ℂ))))
      (deriv K (resonancePoint w-resonancePoint (complexSegment a w (t:ℂ))))
  have hJ : HasDerivAt J ((-Complex.exp w) • I) w :=
    actual_slit_log_integral_hasDerivAt c C q hc3 hC hq hc R hR hR1 w hwR
  have hPw : resonancePoint w∈Metric.closedBall (firstOddResonance:ℂ) r := by
    rw [Metric.mem_closedBall,dist_eq_norm,resonancePoint_dist]
    exact (resonanceLogStrip_exp_bound r hr w hw).le
  have hB0 : HasDerivAt Bf (deriv Bf (resonancePoint w)) (resonancePoint w) :=
    (hBa _ (Metric.closedBall_subset_ball hrR hPw)).differentiableAt.hasDerivAt
  have hP : HasDerivAt resonancePoint (-Complex.exp w) w := by unfold resonancePoint;simpa using (hasDerivAt_const w (firstOddResonance:ℂ)).sub (Complex.hasDerivAt_exp w)
  have hBd := hB0.scomp w hP
  have hd0 := hBd.add hJ
  have he : G =ᶠ[nhds w] (fun z=>Bf (resonancePoint z)+J z) := by
    filter_upwards [(resonanceLogStrip_open R).mem_nhds hwR] with z hz
    exact actual_slit_log_identity c C q hc3 hC hq hc R hR hR1 z hz
  have hd : HasDerivAt G ((-Complex.exp w) • deriv Bf (resonancePoint w)+(-Complex.exp w) • I) w :=
    hd0.congr_of_eventuallyEq he
  refine ⟨hd.differentiableAt,?_⟩
  have hI : ‖I‖≤‖w-a‖*(B*EK) := by
    unfold I
    conv_rhs => rw [←mul_one (‖w-a‖*(B*EK)),←show |(1:ℝ)-0|=1 by norm_num]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht : t∈Icc (0:ℝ) 1 := by rw [uIoc_of_le zero_le_one] at ht;exact Ioc_subset_Icc_self ht
    let v := complexSegment a w (t:ℂ)
    have hv : v∈resonanceLogStrip R := resonanceLogStrip_segment R a w ha hwR t ht
    have hex : 0<‖Complex.exp v‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
    have hdist := resonancePoint_dist v
    have hvdom := resonancePoint_domain R hR hRμ v hv
    have hvne : resonancePoint v≠(firstOddResonance:ℂ) := by
      intro hh;rw [hh,sub_self,norm_zero] at hdist;linarith
    have hvnear : ‖resonancePoint v-(firstOddResonance:ℂ)‖<R := by rw [hdist];exact resonanceLogStrip_exp_bound R hR v hv
    have hslit : (firstOddResonance:ℂ)-resonancePoint v∈Complex.slitPlane := by
      rw [resonancePoint,show (firstOddResonance:ℂ)-((firstOddResonance:ℂ)-Complex.exp v)=Complex.exp v by ring]
      rw [Complex.mem_slitPlane_iff]
      by_cases hi : v.im=0
      · left
        rw [Complex.exp_re,hi,Real.cos_zero,mul_one]
        exact Real.exp_pos _
      · right
        rw [Complex.exp_im]
        apply mul_ne_zero (Real.exp_pos _).ne'
        rcases lt_or_gt_of_ne hi with hn|hp
        · have hh := Real.sin_pos_of_pos_of_lt_pi (show 0< -v.im by linarith) (show -v.im<Real.pi by linarith [(abs_lt.mp hv.2).1])
          rw [Real.sin_neg] at hh
          linarith
        · exact (Real.sin_pos_of_pos_of_lt_pi hp (abs_lt.mp hv.2).2).ne' 
    have hGv : ‖G0 (resonancePoint v)‖≤B := hbound _ (hvnear.trans hR0) hslit
    have hU := actual_slit_inverse_bound c C q hc3 hC hq hc _ hvdom.1 hvdom.2 hvne (hvnear.trans hR1)
    change ‖U (resonancePoint v)‖≤_ at hU
    rw [hdist] at hU
    have hU1 : ‖U (resonancePoint v)‖≤‖Complex.exp v‖⁻¹*B := hU.trans (mul_le_mul_of_nonneg_left hGv (inv_nonneg.mpr hex.le))
    have hk : resonancePoint w-resonancePoint v∈Metric.closedBall (0:ℂ) 1 := by
      rw [Metric.mem_closedBall,dist_zero_right]
      have hh : ‖resonancePoint w-resonancePoint v‖≤3*‖Complex.exp v‖ := resonance_log_path_ratio_bound R hR w hwR t ht
      linarith [resonanceLogStrip_exp_bound R hR v hv]
    have hKv : ‖deriv K (resonancePoint w-resonancePoint v)‖≤EK := (hE _ hk).trans (le_max_left _ _)
    change ‖((w-a)*(-Complex.exp v)) • wienerConvolution (U (resonancePoint v)) (deriv K (resonancePoint w-resonancePoint v))‖≤_
    rw [norm_smul,norm_mul,norm_neg]
    calc
      _ ≤ (‖w-a‖*‖Complex.exp v‖)*(‖U (resonancePoint v)‖*‖deriv K (resonancePoint w-resonancePoint v)‖) :=
        mul_le_mul_of_nonneg_left (wienerConvolution_norm_le _ _) (by positivity)
      _ ≤ (‖w-a‖*‖Complex.exp v‖)*(‖Complex.exp v‖⁻¹*B*EK) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hU1 hKv (norm_nonneg _) (by positivity)) (by positivity)
      _ = _ := by field_simp
  have hBv : ‖deriv Bf (resonancePoint w)‖≤MB := (hM _ hPw).trans (le_max_left _ _)
  have hwn : ‖w-a‖≤|w.re|+|Real.log (R/2)|+Real.pi := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [a,logBase,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
    exact add_le_add (abs_sub _ _) hw.2.le
  rw [hd.deriv]
  calc
    _ ≤ ‖(-Complex.exp w) • deriv Bf (resonancePoint w)‖+‖(-Complex.exp w) • I‖ := norm_add_le _ _
    _ = ‖Complex.exp w‖*(‖deriv Bf (resonancePoint w)‖+‖I‖) := by rw [norm_smul,norm_smul,norm_neg];ring
    _ ≤ ‖Complex.exp w‖*(MB+‖w-a‖*(B*EK)) := mul_le_mul_of_nonneg_left (add_le_add hBv hI) (norm_nonneg _)
    _ ≤ ‖Complex.exp w‖*(L*(1+|w.re|)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have h := mul_le_mul_of_nonneg_right hwn (mul_nonneg hB hEK)
      unfold L
      nlinarith [mul_nonneg hMB (abs_nonneg w.re),mul_nonneg (mul_nonneg hB hEK) (mul_nonneg (abs_nonneg w.re) (abs_nonneg (Real.log (R/2)))),mul_nonneg (mul_nonneg hB hEK) (mul_nonneg (abs_nonneg w.re) Real.pi_pos.le)]
    _ = _ := by ring

end KGActual
#print axioms KGActual.actual_slit_log_source_derivative_bound

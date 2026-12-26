import KleinGordonSlitCommonLimit

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2600000

/-- Absolute endpoint remainder for the genuine full nonlinear source on
the complete two-bank slit, not merely angular comparison. The real-left
rate follows by integration of the actual logarithmic-coordinate
derivative, using the already established common norm endpoint. -/
theorem actual_slit_absolute_source_rate (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let G := nonlinearAnalyticSource c U
    let μ : ℂ := (firstOddResonance:ℂ)
    ∃ Gμ : Wiener, Tendsto G (nhdsWithin μ {p : ℂ | μ-p∈Complex.slitPlane}) (nhds Gμ) ∧
      ∃ r : ℝ,0<r ∧ r<1/2 ∧ ∃ L : ℝ,0≤L ∧ ∀ p : ℂ,
        ‖p-μ‖<r → μ-p∈Complex.slitPlane →
        ‖G p-Gμ‖≤L*‖p-μ‖*(1+|Real.log ‖p-μ‖|) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let G := nonlinearAnalyticSource c U
  let μ : ℂ := (firstOddResonance:ℂ)
  let GS : ℂ→Wiener := fun w=>G (resonancePoint w)
  let g : ℝ→Wiener := fun x=>GS (x:ℂ)
  obtain ⟨r0,hr0,hr01,M,hM,hder⟩ := actual_slit_log_source_derivative_bound c C q hc3 hC hq hc
  obtain ⟨Gμ,hGμ,hInt,r1,hr1,hr11,N,hN,hcmp⟩ := actual_slit_common_source_limit c C q hc3 hC hq hc
  let r := min r0 r1
  have hr : 0<r := lt_min hr0 hr1
  have hr01' : r<1/2 := (min_le_left _ _).trans_lt hr01
  have hr0' : r≤r0 := min_le_left _ _
  have hr1' : r≤r1 := min_le_right _ _
  let L := N+2*M
  have hL : 0≤L := by unfold L;positivity
  have hlog0 : Real.log r0<0 := Real.log_neg hr0 (by linarith)
  have hgT : Tendsto g atBot (nhds Gμ) := by
    let f : ℝ→ℂ := fun x=>resonancePoint (x:ℂ)
    have hfEq : f=(fun x:ℝ=>((firstOddResonance-Real.exp x:ℝ):ℂ)) := by
      funext x
      unfold f resonancePoint
      rw [←Complex.ofReal_exp,Complex.ofReal_sub]
    have hfT : Tendsto f atBot (nhdsWithin μ {p:ℂ | μ-p∈Complex.slitPlane}) := by
      rw [hfEq]
      apply tendsto_nhdsWithin_iff.2
      refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp (by simpa using Real.tendsto_exp_atBot.const_sub firstOddResonance),?_⟩
      filter_upwards with x
      change μ-((firstOddResonance-Real.exp x:ℝ):ℂ)∈Complex.slitPlane
      rw [Complex.ofReal_sub,show μ-(μ-(Real.exp x:ℂ))=(Real.exp x:ℂ) by ring]
      exact Complex.ofReal_mem_slitPlane.mpr (Real.exp_pos _)
    exact hGμ.comp hfT
  have hreal (a b : ℝ) (hab : a≤b) (hb : b<Real.log r0) :
      ‖g b-g a‖≤M*Real.exp b*(2-b) := by
    let g' : ℝ→Wiener := fun x=>deriv GS (x:ℂ)
    let k : ℝ→ℝ := fun x=>M*Real.exp x*(1-x)
    let K : ℝ→ℝ := fun x=>M*Real.exp x*(2-x)
    have hmem (x : ℝ) (hx : x∈Icc a b) : (x:ℂ)∈resonanceLogStrip r0 :=
      ⟨hx.2.trans_lt hb,by simp [Real.pi_pos]⟩
    have hGanalytic (x : ℝ) (hx : x∈Icc a b) : AnalyticAt ℂ GS (x:ℂ) := by
      have hdom := resonancePoint_domain r0 hr0 (by linarith [firstOddResonance_range.1]) _ (hmem x hx)
      have hG : AnalyticAt ℂ G (resonancePoint (x:ℂ)) := actual_full_source_analyticAt_nonzero c C q hc3 hC hq hc _ hdom.1 hdom.2
      exact hG.comp (resonancePoint_analytic (x:ℂ))
    have hg' (x : ℝ) (hx : x∈Icc a b) : HasDerivAt g (g' x) x := by
      have h := (hGanalytic x hx).differentiableAt.hasDerivAt
      have h0 := h.complexToReal_fderiv'.comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt
      simpa [g,g',Complex.ofRealCLM_apply] using h0
    have hg'c : ContinuousOn g' (Icc a b) := by
      intro x hx
      exact (ContinuousAt.comp (f:=fun x:ℝ=>(x:ℂ)) (g:=deriv GS) (x:=x) (hGanalytic x hx).deriv.continuousAt Complex.continuous_ofReal.continuousAt).continuousWithinAt
    have hgi : IntervalIntegrable g' volume a b := by rw [←uIcc_of_le hab] at hg'c;exact hg'c.intervalIntegrable
    have hgn : IntervalIntegrable (fun x=>‖g' x‖) volume a b := hgi.norm
    have hk : Continuous k := by unfold k;fun_prop
    have hki : IntervalIntegrable k volume a b := hk.intervalIntegrable _ _
    have hnorm : ∀ x∈Icc a b,‖g' x‖≤k x := by
      intro x hx
      have hd := (hder (x:ℂ) (hmem x hx)).2
      change ‖g' x‖≤_ at hd
      rw [Complex.norm_exp,Complex.ofReal_re,abs_of_neg (hx.2.trans_lt (hb.trans hlog0))] at hd
      exact hd
    have hFTC : (∫ x in a..b,g' x)=g b-g a := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hgi
      rw [uIcc_of_le hab]
      exact hg'
    have hK' (x : ℝ) : HasDerivAt K (k x) x := by
      have he := (Real.hasDerivAt_exp x).const_mul M
      have hs := (hasDerivAt_const x (2:ℝ)).sub (hasDerivAt_id x)
      exact (he.mul hs).congr_deriv (by dsimp [k];ring)
    have hKint : (∫ x in a..b,k x)=K b-K a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hK' x) hki
    have hKa : 0≤K a := by
      have ha := hab.trans_lt (hb.trans hlog0)
      unfold K
      exact mul_nonneg (mul_nonneg hM (Real.exp_pos _).le) (by linarith)
    calc
      _ = ‖∫ x in a..b,g' x‖ := by rw [hFTC]
      _ ≤ ∫ x in a..b,‖g' x‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ x in a..b,k x := intervalIntegral.integral_mono_on hab hgn hki hnorm
      _ = K b-K a := hKint
      _ ≤ _ := by unfold K at *;linarith
  have hrad (b : ℝ) (hb : b<Real.log r0) : ‖g b-Gμ‖≤M*Real.exp b*(2-b) := by
    have hlim : Tendsto (fun a:ℝ=>‖g b-g a‖) atBot (nhds ‖g b-Gμ‖) := (tendsto_const_nhds.sub hgT).norm
    exact le_of_tendsto hlim (eventually_atBot.2 ⟨b,fun a ha=>hreal a b ha hb⟩)
  refine ⟨Gμ,hGμ,r,hr,hr01',L,hL,?_⟩
  intro p hp hslit
  let δ := ‖p-μ‖
  have hδ : 0<δ := by
    apply norm_pos_iff.mpr
    intro h
    exact (Complex.slitPlane_ne_zero hslit) (by apply neg_eq_zero.mp;rw [neg_sub,h])
  have hδr0 : δ<r0 := hp.trans_le hr0'
  have hδr1 : δ<r1 := hp.trans_le hr1'
  let b := Real.log δ
  have hb : b<Real.log r0 := Real.log_lt_log hδ hδr0
  have hb0 : b<0 := hb.trans hlog0
  have hbEq : g b=G ((firstOddResonance-δ:ℝ):ℂ) := by
    unfold g GS resonancePoint b
    rw [←Complex.ofReal_exp,Real.exp_log hδ,Complex.ofReal_sub]
  have hR := hrad b hb
  rw [hbEq,show Real.exp b=δ by unfold b;exact Real.exp_log hδ] at hR
  have hA := hcmp p hδr1 hslit
  have habs : |b|=-b := abs_of_neg hb0
  change ‖G p-Gμ‖≤L*δ*(1+|b|)
  calc
    _ ≤ ‖G p-G ((firstOddResonance-δ:ℝ):ℂ)‖+‖G ((firstOddResonance-δ:ℝ):ℂ)-Gμ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ N*δ*(1+|b|)+M*δ*(2-b) := add_le_add hA hR
    _ ≤ _ := by
      rw [habs]
      unfold L
      nlinarith [mul_nonneg (mul_nonneg hM hδ.le) (neg_nonneg.mpr hb0.le)]

end KGActual
#print axioms KGActual.actual_slit_absolute_source_rate

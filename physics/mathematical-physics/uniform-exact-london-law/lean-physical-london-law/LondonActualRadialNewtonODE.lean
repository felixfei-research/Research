import LondonActualRadialNewtonFlux

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000

/-- Recover the signed radial flux from its weak form against
actual C¹ compact radial profiles. Test using a localized square
of the flux defect, so no differentiability of F is assumed. -/
theorem actual_london_radial_flux_identity
    (W Z:ℝ→ℝ)(hW:Continuous W)(hZ:Continuous Z)(c:ℝ)
    (hWeak:∀(φ g:ℝ→ℝ),Continuous φ→Continuous g→(∀t,HasDerivAt φ (g t) t)→
       ∀a b:ℝ,0<a→0<b→(∀t≤a,φ t=φ 0)→(∀t≤a,g t=0)→(∀t≥b,φ t=0)→
       (∫r in Ioi (0:ℝ),W r*g r)=c*(∫r in Ioi (0:ℝ),Z r*φ r))
    {t:ℝ}(ht:0<t):
    W t= -c*(∫r in 0..t,Z r):=by
  let M:=fun r:ℝ=>∫s in 0..r,Z s
  have hMD(r:ℝ):HasDerivAt M (Z r) r:=
    intervalIntegral.integral_hasDerivAt_right (hZ.intervalIntegrable _ _) hZ.stronglyMeasurable.stronglyMeasurableAtFilter hZ.continuousAt
  have hMC:Continuous M:=continuous_iff_continuousAt.mpr (fun r=>(hMD r).continuousAt)
  let a:=t/2
  let b:=2*t
  have ha:0<a:=by dsimp [a];positivity
  have hb:0<b:=by dsimp [b];positivity
  have hat:a<t:=by dsimp [a];linarith
  have htb:t<b:=by dsimp [b];linarith
  let D:=fun r=>W r+c*M r
  let q:=fun r:ℝ=>max 0 (min (r-a) (b-r))
  let g:=fun r=>q r*D r
  let φ:=fun r:ℝ=>∫s in b..r,g s
  have hDC:Continuous D:=hW.add (continuous_const.mul hMC)
  have hqC:Continuous q:=by unfold q;fun_prop
  have hgC:Continuous g:=hqC.mul hDC
  have hPD(r:ℝ):HasDerivAt φ (g r) r:=
    intervalIntegral.integral_hasDerivAt_right (hgC.intervalIntegrable _ _) hgC.stronglyMeasurable.stronglyMeasurableAtFilter hgC.continuousAt
  have hPC:Continuous φ:=continuous_iff_continuousAt.mpr (fun r=>(hPD r).continuousAt)
  have hqL(r:ℝ)(hr:r≤a):q r=0:=by unfold q;exact max_eq_left (min_le_left _ _ |>.trans (sub_nonpos.mpr hr))
  have hqR(r:ℝ)(hr:b≤r):q r=0:=by unfold q;exact max_eq_left (min_le_right _ _ |>.trans (sub_nonpos.mpr hr))
  have hgL(r:ℝ)(hr:r≤a):g r=0:=by simp [g,hqL r hr]
  have hgR(r:ℝ)(hr:b≤r):g r=0:=by simp [g,hqR r hr]
  have hφL(r:ℝ)(hr:r≤a):φ r=φ 0:=by
    have H:(∫s in 0..r,g s)=0:=by
      rw [show (∫s in 0..r,g s)=(∫s in 0..r,(0:ℝ)) from intervalIntegral.integral_congr (fun x hx=>hgL x (by
        have Hx:=hx.2
        exact Hx.trans (max_le ha.le hr)))]
      simp
    unfold φ
    have A:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hgC.intervalIntegrable b 0) (hgC.intervalIntegrable 0 r)
    linarith only [A,H]
  have hφR(r:ℝ)(hr:b≤r):φ r=0:=by
    unfold φ
    rw [show (∫s in b..r,g s)=(∫s in b..r,(0:ℝ)) from intervalIntegral.integral_congr (fun x hx=>hgR x (by
      have Hx:=hx.1
      rwa [min_eq_left hr] at Hx))]
    simp
  have H:=hWeak φ g hPC hgC hPD a b ha hb hφL hgL hφR
  have hCut(f:ℝ→ℝ)(hf:∀r≥b,f r=0):
      (∫r in Ioi (0:ℝ), f r)=(∫r in 0..b, f r):=by
    rw [intervalIntegral.integral_of_le hb.le]
    have hSub:Ioc (0:ℝ) b⊆Ioi 0:=fun x hx=>hx.1
    rw [←restrict_restrict_of_subset hSub]
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hp
    intro hr
    exact hf r (by by_contra! hh; exact hr ⟨hp,hh.le⟩)
  rw [hCut _ (fun r hr=>by simp [hgR r hr]),hCut _ (fun r hr=>by simp [hφR r hr])] at H
  have hIBP:=intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun r _=>hMD r) (fun r _=>hPD r)
    (hZ.intervalIntegrable 0 b) (hgC.intervalIntegrable 0 b)
  have hM0:M 0=0:=by simp [M]
  rw [hM0,hφR b le_rfl] at hIBP
  simp only [mul_zero,zero_mul,sub_zero,_root_.zero_sub] at hIBP
  have hDint:(∫r in 0..b,D r*g r)=0:=by
    have hEq:(fun r=>D r*g r)=(fun r=>W r*g r+c*(M r*g r)):=by
      funext r;unfold D;ring
    rw [hEq,intervalIntegral.integral_add ((hW.mul hgC).intervalIntegrable _ _)
      ((continuous_const.mul (hMC.mul hgC)).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
    linarith only [H,congrArg (fun x:ℝ=>c*x) hIBP]
  let f:=fun r:ℝ=>q r*(D r)^2
  have hfC:Continuous f:=hqC.mul (hDC.pow 2)
  have hfN:0≤f:=fun r=>mul_nonneg (le_max_left _ _) (sq_nonneg _)
  have hfSupp:Function.support f⊆Icc (0:ℝ) b:=by
    intro r hr
    simp only [Function.mem_support] at hr
    constructor
    · by_contra! h
      exact hr (by simp [f,hqL r (h.le.trans ha.le)])
    · by_contra! h
      exact hr (by simp [f,hqR r h.le])
  have hfI:Integrable f:=hfC.integrable_of_hasCompactSupport (HasCompactSupport.intro (K:=Icc (0:ℝ) b) isCompact_Icc (fun x hx=>by by_contra! h; exact hx (hfSupp h)))
  have hIf:(∫r,f r)=∫r in 0..b,f r:=by
    symm
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro r hr
    obtain ⟨h0,h1⟩:=hfSupp hr
    refine ⟨lt_of_le_of_ne h0 ?_,h1⟩
    intro he
    subst r
    exact hr (by simp [f,hqL 0 ha.le])
  have hEq:(∫r in 0..b,f r)=∫r in 0..b,D r*g r:=by
    apply intervalIntegral.integral_congr
    intro r _
    unfold f g
    ring
  rw [hEq,hDint] at hIf
  by_contra! hn
  have hdt:D t≠0:=by
    unfold D
    dsimp [M] at *
    intro he
    apply hn
    linarith
  have hqt:0<q t:=lt_max_of_lt_right (lt_min (sub_pos.mpr hat) (sub_pos.mpr htb))
  have hft:f t≠0:=(mul_pos hqt (sq_pos_of_ne_zero hdt)).ne'
  exact (integral_pos_of_integrable_nonneg_nonzero hfC hfI hfN hft).ne' hIf

#print axioms actual_london_radial_flux_identity
end
end LondonLower

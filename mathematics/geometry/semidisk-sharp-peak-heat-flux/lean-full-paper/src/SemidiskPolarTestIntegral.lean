import SemidiskBesselTestLaplacian
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem actual_deriv_tsupport_subset (f:ℝ→ℝ):tsupport (deriv f)⊆tsupport f:=by
  have H:Function.support (deriv f)⊆Function.support (fderiv ℝ f):=by
    intro r hr h
    apply hr
    rw [←fderiv_deriv,show fderiv ℝ f r=0 from h,ContinuousLinearMap.zero_apply]
  exact (closure_mono H).trans (tsupport_fderiv_subset ℝ)

def besselTestWeight (k:ℝ) (η:ℝ→ℝ) (r:ℝ):ℝ:=
  r*scaledJ k r*deriv (deriv η) r+(2*r*scaledJ₁ k r+scaledJ k r)*deriv η r

theorem besselTestWeight_support (k:ℝ) (η:ℝ→ℝ) :
    tsupport (besselTestWeight k η)⊆tsupport η:=by
  apply closure_minimal _ isClosed_closure
  intro r hr
  by_contra H
  have hd:deriv η r=0:=notMem_tsupport_iff_eventuallyEq.mp (fun h=>H (actual_deriv_tsupport_subset _ h)) |>.self_of_nhds
  have hdd:deriv (deriv η) r=0:=notMem_tsupport_iff_eventuallyEq.mp
    (fun h=>H (actual_deriv_tsupport_subset _ (actual_deriv_tsupport_subset _ h))) |>.self_of_nhds
  exact hr (by simp [besselTestWeight,hd,hdd])

theorem actual_bessel_polar_integral {Q:Point→ℝ} (hQ:Continuous Q)
    (hZ:∀ p:Point,p.2≤0→Q p=0) (k:ℝ) {η:ℝ→ℝ} (hη:ContDiff ℝ ∞ η) {R:ℝ} (hR:0<R)
    (hs:tsupport η⊆Ioo 0 R) :
    (∫ p,Q p*(planarLaplacian (besselRadialTest k η) p+k^2*besselRadialTest k η p)) =
      ∫ r,besselTestWeight k η r*angularMoment Q r := by
  let S:=Ioo (0:ℝ) R ×ˢ Ioo (0:ℝ) Real.pi
  have hS:MeasurableSet S:=measurableSet_Ioo.prod measurableSet_Ioo
  have hST:S⊆polarCoord.target:=fun p hp=>⟨hp.1.1,⟨(neg_lt_zero.mpr Real.pi_pos).trans hp.2.1,hp.2.2⟩⟩
  let F:=fun p:Point=>besselTestWeight k η p.1*(Q (p.1*Real.cos p.2,p.1*Real.sin p.2)*Real.sin p.2)
  rw [←integral_comp_polarCoord_symm]
  have hE:(∫ p in polarCoord.target,p.1 • (Q (polarCoord.symm p)*
      (planarLaplacian (besselRadialTest k η) (polarCoord.symm p)+k^2*besselRadialTest k η (polarCoord.symm p)))) =
      ∫ p in polarCoord.target,S.indicator F p := by
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    have hp1:0<p.1:=hp.1
    have hrad:radius (p.1*Real.cos p.2,p.1*Real.sin p.2)=p.1:=polar_radius hp1.le p.2
    change p.1*(Q (p.1*Real.cos p.2,p.1*Real.sin p.2)*
      (planarLaplacian (besselRadialTest k η) (p.1*Real.cos p.2,p.1*Real.sin p.2)+
        k^2*besselRadialTest k η (p.1*Real.cos p.2,p.1*Real.sin p.2)))=_
    have hh:0<radius (p.1*Real.cos p.2,p.1*Real.sin p.2):=by rw [hrad];exact hp1
    rw [besselRadialTest_lap k hη hs hh,hrad]
    by_cases H:p∈S
    · rw [indicator_of_mem H]
      unfold F besselTestWeight
      field_simp
      <;> ring
    · rw [indicator_of_notMem H]
      by_cases hθ:0<p.2
      · have hr:R≤p.1:=le_of_not_gt (fun hr=>H ⟨⟨hp1,hr⟩,⟨hθ,hp.2.2⟩⟩)
        have he:p.1∉tsupport η:=fun h=>not_lt_of_ge hr (hs h).2
        have hd:deriv η p.1=0:=notMem_tsupport_iff_eventuallyEq.mp (fun h=>he (actual_deriv_tsupport_subset _ h)) |>.self_of_nhds
        have hdd:deriv (deriv η) p.1=0:=notMem_tsupport_iff_eventuallyEq.mp (fun h=>he (actual_deriv_tsupport_subset _ (actual_deriv_tsupport_subset _ h))) |>.self_of_nhds
        simp [hd,hdd]
      · have hsin:Real.sin p.2≤0:=Real.sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_gt hθ) hp.2.1.le
        rw [hZ _ (mul_nonpos_of_nonneg_of_nonpos hp1.le hsin),zero_mul,mul_zero]
  rw [hE,integral_indicator hS,Measure.restrict_restrict hS,inter_eq_left.mpr hST]
  have hW:Continuous (besselTestWeight k η):=by
    unfold besselTestWeight scaledJ scaledJ₁
    have hd:ContDiff ℝ ∞ (deriv η):=(contDiff_infty_iff_deriv.mp hη).2
    have hJ:Continuous (fun r:ℝ=>j1 (k*r)):=j1_smooth.continuous.comp (continuous_const.mul continuous_id)
    have hJp:Continuous (fun r:ℝ=>j1p (k*r)):=(continuous_iff_continuousAt.mpr (fun t=>(j1p_hasDeriv t).continuousAt):Continuous j1p).comp (continuous_const.mul continuous_id)
    exact ((continuous_id.mul hJ).mul (contDiff_infty_iff_deriv.mp hd).2.continuous).add
      ((((continuous_const.mul continuous_id).mul (continuous_const.mul hJp)).add hJ).mul hd.continuous)
  have hF:Continuous F:= (hW.comp continuous_fst).mul ((hQ.comp (by fun_prop)).mul (Real.continuous_sin.comp continuous_snd))
  have hFI:IntegrableOn F S (volume.prod volume):=(hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  change (∫ p in S,F p ∂volume.prod volume)=_
  rw [setIntegral_prod F hFI]
  simp only [F,integral_const_mul,angularMoment]
  rw [←integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr:r∈Ioo 0 R
  · rw [indicator_of_mem hr]
  · rw [indicator_of_notMem hr]
    have hW0:besselTestWeight k η r=0:=by
      by_contra H
      exact hr (hs (besselTestWeight_support k η (subset_tsupport _ H)))
    rw [hW0,zero_mul]

#print axioms besselTestWeight_support
#print axioms actual_bessel_polar_integral
end SemidiskPhysical

import LuRowlettActualGlobalWeakGradient
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal Convolution
namespace LuRowlettLogPotential
noncomputable section

/-- Global Weyl representatives agree pointwise with a fixed radial
convolution on every inner region where the sixfold kernel radius stays
in the annulus. The radius may be chosen uniformly on any compact interior
set; the convolution kernel itself does not depend on the representative. -/
theorem actualWeylRadialRepresentation (Y:AnnularScalarL2) (V:AnnularGradientL2)
    (hweak:∀ T:AnnularSmoothTest,⟪Y,T.grad.1⟫_ℝ= -⟪V.1,T.value⟫_ℝ ∧
      ⟪Y,T.grad.2⟫_ℝ= -⟪V.2,T.value⟫_ℝ)
    (horth:∀ T:AnnularSmoothTest,⟪V,T.grad⟫_ℝ=0)
    (W:ℂ→ℝ) (hWs:ContinuousOn W annulus) (hWe:W=ᶠ[ae annulusMeasure] (fun w=>Y w))
    (z:ℂ) (R:ℝ) (hR:0<R) (hA:closedBall z (6*R)⊆annulus) :
    W z=(∫ w,radialMollifier R hR w)⁻¹*
      actualMollification (annulus.indicator (fun w=>Y w)) (radialMollifier R hR) z := by
  obtain ⟨A,hAs,hAh,hAe⟩:=actualLocalWeyl Y V hweak horth z (2*R) (by positivity)
    (by rw [show 3*(2*R)=6*R by ring]; exact hA)
  let U:=ball z (2*R)
  have hU:U⊆annulus:=ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hA)
  have hWAE:W=ᶠ[ae (volume.restrict U)] (fun w=>Y w):=ae_restrict_of_ae_restrict_of_subset hU hWe
  have hEq:EqOn W A U:=continuousOnEqOfAnnulusAE isOpen_ball _ _ (hWs.mono hU) hAs.continuous.continuousOn (hWAE.trans hAe.symm)
  have hz:z∈U:=mem_ball_self (by positivity)
  have hm:0<∫ w,radialMollifier R hR w:=radialMollifierMassPositive R hR
  let g:=radialMollifier R hR
  let F:=annulus.indicator (fun w=>Y w)
  have hrep:=actualRadialMollifierReproduces A z R hR hAs.continuous (hAh.mono (closedBall_subset_ball (by linarith)))
  have hsup:tsupport (fun w=>g (z-w))⊆U:=
    (translatedKernelSupport g z R (radialMollifierSupport R hR)).trans (closedBall_subset_ball (by linarith))
  have hF:actualMollification F g z=actualMollification A g z:=by
    unfold actualMollification
    rw [convolution_def,convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
    have he:∀ w∉U,g (z-w)=0:=by
      intro w hw
      by_contra hn
      exact hw (hsup (subset_tsupport (fun w=>g (z-w)) hn))
    have hI1:(∫ w,F w*g (z-w))=∫ w in U,F w*g (z-w):=by
      rw [←integral_indicator isOpen_ball.measurableSet]
      apply integral_congr_ae
      filter_upwards with w
      by_cases hw:w∈U
      · rw [indicator_of_mem hw]
      · rw [indicator_of_notMem hw,he w hw,mul_zero]
    have hI2:(∫ w,A w*g (z-w))=∫ w in U,A w*g (z-w):=by
      rw [←integral_indicator isOpen_ball.measurableSet]
      apply integral_congr_ae
      filter_upwards with w
      by_cases hw:w∈U
      · rw [indicator_of_mem hw]
      · rw [indicator_of_notMem hw,he w hw,mul_zero]
    rw [hI1,hI2]
    apply integral_congr_ae
    filter_upwards [hAe,ae_restrict_mem isOpen_ball.measurableSet] with w hw hwu
    rw [show F w=Y w from indicator_of_mem (hU hwu) _,hw]
  rw [hEq hz,hF,hrep]
  field_simp [ne_of_gt hm]

#print axioms actualWeylRadialRepresentation
end
end LuRowlettLogPotential

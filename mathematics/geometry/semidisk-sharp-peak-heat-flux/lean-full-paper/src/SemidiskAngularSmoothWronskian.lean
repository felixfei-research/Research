import SemidiskLipProductIBP
import SemidiskActualAngularWeak
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem integrable_lip_deriv_compact_mul {A F:ℝ→ℝ} {C:NNReal} (hA:LipschitzWith C A)
    (hF:Continuous F) (hc:HasCompactSupport F):
    Integrable (fun r=>deriv A r*F r) := by
  apply Integrable.mono' ((continuous_const.mul hF.abs).integrable_of_hasCompactSupport hc.abs.mul_left)
    ((measurable_deriv A).mul hF.measurable).aestronglyMeasurable
  filter_upwards with r
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (lip_deriv_bound hA r) (abs_nonneg _)

theorem smooth_wronskian_sign_test {Q:Point→ℝ} {C:NNReal} (hQ:LipschitzWith C Q)
    (k:ℝ) {η:ℝ→ℝ} (hη:ContDiff ℝ ∞ η) {R:ℝ} (hR:0<R) (hs:tsupport η⊆Ioo 0 R)
    (hw:0≤∫ r,besselTestWeight k η r*angularMoment Q r):
    (∫ r,angularW (angularMoment Q) (scaledJ k) (deriv (angularMoment Q)) (scaledJ₁ k) r*deriv η r)≤0 := by
  let A:=angularMoment Q
  let J:=scaledJ k
  let Jp:=scaledJ₁ k
  let F:=fun r:ℝ=>r*J r*deriv η r
  have hA:=angularMoment_lipschitz hQ
  have hJ:ContDiff ℝ ∞ J:=j1_smooth.comp (contDiff_const.mul contDiff_id)
  have hDη:ContDiff ℝ ∞ (deriv η):=(contDiff_infty_iff_deriv.mp hη).2
  have hF:ContDiff ℝ ∞ F:=(contDiff_id.mul hJ).mul hDη
  have hFs:tsupport F⊆tsupport η:=by
    apply closure_minimal _ isClosed_closure
    intro r hr
    by_contra H
    have h0:deriv η r=0:=notMem_tsupport_iff_eventuallyEq.mp (fun h=>H (actual_deriv_tsupport_subset _ h)) |>.self_of_nhds
    exact hr (by simp [F,h0])
  have hFc:HasCompactSupport F:=(isCompact_Icc : IsCompact (Icc 0 R)).of_isClosed_subset isClosed_closure
    (hFs.trans (hs.trans Ioo_subset_Icc_self))
  have hI:=lip_smooth_compact_IBP hA hF hR (hFs.trans hs)
  have hFDeriv(r:ℝ):deriv F r=(J r+r*Jp r)*deriv η r+r*J r*deriv (deriv η) r:=by
    have H:=((hasDerivAt_id r).mul (scaledJ_hasDeriv k r)).mul ((hDη.differentiable (by simp) _).hasDerivAt)
    simpa [F,J,Jp] using H.deriv
  have hJp:Continuous Jp:=continuous_const.mul ((continuous_iff_continuousAt.mpr (fun t=>(j1p_hasDeriv t).continuousAt):Continuous j1p).comp (continuous_const.mul continuous_id))
  let B:=fun r:ℝ=>r*Jp r*deriv η r
  have hB:Continuous B:=(continuous_id.mul hJp).mul hDη.continuous
  have hηc:HasCompactSupport η:=(isCompact_Icc : IsCompact (Icc 0 R)).of_isClosed_subset isClosed_closure (hs.trans Ioo_subset_Icc_self)
  have hBc:HasCompactSupport B:=hηc.deriv.mul_left
  have h1:=integrable_lip_deriv_compact_mul hA hF.continuous hFc
  have h2:Integrable (fun r=>A r*deriv F r):=
    (hA.continuous.mul (contDiff_infty_iff_deriv.mp hF).2.continuous).integrable_of_hasCompactSupport hFc.deriv.mul_left
  have h3:Integrable (fun r=>A r*B r):=(hA.continuous.mul hB).integrable_of_hasCompactSupport hBc.mul_left
  have hE:∀ r,angularW A J (deriv A) Jp r*deriv η r=deriv A r*F r-A r*B r:=by
    intro r;unfold angularW F B;ring
  have hW:∀ r,besselTestWeight k η r*A r=A r*deriv F r+A r*B r:=by
    intro r;rw [hFDeriv];unfold besselTestWeight B;change _=_;ring
  change 0≤∫ r,besselTestWeight k η r*A r at hw
  change (∫ r,angularW A J (deriv A) Jp r*deriv η r)≤0
  simp_rw [hW] at hw
  simp_rw [hE]
  rw [integral_add h1 h2] at hI
  rw [integral_add h2 h3] at hw
  rw [integral_sub h1 h3]
  linarith

#print axioms integrable_lip_deriv_compact_mul
#print axioms smooth_wronskian_sign_test
end SemidiskPhysical

import ChasmanGlobalL2Mollification
import ChasmanActualWeakH2Main

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal Convolution
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000

/-- A measurable representative of a restricted L² field, extended by
zero. This does not assert any boundary weak derivative for the extension. -/
def plateZeroExtend {d:ℕ} {Ω:Set (Fin d→ℝ)} {f:(Fin d→ℝ)→ℝ}
    (hf:MemLp f 2 (volume.restrict Ω)):(Fin d→ℝ)→ℝ :=
  Ω.indicator (hf.1.mk f)

lemma plateZeroExtend_ae {d:ℕ} {Ω:Set (Fin d→ℝ)} (hΩ:MeasurableSet Ω)
    {f:(Fin d→ℝ)→ℝ} (hf:MemLp f 2 (volume.restrict Ω)):
    plateZeroExtend hf =ᵐ[volume.restrict Ω] f := by
  filter_upwards [hf.1.ae_eq_mk,ae_restrict_mem hΩ] with x hx hxm
  simp [plateZeroExtend,indicator_of_mem hxm,←hx]

lemma plateZeroExtend_measurable {d:ℕ} {Ω:Set (Fin d→ℝ)} (hΩ:MeasurableSet Ω)
    {f:(Fin d→ℝ)→ℝ} (hf:MemLp f 2 (volume.restrict Ω)):
    Measurable (plateZeroExtend hf) :=
  hf.1.stronglyMeasurable_mk.measurable.indicator hΩ

lemma plateZeroExtend_memLp {d:ℕ} {Ω:Set (Fin d→ℝ)} (hΩ:MeasurableSet Ω)
    {f:(Fin d→ℝ)→ℝ} (hf:MemLp f 2 (volume.restrict Ω)):
    MemLp (plateZeroExtend hf) 2 volume :=
  (memLp_indicator_iff_restrict hΩ).2 ((memLp_congr_ae hf.1.ae_eq_mk).mp hf)

lemma actual_originBall_eq_radiusBall (d:ℕ):
    actualOriginBall d=actualRadiusBall d 1 := by
  ext x; simp [actualOriginBall,actualCenteredUnitBall,actualRadiusBall]

lemma actual_radius_norm_upper {d:ℕ}(x:Fin d→ℝ):
    actualRadius x≤((d:ℝ)+1)*‖x‖ := by
  have H:actualRadius x^2≤((d:ℝ)+1)^2*‖x‖^2:=by
    rw [actual_radius_sq]
    calc
      _≤∑ _i:Fin d,‖x‖^2:=by
        apply Finset.sum_le_sum
        intro i _
        have h:=norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at h
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
      _=(d:ℝ)*‖x‖^2:=by simp
      _≤_:=by
        apply mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hd:0≤(d:ℝ):=by positivity
        nlinarith [sq_nonneg (d:ℝ)]
  have hP:0≤((d:ℝ)+1)*‖x‖:=by positivity
  have H':actualRadius x^2≤(((d:ℝ)+1)*‖x‖)^2:=by rw [mul_pow];exact H
  simpa only [abs_of_nonneg (actual_radius_nonneg x),abs_of_nonneg hP] using sq_le_sq.mp H'

/-- A genuinely normalized compact C¹ kernel exists at every positive
sup-norm scale (the space is finite dimensional, including d=0). -/
lemma plate_normalized_mollifier {d:ℕ}{δ:ℝ}(hδ:0<δ):
    ∃φ:(Fin d→ℝ)→ℝ,ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      (∀y,0≤φ y) ∧ (∫y,φ y)=1 ∧ (∀y,δ≤‖y‖→φ y=0) := by
  let b:ContDiffBump (0:Fin d→ℝ):=⟨δ/4,δ/2,by positivity,by linarith⟩
  refine ⟨b.normed volume,b.contDiff_normed,b.hasCompactSupport_normed,b.nonneg_normed,b.integral_normed,?_⟩
  intro y hy
  by_contra hn
  have H: y∈Function.support (b.normed volume):=hn
  rw [b.support_normed_eq,mem_ball,dist_zero_right] at H
  dsimp [b] at H
  linarith

/-- The reflected kernel translated to x is a valid distributional
test wholly inside the original unit ball, if x is in the inner ball. -/
lemma plate_reflected_kernel_support {d:ℕ}{R δ:ℝ}
    (hgap:R+((d:ℝ)+1)*δ<1) {x:Fin d→ℝ} (hx:x∈actualRadiusBall d R)
    {φ:(Fin d→ℝ)→ℝ}(hSupp:∀y,δ≤‖y‖→φ y=0):
    tsupport (fun y=>φ (x-y)) ⊆ actualOriginBall d := by
  rw [actual_originBall_eq_radiusBall]
  have H:tsupport (fun y=>φ (x-y))⊆{y|‖x-y‖≤δ}:=by
    apply closure_minimal
    · intro y hy
      change φ (x-y) ≠ 0 at hy
      exact (lt_of_not_ge (fun h=>hy (hSupp _ h))).le
    · exact isClosed_le (continuous_const.sub continuous_id).norm continuous_const
  intro y hy
  have hnorm:‖x-y‖≤δ:=H hy
  have HR:actualRadius x<R:=hx
  have hD:actualRadius (y-x)≤((d:ℝ)+1)*δ:=by
    apply (actual_radius_norm_upper _).trans
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hnorm (by positivity)
  have hT:=actual_radius_triangle x (y-x)
  have he:x+(y-x)=y:=by abel
  rw [he] at hT
  change actualRadius y<1
  linarith

/-- Actual pointwise derivative of the local convolution inside the
inner ball. Weak derivatives are used only against tests supported
strictly within the domain, so zero extension creates no spurious
boundary condition. -/
theorem plate_local_weak_convolution {d:ℕ}{R δ:ℝ}
    (hgap:R+((d:ℝ)+1)*δ<1) (j:Fin d)
    (F G:(Fin d→ℝ)→ℝ)
    (hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (hG:MemLp G 2 (volume.restrict (actualOriginBall d)))
    (hW:PlateWeakPartialOn (actualOriginBall d) j F G)
    (φ:(Fin d→ℝ)→ℝ)(hφ:ContDiff ℝ 1 φ)(hφS:HasCompactSupport φ)
    (hSupp:∀y,δ≤‖y‖→φ y=0):
    ContDiff ℝ 1 (plateScalarConvolution volume (plateZeroExtend hF) φ) ∧
      ∀x∈actualRadiusBall d R,
        platePartial (plateScalarConvolution volume (plateZeroExtend hF) φ) j x =
        plateScalarConvolution volume (plateZeroExtend hG) φ x := by
  let X:=Fin d→ℝ
  let Ω:=actualOriginBall d
  have hΩ:MeasurableSet Ω:=by rw [show Ω=actualRadiusBall d 1 from actual_originBall_eq_radiusBall _];exact actual_radiusBall_measurable _ _
  let F0:=plateZeroExtend hF
  let G0:=plateZeroExtend hG
  let L:=ContinuousLinearMap.mul ℝ ℝ
  have hLoc:LocallyIntegrable F0 volume:=(plateZeroExtend_memLp hΩ hF).locallyIntegrable (by norm_num)
  refine ⟨hφS.contDiff_convolution_right L hLoc hφ,?_⟩
  intro x hx
  unfold platePartial
  have hd:(fderiv ℝ (plateScalarConvolution volume F0 φ) x)=
      (F0 ⋆[L.precompR X,volume] fderiv ℝ φ) x:=
    (hφS.hasFDerivAt_convolution_right L hLoc hφ x).fderiv
  change fderiv ℝ (plateScalarConvolution volume F0 φ) x (fun i=>actualDelta i j)=_
  rw [hd,convolution_precompR_apply L hLoc (hφS.fderiv ℝ) (hφ.continuous_fderiv le_rfl)]
  let g:=fun y:X=>φ (x-y)
  have hg:ContDiff ℝ 1 g:=hφ.comp (contDiff_const.sub contDiff_id)
  have hgS:HasCompactSupport g:=by
    let h:Homeomorph X X:=(Homeomorph.neg X).trans (Homeomorph.addLeft x)
    have he:⇑h=(fun y:X=>x-y):=by funext y;simp [h,sub_eq_add_neg]
    change HasCompactSupport (φ ∘ (fun y:X=>x-y))
    rw [←he]
    exact hφS.comp_homeomorph h
  have hgΩ:tsupport g⊆Ω:=plate_reflected_kernel_support hgap hx hSupp
  have hgD(y:X):platePartial g j y= -(fderiv ℝ φ (x-y) (fun i=>actualDelta i j)):=by
    have H:HasFDerivAt (fun z:X=>x-z) (-(ContinuousLinearMap.id ℝ X)) y:=by
      simpa using (hasFDerivAt_const (𝕜:=ℝ) x y).sub (hasFDerivAt_id (𝕜:=ℝ) y)
    have K:HasFDerivAt φ (fderiv ℝ φ (x-y)) (x-y):=((hφ.differentiable le_rfl) _).hasFDerivAt
    have HK:HasFDerivAt g ((fderiv ℝ φ (x-y)).comp (-(ContinuousLinearMap.id ℝ X))) y:=K.comp y H
    rw [platePartial,HK.fderiv]
    simp
  have W:=hW g hg hgS hgΩ
  have E1:(∫y in Ω,F y*platePartial g j y)=(∫y in Ω,F0 y*platePartial g j y):=by
    apply integral_congr_ae
    filter_upwards [plateZeroExtend_ae hΩ hF] with y hy
    change F y*platePartial g j y=plateZeroExtend hF y*platePartial g j y
    rw [hy]
  have E2:(∫y in Ω,G y*g y)=(∫y in Ω,G0 y*g y):=by
    apply integral_congr_ae
    filter_upwards [plateZeroExtend_ae hΩ hG] with y hy
    change G y*g y=plateZeroExtend hG y*g y
    rw [hy]
  change (∫y in Ω,F y*platePartial g j y)=-(∫y in Ω,G y*g y) at W
  rw [E1,E2] at W
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,setIntegral_eq_integral_of_forall_compl_eq_zero] at W
  · simp_rw [hgD,mul_neg,integral_neg,neg_inj] at W
    change (∫y:X,F0 y*fderiv ℝ φ (x-y) (fun i=>actualDelta i j))=∫y:X,G0 y*φ (x-y)
    exact W
  · intro y hy
    change y∉actualOriginBall d at hy
    simp [G0,plateZeroExtend,hy]
  · intro y hy
    change y∉actualOriginBall d at hy
    simp [F0,plateZeroExtend,hy]

#print axioms plate_normalized_mollifier
#print axioms plate_local_weak_convolution
end
end ChasmanFreePlate

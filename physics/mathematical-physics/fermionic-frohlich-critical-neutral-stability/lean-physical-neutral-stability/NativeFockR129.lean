import NativeFockR128

/-! Fixed-radius short-field weak integration by parts for arbitrary
finite electron number, including one. All smeared outer integrals
are separately integrable, including the actual cross-Fock pairing. -/
noncomputable section
set_option maxHeartbeats 600000
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]

theorem affine_profile_outer_integrable (f:PhysSpace→ℝ)(hf:Integrable f volume)
    (φ:(ι→PhysSpace)×PhysSpace→ℝ)(hφ:Continuous φ)(hc:HasCompactSupport φ)(r b:ℝ)(hr:0<r)(i:ι):
    Integrable (fun X=>∫ y,scaledShortProfile r b f (X i) y*φ (X,y)) (particleVolume ι) := by
  obtain ⟨C,hC⟩:BddAbove ((fun z=>‖φ z‖) '' tsupport φ):=hc.isCompact.bddAbove_image hφ.norm.continuousOn
  let D:=max C 0
  have hD:0≤D:=le_max_right _ _
  have hDφ(z:(ι→PhysSpace)×PhysSpace):‖φ z‖≤D:=by
    by_cases hz:z∈tsupport φ
    · exact (hC ⟨z,hz,rfl⟩).trans (le_max_left _ _)
    · have h0:φ z=0:=by by_contra H;exact hz (subset_tsupport _ H)
      simp [h0,hD]
  let J:=fun X:ι→PhysSpace=>∫ z,f z*φ (X,X i+r•z)
  have hF:∀ X:ι→PhysSpace,AEStronglyMeasurable (fun z=>f z*φ (X,X i+r•z)) volume:=by
    intro X
    exact hf.aestronglyMeasurable.mul (hφ.comp (by fun_prop)).aestronglyMeasurable
  have hdom:∀ X:ι→PhysSpace,∀ᵐ z∂(volume:Measure PhysSpace),‖f z*φ (X,X i+r•z)‖≤D*‖f z‖:=by
    intro X;apply Eventually.of_forall;intro z
    rw [norm_mul,mul_comm D];exact mul_le_mul_of_nonneg_left (hDφ _) (norm_nonneg _)
  have hJ:Continuous J:=continuous_of_dominated hF hdom (hf.norm.const_mul D)
    (Eventually.of_forall (fun z=>continuous_const.mul (hφ.comp (by fun_prop))))
  have hJC:HasCompactSupport J:=by
    apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_fst)
    intro X hX;by_contra H
    have hz(z:PhysSpace):φ (X,X i+r•z)=0:=by by_contra h;exact H ⟨_,subset_tsupport _ h,rfl⟩
    exact hX (by simp [J,hz])
  have he(X:ι→PhysSpace):(∫ y,scaledShortProfile r b f (X i) y*φ (X,y))=b*r^3*J X:=by
    let P:=fun z=>f z*φ (X,radialAffine r (X i) z)
    have hE(y:PhysSpace):scaledShortProfile r b f (X i) y*φ (X,y)=b*P (r⁻¹•(y-X i)):=by
      unfold scaledShortProfile P
      rw [radial_affine_inverse r hr (X i) y]
      ring
    simp_rw [hE,integral_const_mul,translated_physical_scale_integral r hr]
    rw [mul_assoc]
    rfl
  simp_rw [he]
  exact (hJ.integrable_of_hasCompactSupport hJC).const_mul _

theorem fixed_short_moment_derivative_split (φ:(ι→PhysSpace)×PhysSpace→ℝ)(hφ:ContDiff ℝ 1 φ)(hc:HasCompactSupport φ)
    (r:ℝ)(hr:0<r)(i:ι)(l:Fin 3)(X:ι→PhysSpace):
    fixedShortMomentDerivative φ r i l X=
      (∫ y,fixedRadiusH r i l X y*fderiv ℝ φ (X,y) (electronicDirection i (physBasis l),0))+
      (∫ y,fixedRadiusH r i l X y*fderiv ℝ φ (X,y) (0,physBasis l)) := by
  let w:=electronicDirection i (physBasis l)
  let v:=physBasis l
  have H:=actual_joint_short_weak_product l φ hφ hc X w (X i) v (fun _=>r) (fun _=>0) 1 0
    zero_lt_one le_rfl (fun t _=>hasDerivAt_const t r) (fun t _=>by norm_num) hr
  have hφX:ContDiff ℝ 1 (fun y=>φ (X,y)):=hφ.comp (by fun_prop)
  have hcφX:=joint_slice_compact φ hc X
  have Hd:=actual_moving_short_weak_pairing l (fun y=>φ (X,y)) hφX hcφX (X i) v
    (fun _=>r) (fun _=>0) 1 0 zero_lt_one le_rfl (fun t _=>hasDerivAt_const t r) (fun t _=>by norm_num) hr
  have H0:=fixed_short_moment_derivative φ hφ hc r i l X
  have he:(fun t:ℝ=>fixedShortMoment φ r i l (X+t•w))=
      (fun t:ℝ=>∫ y,scaledShortProfile r r⁻¹ (fixedRadialH l) (X i+t•v) y*φ (X+t•w,y)):=by
    funext t
    rw [actual_short_scaled_pair_integral _ hr]
    unfold fixedShortMoment w v electronicDirection
    simp
  rw [he] at H0
  rw [H0.deriv] at H
  rw [Hd.deriv] at H
  have hF(y:PhysSpace):fderiv ℝ (fun y=>φ (X,y)) y v=fderiv ℝ φ (X,y) (0,v):=by
    have h:= (hφ.differentiable le_rfl (X,y)).hasFDerivAt.comp y (hasFDerivAt_const X y |>.prodMk (hasFDerivAt_id y))
    exact congrArg (fun f:(PhysSpace→L[ℝ]ℝ)=>f v) h.fderiv
  simp only [zero_mul,add_zero] at H
  simp_rw [hF] at H
  unfold fixedRadiusH
  exact H.trans (add_comm _ _)

theorem fixed_short_integrated_identity (φ:(ι→PhysSpace)×PhysSpace→ℝ)(hφ:ContDiff ℝ 1 φ)(hc:HasCompactSupport φ)
    (r:ℝ)(hr:0<r)(i:ι):
    Integrable (fun X=>∫ y,fixedRadiusS r i X y*φ (X,y)) (particleVolume ι)∧
    (∀ l,Integrable (fun X=>∫ y,fixedRadiusH r i l X y*fderiv ℝ φ (X,y) (electronicDirection i (physBasis l),0)) (particleVolume ι))∧
    (∫ X,(∫ y,fixedRadiusS r i X y*φ (X,y)) ∂particleVolume ι)=
      ∑ l:Fin 3,∫ X,(∫ y,fixedRadiusH r i l X y*fderiv ℝ φ (X,y) (electronicDirection i (physBasis l),0)) ∂particleVolume ι := by
  let S:=fun X=>∫ y,fixedRadiusS r i X y*φ (X,y)
  let A:=fun l:Fin 3=>fun X=>∫ y,fixedRadiusH r i l X y*fderiv ℝ φ (X,y) (electronicDirection i (physBasis l),0)
  have hS:Integrable S (particleVolume ι):=
    affine_profile_outer_integrable fixedRadialShort (by simpa using (actual_fixed_radial_weak_pairing (fun _=>1) contDiff_const).1) φ hφ.continuous hc r _ hr i
  have hA(l:Fin 3):Integrable (A l) (particleVolume ι):=
    affine_profile_outer_integrable _ (actual_fixed_H_integrable l) _
      ((hφ.continuous_fderiv le_rfl).clm_apply continuous_const)
      (hc.fderiv_apply ℝ _) r _ hr i
  have hD(l:Fin 3):=fixed_short_moment_derivative_integrated φ hφ hc r i l
  have he(X:ι→PhysSpace): (∑ l:Fin 3,fixedShortMomentDerivative φ r i l X)= (∑ l,A l X)-S X:=by
    simp_rw [fixed_short_moment_derivative_split φ hφ hc r hr i _ X,Finset.sum_add_distrib]
    have hW:=actual_scaled_fixed_radial_weak_pairing r hr (X i) (fun y=>φ (X,y)) (hφ.comp (by fun_prop))
    dsimp only at hW
    have hφd(y:PhysSpace)(v:PhysSpace):fderiv ℝ (fun y=>φ (X,y)) y v=fderiv ℝ φ (X,y) (0,v):=by
      have h:= (hφ.differentiable le_rfl (X,y)).hasFDerivAt.comp y (hasFDerivAt_const X y |>.prodMk (hasFDerivAt_id y))
      exact congrArg (fun f:(PhysSpace→L[ℝ]ℝ)=>f v) h.fderiv
    simp_rw [hφd] at hW
    have hW':S X= -(∑ l,∫ y,fixedRadiusH r i l X y*fderiv ℝ φ (X,y) (0,physBasis l)):=by
      unfold S fixedRadiusS fixedRadiusH
      simp_rw [mul_comm (scaledShortProfile r ((r⁻¹)^2) fixedRadialShort (X i) _) _]
      exact hW.2.2
    change (∑ l,A l X)+(∑ l,∫ y,fixedRadiusH r i l X y*fderiv ℝ φ (X,y) (0,physBasis l))=_
    linarith only [hW']
  have h:=integral_finset_sum (μ:=particleVolume ι) Finset.univ (fun l _=>(hD l).1)
  simp_rw [(fun l=>(hD l).2),Finset.sum_const_zero] at h
  simp_rw [he] at h
  rw [integral_sub (integrable_finset_sum _ (fun l _=>hA l)) hS,integral_finset_sum _ (fun l _=>hA l)] at h
  exact ⟨hS,hA,by linarith⟩

end NeutralFrohlichFock

import ChasmanActualOrthogonalAction

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Matrix
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 2500000

def plateRotFun {d:ℕ}(R:PlateOG d)(F:(Fin d→ℝ)→ℝ): (Fin d→ℝ)→ℝ:=
  fun x=>F (plateOrthoEquiv R x)

def plateRotGrad {d:ℕ}(R:PlateOG d)(G:Fin d→(Fin d→ℝ)→ℝ)(j:Fin d)(x:Fin d→ℝ):ℝ:=
  ∑k,(R:Matrix (Fin d) (Fin d) ℝ) k j*G k (plateOrthoEquiv R x)

def plateRotHess {d:ℕ}(R:PlateOG d)(H:Fin d→Fin d→(Fin d→ℝ)→ℝ)(j l:Fin d)(x:Fin d→ℝ):ℝ:=
  ∑k,(R:Matrix (Fin d) (Fin d) ℝ) k j*(∑m,(R:Matrix (Fin d) (Fin d) ℝ) m l*H k m (plateOrthoEquiv R x))

lemma plate_ortho_basis_apply {d:ℕ}(R:PlateOG d)(j k:Fin d):
    plateOrthoEquiv R (fun i=>actualDelta i j) k=(R:Matrix (Fin d) (Fin d) ℝ) k j:=by
  simp [plate_ortho_apply,Matrix.mulVec,dotProduct,actualDelta,mul_ite]

lemma plate_ortho_test_partial {d:ℕ}(R:PlateOG d)
    (φ:(Fin d→ℝ)→ℝ)(hφ:ContDiff ℝ 1 φ)(j:Fin d)(y:Fin d→ℝ):
    (∑k,(R:Matrix (Fin d) (Fin d) ℝ) k j*
      platePartial (φ∘(plateOrthoEquiv R).symm) k y)=
      platePartial φ j ((plateOrthoEquiv R).symm y):=by
  let e:=plateOrthoEquiv R
  have H:=plate_fderiv_coord_sum (φ∘e.symm) y (e (fun i=>actualDelta i j))
  simp only [plate_ortho_basis_apply,e] at H
  rw [←H]
  unfold platePartial
  rw [fderiv_comp y (hφ.differentiable (by norm_num) _) e.symm.hasFDerivAt.differentiableAt,
    e.symm.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ φ (e.symm y)) (e.symm_apply_apply _)

lemma plate_ortho_memLp {d:ℕ}(R:PlateOG d)
    {F:(Fin d→ℝ)→ℝ}(hF:MemLp F 2 (volume.restrict (actualOriginBall d))):
    MemLp (plateRotFun R F) 2 (volume.restrict (actualOriginBall d)):=
  hF.comp_measurePreserving (plate_ortho_map_ball R)

lemma plate_ortho_grad_memLp {d:ℕ}(R:PlateOG d)
    {G:Fin d→(Fin d→ℝ)→ℝ}(hG:∀k,MemLp (G k) 2 (volume.restrict (actualOriginBall d)))(j:Fin d):
    MemLp (plateRotGrad R G j) 2 (volume.restrict (actualOriginBall d)):=by
  convert memLp_finset_sum' (Finset.univ:Finset (Fin d))
    (fun k _=>(plate_ortho_memLp R (hG k)).const_mul ((R:Matrix (Fin d) (Fin d) ℝ) k j)) using 1
  funext x;simp [plateRotGrad,plateRotFun,Finset.sum_apply]

/-- Exact actual distributional first derivative under an arbitrary
real orthogonal matrix. No differentiability of F or its weak field. -/
theorem plate_ortho_weak_partial {d:ℕ}(R:PlateOG d)
    {F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}
    (hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (hG:∀k,MemLp (G k) 2 (volume.restrict (actualOriginBall d)))
    (hW:∀k,PlateWeakPartialOn (actualOriginBall d) k F (G k))(j:Fin d):
    PlateWeakPartialOn (actualOriginBall d) j (plateRotFun R F) (plateRotGrad R G j):=by
  intro φ hφ hS hSub
  let μ:=volume.restrict (actualOriginBall d)
  let e:=plateOrthoEquiv R
  let ψ:=φ∘e.symm
  have hψ:ContDiff ℝ 1 ψ:=hφ.comp e.symm.contDiff
  have hψS:HasCompactSupport ψ:=hS.comp_homeomorph e.symm.toHomeomorph
  have hψSub:tsupport ψ⊆actualOriginBall d:=by
    unfold ψ tsupport
    rw [Function.support_comp_eq_preimage]
    change closure (⇑e.symm.toHomeomorph ⁻¹' Function.support φ)⊆_
    rw [←e.symm.toHomeomorph.preimage_closure]
    intro x hx
    have H:e.symm x∈actualOriginBall d:=hSub hx
    rw [actual_originBall_eq_radiusBall] at H ⊢
    change actualRadius (e.symm x)<1 at H
    change actualRadius ((plateOrthoEquiv R).symm x)<1 at H
    rw [plate_ortho_symm_apply,plate_ortho_radius] at H
    exact H
  have hψL:MemLp ψ 2 μ:=by
    change MemLp ψ 2 (volume.restrict (actualOriginBall d))
    rw [actual_originBall_eq_radiusBall]
    exact plate_memLp_continuous_radiusBall hψ.continuous
  have hψD(k:Fin d):MemLp (platePartial ψ k) 2 μ:=by
    change MemLp (platePartial ψ k) 2 (volume.restrict (actualOriginBall d))
    rw [actual_originBall_eq_radiusBall]
    exact plate_memLp_continuous_radiusBall ((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hp:=plate_ortho_map_ball R
  have hEmb:=e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have HL(k:Fin d):Integrable (fun y=>F y*platePartial ψ k y) μ:=hF.integrable_mul (hψD k)
  have HR(k:Fin d):Integrable (fun y=>G k y*ψ y) μ:=(hG k).integrable_mul hψL
  change (∫x,plateRotFun R F x*platePartial φ j x ∂μ)=-(∫x,plateRotGrad R G j x*φ x ∂μ)
  calc
    _=∫y,F y*platePartial φ j (e.symm y) ∂μ:=by
      have HH:=hp.integral_comp hEmb (fun y=>F y*platePartial φ j (e.symm y))
      change (∫x,F (e x)*platePartial φ j (e.symm (e x)) ∂μ)=_ at HH
      simp only [ContinuousLinearEquiv.symm_apply_apply] at HH
      exact HH
    _=∫y,∑k,(R:Matrix (Fin d) (Fin d) ℝ) k j*(F y*platePartial ψ k y) ∂μ:=by
      apply integral_congr_ae
      exact Eventually.of_forall (fun y=>by
        have H:=plate_ortho_test_partial R φ hφ j y
        change F y*platePartial φ j (e.symm y)=_
        rw [←H,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _=>by change _= (R:Matrix (Fin d) (Fin d) ℝ) k j*(F y*platePartial ψ k y);ring))
    _=∑k,(R:Matrix (Fin d) (Fin d) ℝ) k j*(∫y,F y*platePartial ψ k y ∂μ):=by
      rw [integral_finset_sum _ (fun k _=>(HL k).const_mul _)];simp_rw [integral_const_mul]
    _= -(∑k,(R:Matrix (Fin d) (Fin d) ℝ) k j*(∫y,G k y*ψ y ∂μ)):=by
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [←mul_neg]
      exact congrArg (fun z:ℝ=>(R:Matrix (Fin d) (Fin d) ℝ) k j*z) (hW k ψ hψ hψS hψSub)
    _= -(∫y,(∑k,(R:Matrix (Fin d) (Fin d) ℝ) k j*G k y)*ψ y ∂μ):=by
      simp_rw [Finset.sum_mul,mul_assoc,integral_finset_sum _ (fun k _=>(HR k).const_mul _),integral_const_mul]
    _= -(∫x,plateRotGrad R G j x*φ x ∂μ):=by
      have HH:=hp.integral_comp hEmb (fun y=>(∑k,(R:Matrix (Fin d) (Fin d) ℝ) k j*G k y)*ψ y)
      change (∫x,plateRotGrad R G j x*φ (e.symm (e x)) ∂μ)=_ at HH
      simp only [ContinuousLinearEquiv.symm_apply_apply] at HH
      rw [HH]

#print axioms plate_ortho_weak_partial
end
end ChasmanFreePlate

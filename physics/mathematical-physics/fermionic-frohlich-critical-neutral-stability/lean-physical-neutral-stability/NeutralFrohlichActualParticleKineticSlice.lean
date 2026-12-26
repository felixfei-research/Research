import NeutralFrohlichActualPhysicalSliceC1

/-! Identification of the actual strong Hilbert probe derivative
with the derivative of the physical N-particle state in exactly
one particle coordinate. The coordinate basis kinetic density is
therefore the genuine conditional integral of squared partials. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit NeutralFrohlichLT
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def particleProbeInsertion (i : ι) : PhysSpace→L[ℝ] (ι→PhysSpace) :=
  ContinuousLinearMap.pi (fun j => if j=i then ContinuousLinearMap.id ℝ PhysSpace else 0)

theorem particleProbeInsertion_apply (i j : ι) (u : PhysSpace) :
    particleProbeInsertion i u j = if j=i then u else 0 := by
  unfold particleProbeInsertion
  rw [ContinuousLinearMap.pi_apply]
  by_cases h:j=i <;> simp [h]

theorem joinMaskProbe_affine (σ : Mask ι) (i : ProbeIndex σ)
    (z : AnchorIndex σ→PhysSpace) (t : OtherProbe σ i→PhysSpace) :
    (fun y : PhysSpace => joinMaskProbe σ i (z,(y,t))) =
      fun y => joinMaskProbe σ i (z,(0,t))+particleProbeInsertion i.1 y := by
  funext y j
  rw [Pi.add_apply,particleProbeInsertion_apply]
  by_cases hj:j∈anchorSet σ
  · have hji:j≠i.1 := by intro hh;exact i.2 (hh ▸ hj)
    rw [if_neg hji,add_zero]
    exact (joinMaskProbe_anchor σ i (z,(y,t)) ⟨j,hj⟩).trans
      (joinMaskProbe_anchor σ i (z,(0,t)) ⟨j,hj⟩).symm
  · let k : ProbeIndex σ := ⟨j,hj⟩
    by_cases hk:k=i
    · have hji : j=i.1 := congrArg Subtype.val hk
      rw [hji,if_pos rfl,joinMaskProbe_coord,joinMaskProbe_coord,zero_add]
    · have hji:j≠i.1 := fun hh=>hk (Subtype.ext hh)
      rw [if_neg hji,add_zero]
      exact (joinMaskProbe_other σ i (z,(y,t)) ⟨k,hk⟩).trans
        (joinMaskProbe_other σ i (z,(0,t)) ⟨k,hk⟩).symm

theorem joinMaskProbe_hasFDerivAt (σ : Mask ι) (i : ProbeIndex σ)
    (z : AnchorIndex σ→PhysSpace) (t : OtherProbe σ i→PhysSpace) (y : PhysSpace) :
    HasFDerivAt (fun y : PhysSpace => joinMaskProbe σ i (z,(y,t))) (particleProbeInsertion i.1) y := by
  rw [joinMaskProbe_affine σ i z t]
  exact (particleProbeInsertion i.1).hasFDerivAt.const_add _

def actualParticlePartial (ψ : (ι→PhysSpace)→E) (i : ι) (u : PhysSpace) (X : ι→PhysSpace) : E :=
  fderiv ℝ ψ X (particleProbeInsertion i u)

theorem actualParticlePartial_continuous (ψ : (ι→PhysSpace)→E) (i : ι) (u : PhysSpace)
    (hψ : ContDiff ℝ 1 ψ) : Continuous (actualParticlePartial ψ i u) :=
  (hψ.continuous_fderiv le_rfl).clm_apply continuous_const

theorem actualParticlePartial_compact (ψ : (ι→PhysSpace)→E) (i : ι) (u : PhysSpace)
    (hc : HasCompactSupport ψ) : HasCompactSupport (actualParticlePartial ψ i u) :=
  hc.fderiv_apply ℝ (particleProbeInsertion i u)

theorem commonProbeJoint_partial (σ : Mask ι) (i : ProbeIndex σ) (ψ : (ι→PhysSpace)→E)
    (z : AnchorIndex σ→PhysSpace) (hψ : ContDiff ℝ 1 ψ) (y u : PhysSpace) (t : CommonOtherSpace σ) :
    jointPartial (commonProbeJoint σ i ψ z) y u t =
      actualParticlePartial ψ i.1 u (joinMaskProbe σ i (z,(y,commonOtherChart σ i t))) := by
  let F := commonProbeJoint σ i ψ z
  let J : PhysSpace→(ι→PhysSpace) := fun y => joinMaskProbe σ i (z,(y,commonOtherChart σ i t))
  have h1 : HasFDerivAt (fun y : PhysSpace => F (y,t))
      ((fderiv ℝ F (y,t)).comp (ContinuousLinearMap.inl ℝ PhysSpace (CommonOtherSpace σ))) y := by
    have hh := ((commonProbeJoint_contDiff σ i ψ z hψ).differentiable le_rfl (y,t)).hasFDerivAt
    have hJT : HasFDerivAt (fun y : PhysSpace => (y,t))
        (ContinuousLinearMap.inl ℝ PhysSpace (CommonOtherSpace σ)) y := by
      convert (hasFDerivAt_id (𝕜:=ℝ) y).prodMk (hasFDerivAt_const (𝕜:=ℝ) t y) using 1
    exact hh.comp y hJT
  have h2 : HasFDerivAt (fun y => ψ (J y))
      ((fderiv ℝ ψ (J y)).comp (particleProbeInsertion i.1)) y :=
    ((hψ.differentiable le_rfl (J y)).hasFDerivAt).comp y
      (joinMaskProbe_hasFDerivAt σ i z (commonOtherChart σ i t) y)
  have he : (fun y : PhysSpace => F (y,t)) = fun y => ψ (J y) := rfl
  rw [he] at h1
  have heq := h1.unique h2
  have hh := congrArg (fun A : PhysSpace→L[ℝ] E => A u) heq
  exact hh

theorem actualHilbertProbe_coordinate_kinetic (σ : Mask ι) (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (z : AnchorIndex σ→PhysSpace)
    (i : ProbeIndex σ) (y : PhysSpace) (j : Fin 3) :
    ‖fderiv ℝ (actualHilbertProbe σ ψ hψ hc z i) y (physBasis j)‖^2 =
      ∫ t,‖actualParticlePartial ψ i.1 (physBasis j) (joinMaskProbe σ i (z,(y,t)))‖^2
        ∂particleVolume (OtherProbe σ i) := by
  rw [actualHilbertProbe_direction_mass]
  simp_rw [commonProbeJoint_partial σ i ψ z hψ]
  exact (commonOtherChart_volume σ i).integral_comp (commonOtherChart σ i).measurableEmbedding
    (fun t : OtherProbe σ i→PhysSpace => ‖actualParticlePartial ψ i.1 (physBasis j)
      (joinMaskProbe σ i (z,(y,t)))‖^2)

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.joinMaskProbe_hasFDerivAt
#print axioms NeutralFrohlichGram.actualParticlePartial_continuous
#print axioms NeutralFrohlichGram.actualParticlePartial_compact
#print axioms NeutralFrohlichGram.commonProbeJoint_partial
#print axioms NeutralFrohlichGram.actualHilbertProbe_coordinate_kinetic

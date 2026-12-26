import NativeFockR111

/-! Physical frozen Hilbert wavefunction and literal one-particle
density/kinetic expression for application of an ordinary mixed
finite-spin species Lieb--Thirring theorem (not a masked hypothesis). -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]

def ordinaryParticleDensity (u:(κ→PhysSpace)→E)(y:PhysSpace):ℝ :=
  ∑ i:κ,∫ t:({j:κ//j≠i}→PhysSpace),‖u ((splitOne i).symm (y,t))‖^2 ∂particleVolume {j:κ//j≠i}

def frozenFreeWave (σ:Mask ι)(u:(ι→PhysSpace)→E)(z:AnchorIndex σ→PhysSpace)
    (Y:ProbeIndex σ→PhysSpace):E:=u (joinMask σ (z,Y))

theorem frozen_free_wave_C1 (σ:Mask ι)(u:(ι→PhysSpace)→E)(hu:ContDiff ℝ 1 u)(z:AnchorIndex σ→PhysSpace):
    ContDiff ℝ 1 (frozenFreeWave σ u z):=hu.comp (frozen_mask_chart_C1 σ z)

theorem frozen_free_wave_compact (σ:Mask ι)(u:(ι→PhysSpace)→E)(hc:HasCompactSupport u)(z:AnchorIndex σ→PhysSpace):
    HasCompactSupport (frozenFreeWave σ u z):=frozenMaskState_compact σ u z hc

theorem frozen_free_wave_mass (σ:Mask ι)(u:(ι→PhysSpace)→E)(z:AnchorIndex σ→PhysSpace):
    (∫ Y,‖frozenFreeWave σ u z Y‖^2 ∂particleVolume (ProbeIndex σ))=scalarAnchorMass σ u z:=rfl

theorem frozen_free_wave_density (σ:Mask ι)(u:(ι→PhysSpace)→E)(z:AnchorIndex σ→PhysSpace)(y:PhysSpace):
    ordinaryParticleDensity (frozenFreeWave σ u z) y=scalarMaskDensity σ u z y:=rfl

theorem frozen_free_wave_derivative (σ:Mask ι)(u:(ι→PhysSpace)→E)(hu:ContDiff ℝ 1 u)
    (z:AnchorIndex σ→PhysSpace)(i:ProbeIndex σ)(v:PhysSpace)(Y:ProbeIndex σ→PhysSpace):
    actualParticlePartial (frozenFreeWave σ u z) i v Y=
      actualParticlePartial u i.1 v (joinMask σ (z,Y)) := by
  let p:=particleProbeInsertion i v
  let P:=particleProbeInsertion i.1 v
  have hline(t:ℝ):joinMask σ (z,Y+t•p)=joinMask σ (z,Y)+t•P:=by
    funext j
    rw [Pi.add_apply,Pi.smul_apply]
    by_cases h:j∈anchorSet σ
    · have hji:j≠i.1:=fun hh=>i.2 (hh ▸ h)
      rw [joinMask_anchor σ _ ⟨j,h⟩,joinMask_anchor σ _ ⟨j,h⟩]
      simp [P,particleProbeInsertion_apply,hji]
    · let j':ProbeIndex σ:=⟨j,h⟩
      change joinMask σ (z,Y+t•p) j'.1=joinMask σ (z,Y) j'.1+t•P j'.1
      rw [joinMask_probe σ _ j',joinMask_probe σ _ j']
      change Y j'+t•p j'=Y j'+t•P j'.1
      have H:p j'=P j'.1:=by
        unfold p P
        rw [particleProbeInsertion_apply,particleProbeInsertion_apply]
        by_cases hj:j'=i
        · have hjval:j=i.1:=congrArg Subtype.val hj
          simp [hj,hjval]
        · have hji:j'.1≠i.1:=fun h=>hj (Subtype.ext h)
          simp [hj,hji]
      rw [H]
  have hD:HasDerivAt (fun t:ℝ=>Y+t•p) p 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const p).const_add Y
  have hD2:HasDerivAt (fun t:ℝ=>joinMask σ (z,Y)+t•P) P 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const P).const_add (joinMask σ (z,Y))
  have hd1:HasFDerivAt (frozenFreeWave σ u z) (fderiv ℝ (frozenFreeWave σ u z) Y) (Y+(0:ℝ)•p):=by
    simpa using ((frozen_free_wave_C1 σ u hu z).differentiable le_rfl Y).hasFDerivAt
  have hd2:HasFDerivAt u (fderiv ℝ u (joinMask σ (z,Y))) (joinMask σ (z,Y)+(0:ℝ)•P):=by
    simpa using (hu.differentiable le_rfl (joinMask σ (z,Y))).hasFDerivAt
  have h1:=hd1.comp_hasDerivAt 0 hD
  have h2:=hd2.comp_hasDerivAt 0 hD2
  have he:(frozenFreeWave σ u z ∘ fun t:ℝ=>Y+t•p)=(u∘fun t:ℝ=>joinMask σ (z,Y)+t•P):=by
    funext t
    simp [frozenFreeWave,hline]
  rw [he] at h1
  exact h1.deriv.symm.trans h2.deriv

/-- The literal normalized-free-state kinetic is exactly the masked
aggregate kinetic; all rest coordinates have already been reindexed
by measure-preserving physical charts. -/
theorem frozen_free_wave_kinetic_eq (σ:Mask ι)(u:(ι→PhysSpace)→E)(hu:ContDiff ℝ 1 u)
    (hc:HasCompactSupport u)(z:AnchorIndex σ→PhysSpace):
    (∑ i:ProbeIndex σ,actualParticleKinetic (frozenFreeWave σ u z) i)=
      aggregateKinetic (actualHilbertProbe σ u hu hc z) := by
  have hF:=frozen_free_wave_C1 σ u hu z
  have hFc:=frozen_free_wave_compact σ u hc z
  unfold actualParticleKinetic aggregateKinetic aggregateKineticDensity physicalCoordinateKinetic
  have HI(i:ProbeIndex σ)(l:Fin 3):Integrable (fun y=>‖fderiv ℝ (actualHilbertProbe σ u hu hc z i) y (physBasis l)‖^2) volume :=
    (((actualHilbertProbe_contDiff σ u hu hc z i).continuous_fderiv le_rfl).clm_apply continuous_const).norm.pow 2
      |>.integrable_of_hasCompactSupport (((actualHilbertProbe_compact σ u hu hc z i).fderiv_apply ℝ (physBasis l)).norm.comp_left (g:=fun x:ℝ=>x^2) (by norm_num))
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun l _=>HI i l))]
  apply Finset.sum_congr rfl;intro i _
  rw [integral_finset_sum _ (fun l _=>HI i l)]
  apply Finset.sum_congr rfl;intro l _
  simp_rw [actualHilbertProbe_coordinate_kinetic]
  have hInt:=actualParticlePartial_sq_integrable (frozenFreeWave σ u z) hF hFc i (physBasis l)
  have H:=((splitOne_volume i).symm).integrable_comp_of_integrable hInt
  calc
    _ = ∫ p:PhysSpace×(OtherProbe σ i→PhysSpace),‖actualParticlePartial (frozenFreeWave σ u z) i (physBasis l) ((splitOne i).symm p)‖^2 ∂volume.prod (particleVolume (OtherProbe σ i)) :=
      (((splitOne_volume i).symm).integral_comp (splitOne i).symm.measurableEmbedding
        (fun X=>‖actualParticlePartial (frozenFreeWave σ u z) i (physBasis l) X‖^2)).symm
    _ = ∫ y:PhysSpace,∫ t:OtherProbe σ i→PhysSpace,‖actualParticlePartial (frozenFreeWave σ u z) i (physBasis l) ((splitOne i).symm (y,t))‖^2 ∂particleVolume (OtherProbe σ i) :=
      integral_prod _ H
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      apply integral_congr_ae
      apply Eventually.of_forall
      intro t
      change ‖actualParticlePartial (frozenFreeWave σ u z) i (physBasis l) ((splitOne i).symm (y,t))‖^2=‖actualParticlePartial u i.1 (physBasis l) (joinMaskProbe σ i (z,(y,t)))‖^2
      rw [frozen_free_wave_derivative σ u hu z i (physBasis l)]
      rfl

end NeutralFrohlichFock

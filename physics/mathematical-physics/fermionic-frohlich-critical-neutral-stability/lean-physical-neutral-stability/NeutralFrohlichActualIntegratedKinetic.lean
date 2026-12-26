import NeutralFrohlichActualParticleKineticSlice

/-! Integrate the actual Hilbert probe coordinate kinetic energies
over all frozen anchor configurations. No independent identification
with the physical coordinate kinetic or its integrability is needed. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit NeutralFrohlichLT
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem actualParticlePartial_sq_integrable (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (i : ι) (u : PhysSpace) :
    Integrable (fun X=>‖actualParticlePartial ψ i u X‖^2) (particleVolume ι) := by
  rw [particleVolume_eq_volume]
  exact ((actualParticlePartial_continuous ψ i u hψ).norm.pow 2).integrable_of_hasCompactSupport
    ((actualParticlePartial_compact ψ i u hc).norm.comp_left (g:=fun x : ℝ => x^2) (by norm_num))

theorem actualHilbertProbe_direction_kinetic_integrated_anchor (σ : Mask ι) (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (i : ProbeIndex σ) (j : Fin 3) :
    Integrable (fun z => ∫ y,‖fderiv ℝ (actualHilbertProbe σ ψ hψ hc z i) y (physBasis j)‖^2)
      (particleVolume (AnchorIndex σ)) ∧
    (∫ z,∫ y,‖fderiv ℝ (actualHilbertProbe σ ψ hψ hc z i) y (physBasis j)‖^2
      ∂volume ∂particleVolume (AnchorIndex σ)) =
      ∫ X,‖actualParticlePartial ψ i.1 (physBasis j) X‖^2 ∂particleVolume ι := by
  let D := actualParticlePartial ψ i.1 (physBasis j)
  let μA:=particleVolume (AnchorIndex σ)
  let μB:=particleVolume (OtherProbe σ i)
  let g : (AnchorIndex σ→PhysSpace) × (PhysSpace × (OtherProbe σ i→PhysSpace))→ℝ :=
    fun p=>‖D (joinMaskProbe σ i p)‖^2
  have hI := actualParticlePartial_sq_integrable ψ hψ hc i.1 (physBasis j)
  have hg : Integrable g (μA.prod (volume.prod μB)) :=
    (joinMaskProbe_volume σ i).integrable_comp_of_integrable hI
  have hA := hg.integral_prod_left
  have he (z : AnchorIndex σ→PhysSpace) (y : PhysSpace) :
    ‖fderiv ℝ (actualHilbertProbe σ ψ hψ hc z i) y (physBasis j)‖^2 =
      ∫ t,g (z,(y,t)) ∂μB := actualHilbertProbe_coordinate_kinetic σ ψ hψ hc z i y j
  have heA : (fun z => ∫ y,‖fderiv ℝ (actualHilbertProbe σ ψ hψ hc z i) y (physBasis j)‖^2) =ᵐ[μA]
      (fun z=>∫ p, g (z,p) ∂volume.prod μB) := by
    filter_upwards [hg.prod_right_ae] with z hz
    simp_rw [he]
    exact (integral_prod _ hz).symm
  refine ⟨hA.congr heA.symm,?_⟩
  rw [integral_congr_ae heA,←integral_prod _ hg]
  exact (joinMaskProbe_volume σ i).integral_comp (joinMaskProbe σ i).measurableEmbedding (fun X : ι→PhysSpace => ‖D X‖^2)

theorem actualHilbertProbe_aggregate_kinetic_anchor (σ : Mask ι) (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun z=>aggregateKinetic (actualHilbertProbe σ ψ hψ hc z)) (particleVolume (AnchorIndex σ)) ∧
    (∫ z,aggregateKinetic (actualHilbertProbe σ ψ hψ hc z) ∂particleVolume (AnchorIndex σ)) =
      ∑ i : ProbeIndex σ,∑ j : Fin 3,
        ∫ X,‖actualParticlePartial ψ i.1 (physBasis j) X‖^2 ∂particleVolume ι := by
  have he (z : AnchorIndex σ→PhysSpace) :
      aggregateKinetic (actualHilbertProbe σ ψ hψ hc z)=
        ∑ i : ProbeIndex σ,∑ j : Fin 3,∫ y,‖fderiv ℝ (actualHilbertProbe σ ψ hψ hc z i) y (physBasis j)‖^2 := by
    unfold aggregateKinetic aggregateKineticDensity
    rw [integral_finset_sum _ (fun i _ => actual_coordinate_kinetic_integrable _
      (actualHilbertProbe_contDiff σ ψ hψ hc z i) (actualHilbertProbe_compact σ ψ hψ hc z i))]
    apply Finset.sum_congr rfl
    intro i _
    unfold physicalCoordinateKinetic
    rw [integral_finset_sum _]
    intro j _
    exact ((((actualHilbertProbe_contDiff σ ψ hψ hc z i).continuous_fderiv le_rfl).clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport
      (((actualHilbertProbe_compact σ ψ hψ hc z i).fderiv_apply ℝ (physBasis j)).norm.comp_left (g:=fun x:ℝ=>x^2) (by norm_num))
  have hI (i : ProbeIndex σ) (j : Fin 3) := (actualHilbertProbe_direction_kinetic_integrated_anchor σ ψ hψ hc i j).1
  constructor
  · simp_rw [he]
    exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hI i j))
  · simp_rw [he]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hI i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => hI i j)]
    apply Finset.sum_congr rfl
    intro j _
    exact (actualHilbertProbe_direction_kinetic_integrated_anchor σ ψ hψ hc i j).2

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actualParticlePartial_sq_integrable
#print axioms NeutralFrohlichGram.actualHilbertProbe_direction_kinetic_integrated_anchor
#print axioms NeutralFrohlichGram.actualHilbertProbe_aggregate_kinetic_anchor

import NeutralFrohlichActualIntegratedNear

/-! Actual anchor conditional mass is nonnegative, and the physical
anchor penalty times that mass is integrable whenever the stated
original singular state penalty is integrable. -/
noncomputable section
open Set Filter MeasureTheory
namespace NeutralFrohlichGram
open NeutralFrohlichSplit NeutralFrohlichLT
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem scalarAnchorMass_nonneg (σ : Mask ι) (ψ : (ι→PhysSpace)→E) (z : AnchorIndex σ→PhysSpace) :
    0≤scalarAnchorMass σ ψ z :=
  integral_nonneg (fun _=>sq_nonneg _)

theorem actual_anchor_coordinates_ae_injective {n : ℕ} (σ : Mask ι) (e : Fin n ≃ AnchorIndex σ) :
    ∀ᵐ z ∂particleVolume (AnchorIndex σ), Function.Injective (physicalAnchorCoords σ e z) := by
  filter_upwards [particleVolume_collision_free (ι:=AnchorIndex σ)] with z hz
  exact hz.comp e.injective

theorem actual_anchor_weight_mass_integrable {n : ℕ} (σ : Mask ι) (e : Fin n ≃ AnchorIndex σ)
    (ψ : (ι→PhysSpace)→E)
    (hI : Integrable (fun X=>anchorPenalty (reciprocalSquareWeights X) σ*‖ψ X‖^2) (particleVolume ι)) :
    Integrable (fun z=>scalarAnchorMass σ ψ z*allAnchorInversePenalty (physicalAnchorCoords σ e z))
      (particleVolume (AnchorIndex σ)) := by
  let μA := particleVolume (AnchorIndex σ)
  let μB := particleVolume (ProbeIndex σ)
  let f : (AnchorIndex σ→PhysSpace) × (ProbeIndex σ→PhysSpace) → ℝ :=
    fun p=>anchorPenalty (reciprocalSquareWeights (joinMask σ p)) σ*‖ψ (joinMask σ p)‖^2
  let g : (AnchorIndex σ→PhysSpace) × (ProbeIndex σ→PhysSpace) → ℝ :=
    fun p=>allAnchorInversePenalty (physicalAnchorCoords σ e p.1)*‖ψ (joinMask σ p)‖^2
  have he:=joinMask_volume σ
  have hf : Integrable f (μA.prod μB) := he.integrable_comp_of_integrable hI
  have hac : ∀ᵐ p ∂μA.prod μB,Function.Injective (joinMask σ p) :=
    he.quasiMeasurePreserving.ae particleVolume_collision_free
  have hEq : f =ᵐ[μA.prod μB] g := by
    filter_upwards [hac] with p hp
    dsimp [f,g]
    rw [masked_anchorPenalty_eq (joinMask σ p) hp σ e,joined_mask_anchor_geometry σ e p]
  have hg := hf.congr hEq
  apply hg.integral_prod_left.congr
  apply Eventually.of_forall
  intro z
  change (∫ t,allAnchorInversePenalty (physicalAnchorCoords σ e z)*‖ψ (joinMask σ (z,t))‖^2 ∂μB)=
    scalarAnchorMass σ ψ z*allAnchorInversePenalty (physicalAnchorCoords σ e z)
  unfold scalarAnchorMass
  rw [integral_const_mul,mul_comm]

theorem actual_anchor_weight_mass_state {n : ℕ} (σ : Mask ι) (e : Fin n ≃ AnchorIndex σ)
    (ψ : (ι→PhysSpace)→E) (hψ : ContDiff ℝ 1 ψ)
    (hI : Integrable (fun X=>anchorPenalty (reciprocalSquareWeights X) σ*‖ψ X‖^2) (particleVolume ι)) :
    (∫ X,anchorPenalty (reciprocalSquareWeights X) σ ∂stateMeasure (particleVolume ι) ψ) =
      ∫ z,scalarAnchorMass σ ψ z*allAnchorInversePenalty (physicalAnchorCoords σ e z)
        ∂particleVolume (AnchorIndex σ) := by
  have hm : Measurable (stateDensity ψ) := (hψ.continuous.norm.measurable.pow_const 2).subtype_mk
  rw [actual_mask_anchor_state_marginal σ e ψ hm hI]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => mul_comm _ _

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.scalarAnchorMass_nonneg
#print axioms NeutralFrohlichGram.actual_anchor_coordinates_ae_injective
#print axioms NeutralFrohlichGram.actual_anchor_weight_mass_integrable
#print axioms NeutralFrohlichGram.actual_anchor_weight_mass_state

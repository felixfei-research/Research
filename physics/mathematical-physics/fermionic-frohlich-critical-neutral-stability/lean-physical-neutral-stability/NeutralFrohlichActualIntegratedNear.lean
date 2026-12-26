import NeutralFrohlichActualIntegratedKinetic

/-! Actual weighted near-penalty integrability and anchor integration
of the genuine common Hilbert profiles. Physical singular weighted
state integrability is explicitly required (derived separately). -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit NeutralFrohlichLT
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actualProbeWeightedSlice {n : ℕ} (σ : Mask ι) (e : Fin n ≃ AnchorIndex σ)
    (ψ : (ι→PhysSpace)→E) (i : ProbeIndex σ)
    (p : (AnchorIndex σ→PhysSpace) × (PhysSpace × (OtherProbe σ i→PhysSpace))) : ℝ :=
  nearestAnchorWeight (physicalAnchorCoords σ e p.1) p.2.1*‖ψ (joinMaskProbe σ i p)‖^2

theorem actualProbeWeightedSlice_integrable {n : ℕ} (σ : Mask ι) (e : Fin n ≃ AnchorIndex σ)
    (ψ : (ι→PhysSpace)→E) (i : ProbeIndex σ)
    (hI : Integrable (fun X=>(nearestPenalty (reciprocalSquareWeights X) (anchorSet σ) i.1:ℝ)*‖ψ X‖^2)
      (particleVolume ι)) :
    Integrable (actualProbeWeightedSlice σ e ψ i)
      ((particleVolume (AnchorIndex σ)).prod (volume.prod (particleVolume (OtherProbe σ i)))) := by
  let μA:=particleVolume (AnchorIndex σ)
  let μB:=particleVolume (OtherProbe σ i)
  let f : (AnchorIndex σ→PhysSpace) × (PhysSpace × (OtherProbe σ i→PhysSpace)) → ℝ :=
    fun p => (nearestPenalty (reciprocalSquareWeights (joinMaskProbe σ i p)) (anchorSet σ) i.1:ℝ)*
      ‖ψ (joinMaskProbe σ i p)‖^2
  have he := joinMaskProbe_volume σ i
  have hf : Integrable f (μA.prod (volume.prod μB)) := he.integrable_comp_of_integrable hI
  have hac : ∀ᵐ p ∂μA.prod (volume.prod μB),Function.Injective (joinMaskProbe σ i p) :=
    he.quasiMeasurePreserving.ae particleVolume_collision_free
  have hi : σ i.1=false := by
    have hn := i.2
    simp [anchorSet] at hn
    exact hn
  have hEq : f =ᵐ[μA.prod (volume.prod μB)] actualProbeWeightedSlice σ e ψ i := by
    filter_upwards [hac] with p hp
    unfold f actualProbeWeightedSlice
    rw [←masked_probe_nearest_weight (joinMaskProbe σ i p) hp σ e i.1 hi,
      joined_probe_anchor_geometry σ i e p,joinMaskProbe_coord σ i p]
  exact hf.congr hEq

theorem actualProbeWeightedMarginal_anchor_integrable {n : ℕ} (σ : Mask ι) (e : Fin n ≃ AnchorIndex σ)
    (ψ : (ι→PhysSpace)→E) (i : ProbeIndex σ)
    (hI : Integrable (fun X=>(nearestPenalty (reciprocalSquareWeights X) (anchorSet σ) i.1:ℝ)*‖ψ X‖^2)
      (particleVolume ι)) :
    Integrable (fun z => ∫ y,nearestAnchorWeight (physicalAnchorCoords σ e z) y *
      scalarProbeMarginal σ i ψ z y) (particleVolume (AnchorIndex σ)) := by
  have hg:=actualProbeWeightedSlice_integrable σ e ψ i hI
  have hG:=hg.integral_prod_left
  apply hG.congr
  filter_upwards [hg.prod_right_ae] with z hz
  rw [integral_prod _ hz]
  simp_rw [actualProbeWeightedSlice,integral_const_mul]
  rfl

theorem actualHilbertProbe_nearest_state {n : ℕ} (σ : Mask ι) (e : Fin n ≃ AnchorIndex σ)
    (ψ : (ι→PhysSpace)→E) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hI : ∀ i : ProbeIndex σ, Integrable (fun X =>
      (nearestPenalty (reciprocalSquareWeights X) (anchorSet σ) i.1:ℝ)*‖ψ X‖^2)
      (particleVolume ι)) :
    Integrable (fun z=>aggregateNearest (physicalAnchorCoords σ e z) (actualHilbertProbe σ ψ hψ hc z))
      (particleVolume (AnchorIndex σ)) ∧
    (∫ X,probePenalty (reciprocalSquareWeights X) σ ∂stateMeasure (particleVolume ι) ψ) =
      ∫ z,aggregateNearest (physicalAnchorCoords σ e z) (actualHilbertProbe σ ψ hψ hc z)
          ∂particleVolume (AnchorIndex σ) := by
  have hm : Measurable (stateDensity ψ) := (hψ.continuous.norm.measurable.pow_const 2).subtype_mk
  have hTerm (i : ProbeIndex σ) := actualProbeWeightedMarginal_anchor_integrable σ e ψ i (hI i)
  have he (z : AnchorIndex σ→PhysSpace) :
      aggregateNearest (physicalAnchorCoords σ e z) (actualHilbertProbe σ ψ hψ hc z)=
      ∑ i : ProbeIndex σ,∫ y,nearestAnchorWeight (physicalAnchorCoords σ e z) y*scalarProbeMarginal σ i ψ z y := by
    unfold aggregateNearest
    simp_rw [actualHilbertProbe_aggregate_mass,scalarMaskDensity,Finset.mul_sum]
    rw [integral_finset_sum _]
    intro i _
    have hu:=actualHilbertProbe_contDiff σ ψ hψ hc z i
    have hcu:=actualHilbertProbe_compact σ ψ hψ hc z i
    simp_rw [←actualHilbertProbe_mass σ ψ hψ hc z i]
    unfold nearestAnchorWeight
    simp_rw [Finset.sum_mul]
    apply integrable_finset_sum
    intro j _
    have hg := (actual_oneCenterHardy_four (physicalAnchorCoords σ e z j)
      (actualHilbertProbe σ ψ hψ hc z i) hu hcu).1
    have h := hg.indicator (actual_voronoi_measurable (physicalAnchorCoords σ e z) j)
    apply h.congr
    apply Filter.Eventually.of_forall
    intro y
    by_cases hy : y∈actualVoronoi (physicalAnchorCoords σ e z) j <;>
      simp [physicalMassDensity,hy]
  constructor
  · simp_rw [he]
    exact integrable_finset_sum _ (fun i _=>hTerm i)
  · rw [actual_total_probe_state_marginal σ e ψ hm hI]
    simp_rw [he]
    rw [integral_finset_sum _ (fun i _=>hTerm i)]

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actualProbeWeightedSlice_integrable
#print axioms NeutralFrohlichGram.actualProbeWeightedMarginal_anchor_integrable
#print axioms NeutralFrohlichGram.actualHilbertProbe_nearest_state

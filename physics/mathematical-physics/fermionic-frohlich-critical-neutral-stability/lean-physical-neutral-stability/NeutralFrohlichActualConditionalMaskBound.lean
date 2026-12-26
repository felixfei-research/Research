import NeutralFrohlichActualIntegratedAnchor

/-! Actual integrated mask Hardy estimate from literal smooth physical
N-body slices. The aggregate fixed-spin normalized kinetic LT remains
an explicit hypothesis, as do singular weighted state integrability
until the separate pair-Hardy realization. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit NeutralFrohlichLT
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actualParticleKinetic (ψ : (ι→PhysSpace)→E) (i : ι) : ℝ :=
  ∑ j : Fin 3,∫ X,‖actualParticlePartial ψ i (physBasis j) X‖^2 ∂particleVolume ι

theorem actual_particle_probe_kinetic_eq (σ : Mask ι) (ψ : (ι→PhysSpace)→E) :
    probeKinetic (actualParticleKinetic ψ) σ =
      ∑ i : ProbeIndex σ,actualParticleKinetic ψ i.1 := by
  classical
  unfold probeKinetic
  rw [← Finset.sum_subtype (s:=Finset.univ.filter (fun i : ι=> i∉anchorSet σ))
    (p:=fun i=>i∉anchorSet σ) (by simp) (actualParticleKinetic ψ),Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : σ i=false <;> simp [bitIndicator,anchorSet,h]

theorem actual_physical_mask_bound {n : ℕ} (σ : Mask ι) (e : Fin n ≃ AnchorIndex σ)
    (ψ : (ι→PhysSpace)→E) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (K q b : ℝ) (hK : 0<K) (hq : 0<q) (hb : 0≤b) (hbSmall : b≤1/64)
    (hI : ∀ i : ProbeIndex σ, Integrable (fun X =>
      (nearestPenalty (reciprocalSquareWeights X) (anchorSet σ) i.1:ℝ)*‖ψ X‖^2) (particleVolume ι))
    (hA : Integrable (fun X=>anchorPenalty (reciprocalSquareWeights X) σ*‖ψ X‖^2) (particleVolume ι))
    (hLT : ∀ᵐ z ∂particleVolume (AnchorIndex σ), 0<scalarAnchorMass σ ψ z →
      (K/q^(2/3:ℝ))*(∫ y,aggregateMass (normalizedAggregate (scalarAnchorMass σ ψ z)
        (actualHilbertProbe σ ψ hψ hc z)) y^(5/3:ℝ))≤
      aggregateKinetic (normalizedAggregate (scalarAnchorMass σ ψ z) (actualHilbertProbe σ ψ hψ hc z))) :
    b*(∫ X,probePenalty (reciprocalSquareWeights X) σ ∂stateMeasure (particleVolume ι) ψ)-
      (conditionalCapConstant K 516*physicalCapConstant)*q*b^(5/2:ℝ)*
      (∫ X,anchorPenalty (reciprocalSquareWeights X) σ ∂stateMeasure (particleVolume ι) ψ)
      ≤ probeKinetic (actualParticleKinetic ψ) σ := by
  let ν := particleVolume (AnchorIndex σ)
  let C := (conditionalCapConstant K 516*physicalCapConstant)*q*b^(5/2:ℝ)
  let m := scalarAnchorMass σ ψ
  let a := physicalAnchorCoords σ e
  let u := actualHilbertProbe σ ψ hψ hc
  have hNear := actualHilbertProbe_nearest_state σ e ψ hψ hc hI
  have hAnchor := actual_anchor_weight_mass_state σ e ψ hψ hA
  have hAi := actual_anchor_weight_mass_integrable σ e ψ hA
  have hT := actualHilbertProbe_aggregate_kinetic_anchor σ ψ hψ hc
  have hpt : ∀ᵐ z ∂ν, b*aggregateNearest (a z) (u z)-C*(m z*allAnchorInversePenalty (a z))≤aggregateKinetic (u z) := by
    filter_upwards [actual_anchor_coordinates_ae_injective σ e,hLT] with z hz hL
    have hbound := raw_aggregate_probe_bound (a z) hz (u z)
      (actualHilbertProbe_contDiff σ ψ hψ hc z) (actualHilbertProbe_compact σ ψ hψ hc z)
      (m z) (Fintype.card (ProbeIndex σ):ℝ) K q b
      (scalarAnchorMass_nonneg σ ψ z) ((actualHilbertProbe_total_mass σ ψ hψ hc z).trans (mul_comm _ _))
      hK hq hb hbSmall hL
    change _ ≤ _
    convert hbound using 1 <;> unfold C <;> ring
  have hR : b*(∫ z,aggregateNearest (a z) (u z) ∂ν)-
      C*(∫ z,m z*allAnchorInversePenalty (a z) ∂ν)≤∫ z,aggregateKinetic (u z) ∂ν := by
    rw [←integral_const_mul,←integral_const_mul,
      ←integral_sub (hNear.1.const_mul b) (hAi.const_mul C)]
    exact integral_mono_ae ((hNear.1.const_mul b).sub (hAi.const_mul C)) hT.1 hpt
  rw [actual_particle_probe_kinetic_eq]
  unfold actualParticleKinetic
  dsimp only [ν,C,m,a,u] at hR
  rw [←hNear.2,←hAnchor,hT.2] at hR
  exact hR

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_particle_probe_kinetic_eq
#print axioms NeutralFrohlichGram.actual_physical_mask_bound

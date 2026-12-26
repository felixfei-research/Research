import NeutralFrohlichActualConditionalMaskBound

/-! Actual spin Hardy conclusion for the literal physical smooth compact
N-body state and all particle masks. The only analytic conditional
estimate left in this step is the usual normalized fixed-spin LT
for the actual Hilbert slices. The mask marginal equalities have all
been proved. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit NeutralFrohlichLT
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem actualStateDensity_meas (ψ : (ι→PhysSpace)→E) (hψ : ContDiff ℝ 1 ψ) :
    Measurable (stateDensity ψ) :=
  (hψ.continuous.norm.measurable.pow_const 2).subtype_mk

theorem actual_physical_probe_state_integrable (σ : Mask ι) (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ)
    (hI : ∀ i : ProbeIndex σ, Integrable (fun X =>
      (nearestPenalty (reciprocalSquareWeights X) (anchorSet σ) i.1:ℝ)*‖ψ X‖^2) (particleVolume ι)) :
    Integrable (fun X=>probePenalty (reciprocalSquareWeights X) σ)
      (stateMeasure (particleVolume ι) ψ) := by
  apply stateMeasure_integrable _ _ (actualStateDensity_meas ψ hψ)
  simp_rw [probePenalty_eq_subtype_sum,Finset.sum_mul]
  exact integrable_finset_sum _ fun i _ => hI i

theorem actual_physical_all_spin_nearest_hardy (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (K q : ℝ) (hK : 0<K) (hq : 0<q)
    (hI : ∀ σ : Mask ι, ∀ i : ProbeIndex σ, Integrable (fun X =>
      (nearestPenalty (reciprocalSquareWeights X) (anchorSet σ) i.1:ℝ)*‖ψ X‖^2) (particleVolume ι))
    (hA : ∀ σ : Mask ι, Integrable (fun X=>anchorPenalty (reciprocalSquareWeights X) σ*‖ψ X‖^2) (particleVolume ι))
    (hFull : Integrable (fun X=>totalPenalty (reciprocalSquareWeights X)*‖ψ X‖^2) (particleVolume ι))
    (hLT : ∀ σ : Mask ι, ∀ᵐ z ∂particleVolume (AnchorIndex σ), 0<scalarAnchorMass σ ψ z →
      (K/q^(2/3:ℝ))*(∫ y,aggregateMass (normalizedAggregate (scalarAnchorMass σ ψ z)
        (actualHilbertProbe σ ψ hψ hc z)) y^(5/3:ℝ))≤
      aggregateKinetic (normalizedAggregate (scalarAnchorMass σ ψ z) (actualHilbertProbe σ ψ hψ hc z))) :
    hardyConstant (conditionalCapConstant K 516*physicalCapConstant) q (1/64)*
      (∫ X,totalPenalty (reciprocalSquareWeights X) ∂stateMeasure (particleVolume ι) ψ) ≤
      ∑ i,actualParticleKinetic ψ i := by
  let P := stateMeasure (particleVolume ι) ψ
  have hm := actualStateDensity_meas ψ hψ
  apply integrated_all_spin_nearest_neighbor_hardy P (fun X => reciprocalSquareWeights X)
    (actualParticleKinetic ψ) _ q (1/64) (actual_aggregate_spin_constant_nonneg K hK) hq.le (by norm_num)
    (fun σ=>actual_physical_probe_state_integrable σ ψ hψ (hI σ))
    (fun σ=>stateMeasure_integrable _ _ hm _ (hA σ))
    (stateMeasure_integrable _ _ hm _ hFull)
  intro b hb hbSmall σ
  exact actual_physical_mask_bound σ (Fintype.equivFin (AnchorIndex σ)).symm ψ hψ hc
    K q b hK hq hb.le hbSmall (hI σ) (hA σ) (hLT σ)

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actualStateDensity_meas
#print axioms NeutralFrohlichGram.actual_physical_probe_state_integrable
#print axioms NeutralFrohlichGram.actual_physical_all_spin_nearest_hardy

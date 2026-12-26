import NeutralFrohlichActualParticlePairIntegrability

/-! Remove all singular weighted integrability premises from the
actual physical all-spin nearest-neighbour Hardy theorem. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators NNReal
namespace NeutralFrohlichGram
open NeutralFrohlichSplit NeutralFrohlichLT
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem finite_inverse_square_sup_measurable (i : ι) (S : Finset ι) :
    Measurable (fun X : ι→PhysSpace => (↑(S.sup (reciprocalSquareWeights X i) : ℝ≥0) : ℝ)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    simp_rw [Finset.sup_insert]
    exact (by
      change Measurable (fun X : ι→PhysSpace => max ((dist (X i) (X j))⁻¹^2) (↑(S.sup (reciprocalSquareWeights X i) : ℝ≥0) : ℝ))
      exact (by fun_prop : Measurable (fun X : ι→PhysSpace=>(dist (X i) (X j))⁻¹^2)).max ih)

theorem actual_nearest_weight_integrable (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (i : ι) (S : Finset ι) :
    Integrable (fun X => (nearestPenalty (reciprocalSquareWeights X) S i:ℝ)*‖ψ X‖^2)
      (particleVolume ι) := by
  let g : (ι→PhysSpace)→ℝ := fun X=>∑ j ∈ S.erase i,(dist (X i) (X j))⁻¹^2*‖ψ X‖^2
  have hg : Integrable g (particleVolume ι) :=
    integrable_finset_sum _ (fun j _=>actual_particle_pair_integrable ψ hψ hc i j)
  apply hg.mono'
  · exact ((finite_inverse_square_sup_measurable i (S.erase i)).mul
      (hψ.continuous.norm.pow 2).measurable).aestronglyMeasurable
  · apply Eventually.of_forall
    intro X
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    unfold g
    rw [←Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    change (↑((S.erase i).sup (reciprocalSquareWeights X i) : ℝ≥0) : ℝ) ≤ _
    have hh : (S.erase i).sup (reciprocalSquareWeights X i) ≤
        ∑ j ∈ S.erase i,reciprocalSquareWeights X i j := by
      apply Finset.sup_le
      intro j hj
      exact Finset.single_le_sum (f:=reciprocalSquareWeights X i) (fun k hk=>zero_le _) hj
    have hr := NNReal.coe_le_coe.mpr hh
    rw [NNReal.coe_sum] at hr
    exact hr

theorem actual_anchor_weight_integrable (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (σ : Mask ι) :
    Integrable (fun X=>anchorPenalty (reciprocalSquareWeights X) σ*‖ψ X‖^2) (particleVolume ι) := by
  unfold anchorPenalty
  simp_rw [Finset.sum_mul]
  apply integrable_finset_sum
  intro i _
  by_cases hi:σ i=true
  · simpa only [anchorContribution,if_pos hi] using actual_nearest_weight_integrable ψ hψ hc i (anchorSet σ)
  · simp [anchorContribution,hi]

theorem actual_full_weight_integrable (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun X=>totalPenalty (reciprocalSquareWeights X)*‖ψ X‖^2) (particleVolume ι) := by
  unfold totalPenalty fullPenalty
  simp_rw [Finset.sum_mul]
  exact integrable_finset_sum _ (fun i _=>actual_nearest_weight_integrable ψ hψ hc i Finset.univ)

theorem actual_physical_all_spin_nearest_hardy_from_LT (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (K q : ℝ) (hK : 0<K) (hq : 0<q)
    (hLT : ∀ σ : Mask ι, ∀ᵐ z ∂particleVolume (AnchorIndex σ), 0<scalarAnchorMass σ ψ z →
      (K/q^(2/3:ℝ))*(∫ y,aggregateMass (normalizedAggregate (scalarAnchorMass σ ψ z)
        (actualHilbertProbe σ ψ hψ hc z)) y^(5/3:ℝ))≤
      aggregateKinetic (normalizedAggregate (scalarAnchorMass σ ψ z) (actualHilbertProbe σ ψ hψ hc z))) :
    hardyConstant (conditionalCapConstant K 516*physicalCapConstant) q (1/64)*
      (∫ X,totalPenalty (reciprocalSquareWeights X) ∂stateMeasure (particleVolume ι) ψ) ≤
      ∑ i,actualParticleKinetic ψ i :=
  actual_physical_all_spin_nearest_hardy ψ hψ hc K q hK hq
    (fun σ i=>actual_nearest_weight_integrable ψ hψ hc i.1 (anchorSet σ))
    (actual_anchor_weight_integrable ψ hψ hc) (actual_full_weight_integrable ψ hψ hc) hLT
end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.finite_inverse_square_sup_measurable
#print axioms NeutralFrohlichGram.actual_nearest_weight_integrable
#print axioms NeutralFrohlichGram.actual_anchor_weight_integrable
#print axioms NeutralFrohlichGram.actual_full_weight_integrable
#print axioms NeutralFrohlichGram.actual_physical_all_spin_nearest_hardy_from_LT

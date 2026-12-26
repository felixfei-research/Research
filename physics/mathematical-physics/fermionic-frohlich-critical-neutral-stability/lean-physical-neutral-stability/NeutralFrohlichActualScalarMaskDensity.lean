import NeutralFrohlichActualFiniteMaskMarginals

/-! Actual full mask sums and normalization of the scalar marginal
density under the finite particle charts. In particular the raw total
probe mass equals the number of probe labels times the one frozen
anchor mass, rather than an assumed normalization identity. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]

def scalarProbeMarginal (σ : Mask ι) (i : ProbeIndex σ)
    (ψ : (ι→PhysSpace)→E) (z : AnchorIndex σ→PhysSpace) (y : PhysSpace) : ℝ :=
  ∫ t,‖ψ (joinMaskProbe σ i (z,(y,t)))‖^2 ∂particleVolume {j : ProbeIndex σ // j≠i}

def scalarAnchorMass (σ : Mask ι) (ψ : (ι→PhysSpace)→E)
    (z : AnchorIndex σ→PhysSpace) : ℝ :=
  ∫ t,‖ψ (joinMask σ (z,t))‖^2 ∂particleVolume (ProbeIndex σ)

def scalarMaskDensity (σ : Mask ι) (ψ : (ι→PhysSpace)→E)
    (z : AnchorIndex σ→PhysSpace) (y : PhysSpace) : ℝ :=
  ∑ i : ProbeIndex σ,scalarProbeMarginal σ i ψ z y

theorem probe_individual_mass (σ : Mask ι) (i : ProbeIndex σ)
    (ψ : (ι→PhysSpace)→E) (z : AnchorIndex σ→PhysSpace)
    (hI : Integrable (fun t => ‖ψ (joinMask σ (z,t))‖^2) (particleVolume (ProbeIndex σ))) :
    Integrable (scalarProbeMarginal σ i ψ z) volume ∧
    (∫ y,scalarProbeMarginal σ i ψ z y) = scalarAnchorMass σ ψ z := by
  let e := (splitOne i).symm
  have he := (splitOne_volume i).symm _
  have h := he.integrable_comp_of_integrable hI
  change Integrable (fun p : PhysSpace × ({j : ProbeIndex σ // j≠i}→PhysSpace) =>
    ‖ψ (joinMaskProbe σ i (z,p))‖^2)
    (volume.prod (particleVolume {j : ProbeIndex σ // j≠i})) at h
  refine ⟨h.integral_prod_left,?_⟩
  unfold scalarProbeMarginal scalarAnchorMass
  rw [←integral_prod _ h,←he.integral_comp e.measurableEmbedding]
  rfl

theorem probe_total_mass (σ : Mask ι) (ψ : (ι→PhysSpace)→E)
    (z : AnchorIndex σ→PhysSpace)
    (hI : Integrable (fun t => ‖ψ (joinMask σ (z,t))‖^2) (particleVolume (ProbeIndex σ))) :
    (∫ y,scalarMaskDensity σ ψ z y) =
      (Fintype.card (ProbeIndex σ):ℝ)*scalarAnchorMass σ ψ z := by
  unfold scalarMaskDensity
  rw [integral_finset_sum _ (fun i _ => (probe_individual_mass σ i ψ z hI).1)]
  simp_rw [(probe_individual_mass σ _ ψ z hI).2]
  simp

theorem probePenalty_eq_subtype_sum (σ : Mask ι) (X : ι→PhysSpace) :
    probePenalty (reciprocalSquareWeights X) σ =
      ∑ i : ProbeIndex σ,(nearestPenalty (reciprocalSquareWeights X) (anchorSet σ) i.1:ℝ) := by
  classical
  unfold probePenalty probeContribution
  rw [← Finset.sum_subtype (s := Finset.univ.filter (fun i : ι => i∉anchorSet σ))
    (p := fun i => i∉anchorSet σ) (by simp) (fun i => (nearestPenalty
      (reciprocalSquareWeights X) (anchorSet σ) i:ℝ)),Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : σ i=false
  · simp [hi,anchorSet]
  · have hh : σ i=true := by cases h : σ i <;> simp_all
    simp [hi,hh,anchorSet]

theorem actual_total_probe_state_marginal {n : ℕ} (σ : Mask ι)
    (e : Fin n ≃ AnchorIndex σ) (ψ : (ι→PhysSpace)→E) (hm : Measurable (stateDensity ψ))
    (hI : ∀ i : ProbeIndex σ, Integrable (fun X =>
      (nearestPenalty (reciprocalSquareWeights X) (anchorSet σ) i.1:ℝ) * ‖ψ X‖^2)
      (particleVolume ι)) :
    (∫ X,probePenalty (reciprocalSquareWeights X) σ ∂stateMeasure (particleVolume ι) ψ) =
      ∑ i : ProbeIndex σ, ∫ z,∫ y : PhysSpace,
        nearestAnchorWeight (physicalAnchorCoords σ e z) y*scalarProbeMarginal σ i ψ z y
          ∂volume ∂particleVolume (AnchorIndex σ) := by
  simp_rw [probePenalty_eq_subtype_sum]
  rw [integral_finset_sum _ (fun i _ => stateMeasure_integrable _ ψ hm _ (hI i))]
  apply Finset.sum_congr rfl
  intro i _
  exact actual_single_probe_state_marginal σ i e ψ hm (hI i)

theorem actual_particle_coordinate_kinetic_marginal (σ : Mask ι) (i : ProbeIndex σ)
    (D : (ι→PhysSpace)→E) (hI : Integrable (fun X => ‖D X‖^2) (particleVolume ι)) :
    (∫ X,‖D X‖^2 ∂particleVolume ι) =
      ∫ z,∫ y : PhysSpace,∫ t,‖D (joinMaskProbe σ i (z,(y,t)))‖^2
        ∂particleVolume {j : ProbeIndex σ // j≠i} ∂volume ∂particleVolume (AnchorIndex σ) :=
  physical_kinetic_state_marginal _ _ _ (joinMaskProbe σ i) (joinMaskProbe_volume σ i) D hI
end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.probe_individual_mass
#print axioms NeutralFrohlichGram.probe_total_mass
#print axioms NeutralFrohlichGram.probePenalty_eq_subtype_sum
#print axioms NeutralFrohlichGram.actual_total_probe_state_marginal
#print axioms NeutralFrohlichGram.actual_particle_coordinate_kinetic_marginal


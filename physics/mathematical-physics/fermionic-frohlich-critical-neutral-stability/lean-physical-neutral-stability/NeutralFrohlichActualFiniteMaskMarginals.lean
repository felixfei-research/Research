import NeutralFrohlichActualParticleProductChart

/-! Construct the actual finite-particle scalar near, anchor and
kinetic marginals with no chart or collision-free premise. The full
state is measured with its literal squared norm against product
Lebesgue measure. Hilbert realization of the conditional profile and
its derivative remains separate. -/
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]

omit [Fintype ι] in
theorem splitOne_other (i : ι) (x : ι→PhysSpace) (j : {j : ι // j≠i}) :
    (splitOne i x).2 j = x j.1 := rfl

theorem particleVolume_ae_ne (i j : ι) (hij : i≠j) :
    ∀ᵐ x ∂particleVolume ι, x i ≠ x j := by
  let k : {k : ι // k≠i} := ⟨j,hij.symm⟩
  have hmeas : MeasurableSet {z : PhysSpace × ({k : ι // k≠i}→PhysSpace) | z.1 ≠ z.2 k} := by
    have hA : Measurable (fun z : PhysSpace × ({k : ι // k≠i}→PhysSpace) => z.1) := measurable_fst
    have hB : Measurable (fun z : PhysSpace × ({k : ι // k≠i}→PhysSpace) => z.2 k) :=
      (measurable_pi_apply k).comp measurable_snd
    exact (measurableSet_eq_fun hA hB).compl
  have h : ∀ᵐ z ∂(volume : Measure PhysSpace).prod (particleVolume {k : ι // k≠i}), z.1 ≠ z.2 k := by
    rw [Measure.ae_prod_iff_ae_ae hmeas]
    exact Eventually.of_forall fun y =>
      (Measure.ae_eval_ne (fun _ => (volume : Measure PhysSpace)) k y).mono fun _ hy => hy.symm
  have hh := (splitOne_volume i).quasiMeasurePreserving.ae h
  filter_upwards [hh] with x hx
  exact hx

theorem particleVolume_collision_free :
    ∀ᵐ x : ι→PhysSpace ∂particleVolume ι, Function.Injective x := by
  have h : ∀ᵐ x ∂particleVolume ι, ∀ i j : ι, i≠j → x i≠x j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases h : i=j
    · exact Eventually.of_forall fun _ hn => False.elim (hn h)
    · exact (particleVolume_ae_ne i j h).mono fun _ hn _ => hn
  exact h.mono fun x hx i j he => Classical.byContradiction fun hn => hx i j hn he

def physicalAnchorCoords {n : ℕ} (σ : Mask ι) (e : Fin n ≃ AnchorIndex σ)
    (z : AnchorIndex σ→PhysSpace) : Fin n→PhysSpace :=
  fun k => z (e k)

theorem joined_mask_anchor_geometry {n : ℕ} (σ : Mask ι)
    (e : Fin n ≃ AnchorIndex σ)
    (z : (AnchorIndex σ→PhysSpace) × (ProbeIndex σ→PhysSpace)) :
    maskedAnchorPositions (joinMask σ z) σ e = physicalAnchorCoords σ e z.1 := by
  funext k
  exact joinMask_anchor σ z (e k)

theorem joined_probe_anchor_geometry {n : ℕ} (σ : Mask ι) (i : ProbeIndex σ)
    (e : Fin n ≃ AnchorIndex σ)
    (z : (AnchorIndex σ→PhysSpace) × (PhysSpace × ({j : ProbeIndex σ // j≠i}→PhysSpace))) :
    maskedAnchorPositions (joinMaskProbe σ i z) σ e = physicalAnchorCoords σ e z.1 := by
  funext k
  exact joinMaskProbe_anchor σ i z (e k)

theorem actual_mask_anchor_state_marginal {n : ℕ} (σ : Mask ι) (e : Fin n ≃ AnchorIndex σ)
    (ψ : (ι→PhysSpace)→E) (hm : Measurable (stateDensity ψ))
    (hI : Integrable (fun X => anchorPenalty (reciprocalSquareWeights X) σ * ‖ψ X‖^2)
      (particleVolume ι)) :
    (∫ X,anchorPenalty (reciprocalSquareWeights X) σ ∂stateMeasure (particleVolume ι) ψ) =
      ∫ z,allAnchorInversePenalty (physicalAnchorCoords σ e z)*
        (∫ t,‖ψ (joinMask σ (z,t))‖^2 ∂particleVolume (ProbeIndex σ))
        ∂particleVolume (AnchorIndex σ) := by
  let μA := particleVolume (AnchorIndex σ)
  let μB := particleVolume (ProbeIndex σ)
  let f : (AnchorIndex σ→PhysSpace) × (ProbeIndex σ→PhysSpace) → ℝ :=
    fun p => anchorPenalty (reciprocalSquareWeights (joinMask σ p)) σ * ‖ψ (joinMask σ p)‖^2
  let g : (AnchorIndex σ→PhysSpace) × (ProbeIndex σ→PhysSpace) → ℝ :=
    fun p => allAnchorInversePenalty (physicalAnchorCoords σ e p.1) * ‖ψ (joinMask σ p)‖^2
  have he := joinMask_volume σ
  have hf : Integrable f (μA.prod μB) := he.integrable_comp_of_integrable hI
  have hac : ∀ᵐ p ∂μA.prod μB,Function.Injective (joinMask σ p) :=
    he.quasiMeasurePreserving.ae particleVolume_collision_free
  have hEq : f =ᵐ[μA.prod μB] g := by
    filter_upwards [hac] with p hp
    dsimp [f,g]
    rw [masked_anchorPenalty_eq (joinMask σ p) hp σ e,joined_mask_anchor_geometry σ e p]
  have hg : Integrable g (μA.prod μB) := hf.congr hEq
  rw [stateMeasure_integral _ ψ hm _,←he.integral_comp (joinMask σ).measurableEmbedding]
  change (∫ p,f p ∂μA.prod μB)=_
  rw [integral_congr_ae hEq,integral_prod _ hg]
  simp_rw [g,integral_const_mul]
  rfl

theorem actual_single_probe_state_marginal {n : ℕ} (σ : Mask ι) (i : ProbeIndex σ)
    (e : Fin n ≃ AnchorIndex σ) (ψ : (ι→PhysSpace)→E) (hm : Measurable (stateDensity ψ))
    (hI : Integrable (fun X => (nearestPenalty (reciprocalSquareWeights X) (anchorSet σ) i.1:ℝ) *
      ‖ψ X‖^2) (particleVolume ι)) :
    (∫ X,(nearestPenalty (reciprocalSquareWeights X) (anchorSet σ) i.1:ℝ)
      ∂stateMeasure (particleVolume ι) ψ) =
      ∫ z,∫ y : PhysSpace,nearestAnchorWeight (physicalAnchorCoords σ e z) y*
        (∫ t,‖ψ (joinMaskProbe σ i (z,(y,t)))‖^2
          ∂particleVolume {j : ProbeIndex σ // j≠i}) ∂volume ∂particleVolume (AnchorIndex σ) := by
  let μA := particleVolume (AnchorIndex σ)
  let μB := particleVolume {j : ProbeIndex σ // j≠i}
  let f : (AnchorIndex σ→PhysSpace) × (PhysSpace × ({j : ProbeIndex σ // j≠i}→PhysSpace)) → ℝ :=
    fun p => (nearestPenalty (reciprocalSquareWeights (joinMaskProbe σ i p)) (anchorSet σ) i.1:ℝ)*
      ‖ψ (joinMaskProbe σ i p)‖^2
  let g : (AnchorIndex σ→PhysSpace) × (PhysSpace × ({j : ProbeIndex σ // j≠i}→PhysSpace)) → ℝ :=
    fun p => nearestAnchorWeight (physicalAnchorCoords σ e p.1) p.2.1*‖ψ (joinMaskProbe σ i p)‖^2
  have he := joinMaskProbe_volume σ i
  have hf : Integrable f (μA.prod (volume.prod μB)) := he.integrable_comp_of_integrable hI
  have hac : ∀ᵐ p ∂μA.prod (volume.prod μB),Function.Injective (joinMaskProbe σ i p) :=
    he.quasiMeasurePreserving.ae particleVolume_collision_free
  have hi : σ i.1=false := by
    have hn := i.2
    simp [anchorSet] at hn
    exact hn
  have hEq : f =ᵐ[μA.prod (volume.prod μB)] g := by
    filter_upwards [hac] with p hp
    dsimp [f,g]
    rw [←masked_probe_nearest_weight (joinMaskProbe σ i p) hp σ e i.1 hi,
      joined_probe_anchor_geometry σ i e p,joinMaskProbe_coord σ i p]
  have hg : Integrable g (μA.prod (volume.prod μB)) := hf.congr hEq
  rw [stateMeasure_integral _ ψ hm _,←he.integral_comp (joinMaskProbe σ i).measurableEmbedding]
  change (∫ p,f p ∂μA.prod (volume.prod μB))=_
  rw [integral_congr_ae hEq]
  exact physical_weighted_marginal_fubini μA μB
    (fun z y t => ‖ψ (joinMaskProbe σ i (z,(y,t)))‖^2)
    (fun z y => nearestAnchorWeight (physicalAnchorCoords σ e z) y) hg

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.particleVolume_collision_free
#print axioms NeutralFrohlichGram.joined_mask_anchor_geometry
#print axioms NeutralFrohlichGram.joined_probe_anchor_geometry
#print axioms NeutralFrohlichGram.actual_mask_anchor_state_marginal
#print axioms NeutralFrohlichGram.actual_single_probe_state_marginal


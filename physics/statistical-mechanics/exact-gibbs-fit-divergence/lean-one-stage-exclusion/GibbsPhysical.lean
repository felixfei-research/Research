import GibbsAbsOrbit
open scoped BigOperators ENNReal
open Filter Set MeasureTheory
namespace GibbsFit.Binary

noncomputable def periodicLaw {N : ℕ} [NeZero N] (u : Fin N → Bool) : Measure Configuration :=
  ((N:ℝ≥0∞)⁻¹) • (Measure.count : Measure (Fin N)).map (cyclicEmbedding u)

noncomputable instance {N : ℕ} [NeZero N] (u : Fin N → Bool) : IsProbabilityMeasure (periodicLaw u) := by
  constructor
  simp only [periodicLaw,Measure.smul_apply,smul_eq_mul]
  rw [Measure.map_apply (cyclicEmbedding_measurable u) MeasurableSet.univ,preimage_univ,Measure.count_univ]
  have hN : (N:ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne N
  simpa [ENat.card_eq_coe_fintype_card,ENNReal.inv_mul_cancel hN (ENNReal.natCast_ne_top _)]

theorem shift_cyclicEmbedding {N : ℕ} [NeZero N] (u : Fin N → Bool) (i : Fin N) :
    shift (cyclicEmbedding u i) = cyclicEmbedding u (i+1) := by
  funext j
  simp only [shift,cyclicEmbedding,Int.cast_add,Int.cast_one,map_add,map_one]
  congr 1
  abel

theorem periodicLaw_stationary {N : ℕ} [NeZero N] (u : Fin N → Bool) :
    MeasurePreserving shift (periodicLaw u) (periodicLaw u) := by
  have hm : Measurable shift := measurable_pi_iff.mpr fun i => measurable_pi_apply (i+1)
  have he : Measurable (fun i : Fin N => i+1) := Measurable.of_discrete
  have hmap : (Measure.count : Measure (Fin N)).map (fun i => i+1) = Measure.count := by
    ext a ha
    rw [Measure.map_apply he ha, Measure.count_apply (he ha),Measure.count_apply ha]
    rw [Set.encard_preimage_of_bijective (show Function.Bijective (fun i : Fin N => i+1) from
      (Equiv.addRight (1:Fin N)).bijective)]
  refine ⟨hm,?_⟩
  unfold periodicLaw
  rw [Measure.map_smul, Measure.map_map hm (cyclicEmbedding_measurable u)]
  have hs : shift ∘ cyclicEmbedding u = cyclicEmbedding u ∘ (fun i : Fin N => i+1) :=
    funext (shift_cyclicEmbedding u)
  rw [hs, ← Measure.map_map (cyclicEmbedding_measurable u) he,hmap]

theorem orbitLocal_measurable (d : OrbitTerm) : Measurable (orbitLocal d) := by
  have hm : Measurable (fun u : Configuration => (fun j : d.supp => u (j.val:ℤ))) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (i.val:ℤ))
  exact (show Measurable d.value from Measurable.of_discrete).comp hm

theorem AbsInteraction.density_measurable (D : AbsInteraction) : Measurable D.density := by
  refine measurable_of_tendsto_metrizable (f := fun n u => ∑ j ∈ Finset.range n, orbitLocal (D.term j) u)
    (fun n => Finset.measurable_sum _ (fun j _ => orbitLocal_measurable (D.term j))) ?_
  apply tendsto_pi_nhds.mpr
  intro u
  exact (D.summable_density u).hasSum.tendsto_sum_nat

theorem periodicLaw_expectation {N : ℕ} [NeZero N] (u : Fin N → Bool)
    (D : AbsInteraction) :
    (∫ x, D.density x ∂(periodicLaw u)) = D.circle u/(N:ℝ) := by
  unfold periodicLaw
  rw [integral_smul_measure,integral_map (cyclicEmbedding_measurable u).aemeasurable
    D.density_measurable.aestronglyMeasurable,integral_count,D.density_sum_is_circle]
  rw [ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,div_eq_mul_inv,mul_comm]

def PhysicallyEquivalent (F G : AbsInteraction) : Prop :=
  ∃ c : ℝ, ∀ (ν : Measure Configuration) [IsProbabilityMeasure ν],
    MeasurePreserving shift ν ν →
    (∫ x,F.density x ∂ν) - (∫ x,G.density x ∂ν) = c

theorem physicallyEquivalent_same_circle_flip (F G : AbsInteraction) (h : PhysicallyEquivalent F G)
    {N : ℕ} [NeZero N] (u : Fin N → Bool) (z : Fin N) :
    F.circle (flip z u)-F.circle u = G.circle (flip z u)-G.circle u := by
  obtain ⟨c,hc⟩ := h
  have h₁ := hc (periodicLaw u) (periodicLaw_stationary u)
  have h₂ := hc (periodicLaw (flip z u)) (periodicLaw_stationary (flip z u))
  rw [periodicLaw_expectation,periodicLaw_expectation] at h₁ h₂
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [← sub_div, div_eq_iff hn] at h₁ h₂
  linarith

noncomputable def quotientNorm (D : AbsInteraction) : ℝ :=
  sInf {b : ℝ | ∃ A, PhysicallyEquivalent D A ∧ b = A.normB}
theorem exact_physical_quotient_controls_periodic_flip
    (D : AbsInteraction) {N : ℕ} [NeZero N] (u : Fin N → Bool) (z : Fin N) :
    |D.circle (flip z u)-D.circle u| ≤ 2*quotientNorm D := by
  have hh : |D.circle (flip z u)-D.circle u|/2 ≤ quotientNorm D := by
    unfold quotientNorm
    apply le_csInf
    · exact ⟨D.normB,D,⟨0,fun _ _ _ => sub_self _⟩,rfl⟩
    · rintro _ ⟨A,he,rfl⟩
      rw [physicallyEquivalent_same_circle_flip D A he u z]
      exact (div_le_iff₀ (by norm_num)).2 (by linarith [A.circle_flip u z])
  linarith
#print axioms exact_physical_quotient_controls_periodic_flip
end GibbsFit.Binary

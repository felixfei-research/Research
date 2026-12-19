import WassersteinCellValue
open Set Filter MeasureTheory
open scoped RealInnerProductSpace
namespace WQuad
noncomputable section
variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ A]
variable {S : Submodule ℝ A} (Λ : AddSubgroup S)
variable [MeasurableSpace S] [BorelSpace S] [BorelSpace (S ⧸ Λ)]

def cellWitness (m : Measure S) (v : A) :=
  (uniformVoronoi Λ m).map (fun z : S => v + (z:A))

lemma cell_witness {m : Measure S} [m.IsNegInvariant]
    [IsProbabilityMeasure (uniformVoronoi Λ m)] [(voronoiPhaseLaw Λ m).IsAddLeftInvariant]
    {R : ℝ} (hc : ∀ x : S, ∃ l : Λ, ‖x-(l:S)‖ ≤ R) (v : A) :
    CellLaw Λ (voronoiPhaseLaw Λ m) v (cellWitness Λ m v) ∧
    moment₂ (cellWitness Λ m v)=‖v‖^2+moment₂ (uniformVoronoi Λ m) := by
  let μ := uniformVoronoi Λ m
  let f := fun z : S => v+(z:A)
  have hF : Continuous f := continuous_const.add S.subtypeL.continuous
  have hid : Integrable (fun z : S => z) μ := by
    apply (integrable_norm_iff continuous_id.aestronglyMeasurable).mp
    simpa using uniform_voronoi_bounded_moment (Λ:=Λ) (ν:=m) hc 1
  have hif : Integrable f μ := (integrable_const _).add (S.subtypeL.integrable_comp hid)
  have hp : IsProbabilityMeasure (cellWitness Λ m v) :=
    Measure.isProbabilityMeasure_map hF.measurable.aemeasurable
  have him : Integrable (fun x : A => x) (cellWitness Λ m v) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable hF.measurable.aemeasurable).mpr hif
  have hi₂ : Integrable (fun z : S => ‖f z‖^2) μ := by
    apply Integrable.of_bound ((hF.norm.pow 2).aestronglyMeasurable) ((‖v‖+R)^2)
    filter_upwards [uniform_voronoi_ae (Λ:=Λ) (ν:=m)] with z hz
    obtain ⟨l,hl⟩:=hc z
    rw [Real.norm_of_nonneg (by positivity)]
    change ‖v+(z:A)‖^2 ≤ _
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le v (z:A)).trans
      (add_le_add_left ((hz l).trans hl) _)) 2
  have him₂ : Integrable (fun x : A => ‖x‖^2) (cellWitness Λ m v) :=
    (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable hF.measurable.aemeasurable).mpr hi₂
  have he : (∫ x, x ∂cellWitness Λ m v)=v := by
    have hId : AEStronglyMeasurable (fun x : A => x) (Measure.map f μ) := continuous_id.aestronglyMeasurable
    change (∫ x : A, x ∂Measure.map f μ)=v
    rw [integral_map hF.measurable.aemeasurable hId]
    change (∫ z, v+S.subtypeL z ∂μ)=v
    rw [integral_add (integrable_const v) (S.subtypeL.integrable_comp hid),
      S.subtypeL.integral_comp_comm hid]
    simp [μ, uniform_voronoi_mean_zero]
  have hephase : cellPhase Λ ∘ f =
      (fun z : S ⧸ Λ => cellPhase Λ v + z) ∘ QuotientAddGroup.mk := by
    funext z
    change (QuotientAddGroup.mk' Λ) (S.orthogonalProjection (v+(z:A))) =
      (QuotientAddGroup.mk' Λ) (S.orthogonalProjection v)+(QuotientAddGroup.mk' Λ) z
    rw [map_add, map_add, S.orthogonalProjection_mem_subspace_eq_self]
  have htrans : Measurable (fun z : S ⧸ Λ => cellPhase Λ v + z) :=
    measurable_const.add measurable_id
  refine ⟨⟨hp,him,him₂,he,?_⟩,?_⟩
  · rw [cellWitness,Measure.map_map (phase_measurable Λ) hF.measurable,hephase,
      ←Measure.map_map htrans QuotientAddGroup.continuous_mk.measurable]
    exact (measurePreserving_add_left (voronoiPhaseLaw Λ m) (cellPhase Λ v)).map_eq
  · letI := hp
    have hvar := quadratic_translation him him₂ he
    have hh : (∫ x, ‖x-v‖^2 ∂cellWitness Λ m v)= moment₂ μ := by
      unfold cellWitness moment₂
      have hg : AEStronglyMeasurable (fun x : A => ‖x-v‖^2) (Measure.map f μ) :=
        ((((continuous_id.sub continuous_const).norm).pow 2).aestronglyMeasurable)
      change (∫ x : A, ‖x-v‖^2 ∂Measure.map f μ)=_
      rw [integral_map hF.measurable.aemeasurable hg]
      change (∫ z : S, ‖v+(z:A)-v‖^2 ∂μ) = _
      simp [add_comm v]
    rw [hh] at hvar
    change moment₂ μ = moment₂ (cellWitness Λ m v) - ‖v‖^2 at hvar
    linarith only [hvar]
end
end WQuad

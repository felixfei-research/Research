import WassersteinCell
open Set Filter MeasureTheory
open scoped RealInnerProductSpace
namespace WQuad
noncomputable section

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ A]
variable {S : Submodule ℝ A} (Λ : AddSubgroup S)
variable [MeasurableSpace S] [BorelSpace S] [BorelSpace (S ⧸ Λ)]

def moment₂ {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] (ν : Measure E) :=
  ∫ x, ‖x‖^2 ∂ν

structure CellLaw (m : Measure (S ⧸ Λ)) (v : A) (ν : Measure A) : Prop where
  probability : IsProbabilityMeasure ν
  int_id : Integrable (fun x : A => x) ν
  int_square : Integrable (fun x : A => ‖x‖^2) ν
  mean : (∫ x, x ∂ν) = v
  phase : Measure.map (cellPhase Λ) ν = m

lemma cell_law_of_finite_second {ν : Measure A} [IsProbabilityMeasure ν]
    {m : Measure (S ⧸ Λ)} {v : A}
    (h₂ : Integrable (fun x : A => ‖x‖^2) ν)
    (hmean : (∫ x,x ∂ν)=v) (hphase : Measure.map (cellPhase Λ) ν=m) :
    CellLaw Λ m v ν := by
  refine ⟨inferInstance, ?_, h₂, hmean, hphase⟩
  apply ((integrable_norm_iff continuous_id.aestronglyMeasurable).mp)
  have h : Integrable (fun x : A => 1+‖x‖^2) ν := (integrable_const _).add h₂
  apply h.mono' continuous_norm.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  nlinarith [sq_nonneg (‖x‖ - 1/2)]

lemma phase_moment {ν : Measure S} :
    moment₂ (voronoiPhaseLaw Λ ν) = moment₂ (uniformVoronoi Λ ν) := by
  unfold moment₂ voronoiPhaseLaw
  rw [integral_map QuotientAddGroup.continuous_mk.measurable.aemeasurable
    ((continuous_norm.pow 2).aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards [uniform_voronoi_ae (Λ:=Λ) (ν:=ν)] with x hx
  rw [actual_minimal_voronoi_phase Λ hx]

lemma cell_lower {m₀ : Measure S} [hm : (voronoiPhaseLaw Λ m₀).IsAddLeftInvariant]
    (h₂ : Integrable (fun x : S => ‖x‖^2) (uniformVoronoi Λ m₀))
    {ν : Measure A} {v : A} (h : CellLaw Λ (voronoiPhaseLaw Λ m₀) v ν) :
    ‖v‖^2 + moment₂ (uniformVoronoi Λ m₀) ≤ moment₂ ν := by
  letI := h.probability
  let f := fun x : A => cellPhase Λ (x-v)
  have hf : Measurable f := (phase_measurable Λ).comp (measurable_id.sub measurable_const)
  have hmap : Measure.map f ν = voronoiPhaseLaw Λ m₀ := translated_phase_law Λ v h.phase
  have ha : AEStronglyMeasurable (fun x : S ⧸ Λ => ‖x‖^2) (Measure.map f ν) :=
    (continuous_norm.pow 2).aestronglyMeasurable
  have hp : Integrable (fun x : S ⧸ Λ => ‖x‖^2) (voronoiPhaseLaw Λ m₀) := by
    unfold voronoiPhaseLaw
    refine (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
      QuotientAddGroup.continuous_mk.measurable.aemeasurable).mpr ?_
    apply h₂.congr
    filter_upwards [uniform_voronoi_ae (Λ:=Λ) (ν:=m₀)] with x hx
    simp [Function.comp_def,actual_minimal_voronoi_phase Λ hx]
  have hp' : Integrable (fun x : A => ‖f x‖^2) ν := by
    apply (integrable_map_measure ha hf.aemeasurable).mp
    rwa [hmap]
  have hg : Integrable (fun x : A => ‖x-v‖^2) ν := by
    simp_rw [norm_sub_sq_real]
    have hh := (innerSL ℝ v).integrable_comp h.int_id
    refine (h.int_square.sub ((?_ : Integrable (fun x : A => ⟪x,v⟫) ν).const_mul 2)).add
      (integrable_const _)
    simpa [real_inner_comm v] using hh
  have hc := integral_mono hp' hg (fun x => pow_le_pow_left₀ (norm_nonneg _) (phase_norm_le Λ (x-v)) 2)
  have he := (integral_map hf.aemeasurable ha)
  rw [hmap] at he
  change moment₂ (voronoiPhaseLaw Λ m₀) = (∫ x, ‖f x‖^2 ∂ν) at he
  rw [←he, phase_moment,quadratic_translation h.int_id h.int_square h.mean] at hc
  change moment₂ (uniformVoronoi Λ m₀) ≤ moment₂ ν - ‖v‖^2 at hc
  linarith only [hc]
end
end WQuad

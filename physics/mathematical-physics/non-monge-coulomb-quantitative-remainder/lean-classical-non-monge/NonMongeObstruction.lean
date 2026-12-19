import NonMongePlan
open MeasureTheory Set
open scoped ENNReal
namespace NonMongeCoulomb

variable {S : Type*} [MeasurableSpace S]

theorem measurable_chart_range (C : Charts S) (i : Fin 5) :
    MeasurableSet (range (C.site i)) := (C.embed i).measurableSet_range

theorem same_chart_image (C : Charts S) (μ : Measure S) (i : Fin 5)
    {A : Set S} (hA : MeasurableSet A) :
    siteMeasure C μ i (C.site i '' A) = μ A := by
  rw [siteMeasure,Measure.map_apply (C.embed i).measurable ((C.embed i).measurableSet_image.mpr hA)]
  rw [(C.embed i).injective.preimage_image]

theorem other_chart_image (C : Charts S) (μ : Measure S) (i j : Fin 5) (hij : i ≠ j)
    {A : Set S} (hA : MeasurableSet A) :
    siteMeasure C μ i (C.site j '' A) = 0 := by
  rw [siteMeasure,Measure.map_apply (C.embed i).measurable ((C.embed j).measurableSet_image.mpr hA)]
  have hempty : C.site i ⁻¹' (C.site j '' A) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨y,hy,hxy⟩ := hx
    exact Set.disjoint_left.mp (C.disj i j hij) ⟨x,rfl⟩ ⟨y,hxy⟩
  rw [hempty, measure_empty]

theorem target_chart_zero (C : Charts S) (μ : Measure S) {A : Set S}
    (hA : MeasurableSet A) :
    target C μ (C.site 0 '' A) = (1/12 : ℝ≥0∞)*(4*μ A) := by
  have hE := (C.embed 0).measurableSet_image.mpr hA
  have hh (i : Fin 5) (hi : i ≠ 0) := other_chart_image C μ i 0 hi hA
  simp only [target,Measure.smul_apply,Measure.add_apply, smul_eq_mul,
    hh 1 (by decide),hh 2 (by decide),hh 3 (by decide),hh 4 (by decide),add_zero,
    same_chart_image C μ 0 hA]
  congr 1
  rw [show (4:ℝ≥0∞)=1+1+1+1 by norm_num]
  simp only [add_mul,one_mul]

theorem target_chart_outer (C : Charts S) (μ : Measure S) (i : Fin 5) (hi : i ≠ 0)
    {A : Set S} (hA : MeasurableSet A) :
    target C μ (C.site i '' A) = (1/12 : ℝ≥0∞)*(2*μ A) := by
  have hhit (j : Fin 5) : siteMeasure C μ j (C.site i '' A) =
      if j = i then μ A else 0 := by
    split_ifs with h
    · subst j; exact same_chart_image C μ i hA
    · exact other_chart_image C μ j i h hA
  simp only [target,Measure.smul_apply,Measure.add_apply,smul_eq_mul,hhit]
  congr 1
  rw [show (2:ℝ≥0∞)=1+1 by norm_num,add_mul,one_mul]
  fin_cases i <;> first | contradiction | simp

def Outer (C : Charts S) : Set X := ⋃ i : Fin 5, ⋃ _ : i ≠ 0, range (C.site i)

theorem measurable_outer (C : Charts S) : MeasurableSet (Outer C) :=
  MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => measurable_chart_range C i

/-- Every deterministic graph which uses an outer site over the central law must
overfill one outer chart, regardless of how its Borel branch selection varies. -/
theorem no_deterministic_second (C : Charts S) (μ : Measure S) [IsProbabilityMeasure μ]
    (T : X → X) (hT : Measurable T) (hpres : (target C μ).map T = target C μ)
    (houter : ∀ᵐ s ∂μ, ∃ i : Fin 5, i ≠ 0 ∧ T (C.site 0 s)=C.site i s) : False := by
  let A (i : Fin 5) : Set S := {s | T (C.site 0 s) = C.site i s}
  have hA i : MeasurableSet (A i) :=
    measurableSet_eq_fun (hT.comp (C.embed 0).measurable) (C.embed i).measurable
  have hSome : ∃ i : Fin 5, i ≠ 0 ∧ μ (A i) ≠ 0 := by
    by_contra! hh
    have hnull (i : Fin 5) (hi : i ≠ 0) : ∀ᵐ s ∂μ, s ∉ A i := ae_iff.mpr (by simpa using hh i hi)
    have hall : ∀ᵐ s ∂μ, ∀ i : Fin 5, i ≠ 0 → s ∉ A i := by
      rw [ae_all_iff]
      intro i
      by_cases hi : i = 0
      · exact Filter.Eventually.of_forall (fun _ hn => (hn hi).elim)
      · exact (hnull i hi).mono (fun _ hs _ => hs)
    have he : ∀ᵐ s ∂μ, False := by
      filter_upwards [houter,hall] with s ho hs
      obtain ⟨i,hi,hm⟩ := ho
      exact hs i hi hm
    obtain ⟨_,hh⟩ := he.exists
    exact hh
  obtain ⟨i,hi,hμA⟩ := hSome
  let E := C.site i '' A i
  have hE : MeasurableSet E := (C.embed i).measurableSet_image.mpr (hA i)
  have hincl : C.site 0 '' A i ⊆ T ⁻¹' E := by
    rintro _ ⟨x,hx,rfl⟩
    have he : T (C.site 0 x)=C.site i x := hx
    exact ⟨x,hx,he.symm⟩
  have hm := measure_mono (μ:=target C μ) hincl
  rw [target_chart_zero C μ (hA i), ← Measure.map_apply hT hE, hpres,
    target_chart_outer C μ i hi (hA i)] at hm
  have hfin : μ (A i) ≠ ∞ := (measure_lt_top μ _).ne
  have hpos : 0 < (μ (A i)).toReal := ENNReal.toReal_pos hμA hfin
  have h' := ENNReal.toReal_mono (by finiteness) hm
  simp only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat] at h'
  linarith

end NonMongeCoulomb

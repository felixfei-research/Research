import GinibreEdgeWeakState

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real
namespace GinibreWall
noncomputable section

def edgeActualStripState (n : ℕ) (s : ℝ) (x : EdgeConfig n) : StripWeakState (ℝ × ℝ) :=
  stripWeakFilteredTuple (edgeStrip s) (edgeChartPoint n x)

lemma measurable_edgeActualStripState (n : ℕ) (s : ℝ) :
    Measurable (edgeActualStripState n s) :=
  measurable_stripWeakFilteredTuple _ (measurableSet_Ici.prod measurableSet_Ici) _
    (edgeChartPoint_measurable n)

def edgeAiryStripState {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {K : ℝ → ℝ → ℂ} {F₂ : ℝ → ℝ} (D : EdgeUnmarkedAiryStripData ν K F₂)
    (s : ℝ) (z : Ω × (ℕ → ℝ)) : StripWeakState (ℝ × ℝ) :=
  stripWeakTuple (D.count s z.1) (fun i => (z.2 i,D.height s i z.1))

lemma measurable_edgeAiryStripState {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {K : ℝ → ℝ → ℂ} {F₂ : ℝ → ℝ} (D : EdgeUnmarkedAiryStripData ν K F₂)
    (s : ℝ) : Measurable (edgeAiryStripState D s) := by
  intro A hA
  have he : edgeAiryStripState D s ⁻¹' A = ⋃ j : ℕ,
      {z : Ω × (ℕ → ℝ) | D.count s z.1 = j} ∩
      (fun z : Ω × (ℕ → ℝ) => stripWeakTuple j (fun i => (z.2 i,D.height s i z.1))) ⁻¹' A := by
    ext z
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq]
    refine ⟨fun h => ⟨D.count s z.1,rfl,h⟩,?_⟩
    rintro ⟨j,hj,h⟩
    subst j
    exact h
  rw [he]
  exact MeasurableSet.iUnion (fun j =>
    (((D.count_measurable s).comp measurable_fst) (measurableSet_singleton j)).inter
      (((continuous_stripWeakTuple j).measurable.comp
        (measurable_pi_lambda _ (fun i => ((measurable_pi_apply i.val).comp measurable_snd).prodMk
          ((D.height_measurable s i.val).comp measurable_fst)))) hA))

def edgeActualStripWeakLaw (n : ℕ) (a s : ℝ) : ProbabilityMeasure (StripWeakState (ℝ × ℝ)) :=
  ⟨(edgeChartProbability n a).map (edgeActualStripState n s),
    ⟨by rw [Measure.map_apply (measurable_edgeActualStripState n s) MeasurableSet.univ]; simp⟩⟩

def edgeAiryStripWeakLaw {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {K : ℝ → ℝ → ℂ} {F₂ : ℝ → ℝ}
    (D : EdgeUnmarkedAiryStripData ν K F₂) (a s : ℝ) (ha : 0 < a) :
    ProbabilityMeasure (StripWeakState (ℝ × ℝ)) := by
  letI : IsProbabilityMeasure (edgeExpMarks a ha) := edgeExpMarks_prob a ha
  exact ⟨(ν.prod (edgeExpMarks a ha)).map (edgeAiryStripState D s),
    ⟨by rw [Measure.map_apply (measurable_edgeAiryStripState D s) MeasurableSet.univ]; simp⟩⟩

end
end GinibreWall

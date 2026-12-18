import BoseHistoryMeasure

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoseTransfer

def sectorMeasure (s : MarkShape) : Measure (Times s.1) :=
  volume.restrict (timeSimplex s.1 1)

def historyPair (s t : MarkShape) (x : Times s.1 × Times t.1) :
    BondHistory × BondHistory := (⟨s,x.1⟩,⟨t,x.2⟩)

theorem measurableSet_history_fibre (s : MarkShape) (A : Set (Times s.1))
    (hA : MeasurableSet A) :
    MeasurableSet ((fun x : Times s.1 => (⟨s,x⟩ : BondHistory)) '' A) := by
  change @MeasurableSet BondHistory (⨅ t : MarkShape,
    (inferInstance : MeasurableSpace (Times t.1)).map
      (fun x : Times t.1 => (⟨t,x⟩ : BondHistory))) _
  rw [MeasurableSpace.measurableSet_iInf]
  intro t
  change MeasurableSet ((fun x : Times t.1 => (⟨t,x⟩ : BondHistory)) ⁻¹'
    ((fun x : Times s.1 => (⟨s,x⟩ : BondHistory)) '' A))
  by_cases e : t=s
  · subst t
    rw [Set.preimage_image_eq _ (fun a b h => by cases h; rfl)]
    exact hA
  · have he : (fun x : Times t.1 => (⟨t,x⟩ : BondHistory)) ⁻¹'
      ((fun x : Times s.1 => (⟨s,x⟩ : BondHistory)) '' A) = ∅ := by
      ext x
      constructor
      · rintro ⟨z,hz,eq⟩
        exact (e (congrArg Sigma.fst eq).symm).elim
      · simp
    rw [he]
    exact MeasurableSet.empty

theorem historyEmbedding (s : MarkShape) :
    MeasurableEmbedding (fun x : Times s.1 => (⟨s,x⟩ : BondHistory)) :=
  ⟨fun a b h => by cases h; rfl, measurable_history_mk s,
    fun _ hA => measurableSet_history_fibre s _ hA⟩

theorem pairEmbedding (s t : MarkShape) : MeasurableEmbedding (historyPair s t) :=
  (historyEmbedding s).prodMap (historyEmbedding t)

theorem pair_measure_expansion (f : BondHistory × BondHistory → ℝ≥0∞) :
    (∫⁻ x, f x ∂(bondMeasure.prod bondMeasure)) =
      ∑' st : MarkShape × MarkShape,
        ∫⁻ x, f (historyPair st.1 st.2 x) ∂((sectorMeasure st.1).prod (sectorMeasure st.2)) := by
  rw [bondMeasure, Measure.prod_sum,lintegral_sum_measure]
  congr 1
  funext st
  rw [Measure.map_prod_map _ _ (measurable_history_mk _) (measurable_history_mk _)]
  exact (pairEmbedding _ _).lintegral_map _

end BoseTransfer

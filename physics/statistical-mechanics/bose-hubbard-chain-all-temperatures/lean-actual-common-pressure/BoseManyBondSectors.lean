import BoseManyBondLabels

open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
namespace BoseTransfer
open Classical
set_option maxHeartbeats 4500000

def bondSector (s : MarkShape) : Set BondHistory :=
  Set.range (fun x : Times s.1 => (⟨s,x⟩ : BondHistory))

lemma bondSector_measurable (s : MarkShape) : MeasurableSet (bondSector s) :=
  (historyEmbedding s).measurableSet_range

lemma bondSector_iff (s : MarkShape) (x : BondHistory) :
    x ∈ bondSector s ↔ x.1 = s := by
  rcases x with ⟨t,v⟩
  constructor
  · rintro ⟨z,hz⟩
    exact (congrArg Sigma.fst hz).symm
  · intro h
    change t = s at h
    subst t
    exact ⟨v,rfl⟩

lemma bondMeasure_restrict_sector (s : MarkShape) :
    bondMeasure.restrict (bondSector s) =
      (sectorMeasure s).map (fun x : Times s.1 => (⟨s,x⟩ : BondHistory)) := by
  ext A hA
  rw [Measure.restrict_apply hA, bondMeasure, Measure.sum_apply _ (hA.inter (bondSector_measurable s))]
  rw [tsum_eq_single s]
  · rw [Measure.map_apply (measurable_history_mk s) (hA.inter (bondSector_measurable s)),
      Measure.map_apply (measurable_history_mk s) hA]
    congr 1
    ext x
    simp [bondSector_iff]
  · intro t ht
    rw [Measure.map_apply (measurable_history_mk t) (hA.inter (bondSector_measurable s))]
    have he : (fun x : Times t.1 => (⟨t,x⟩ : BondHistory)) ⁻¹' (A ∩ bondSector s) = ∅ := by
      ext x
      simp [bondSector_iff,ht]
    rw [he,measure_empty]

lemma bondMeasure_sigmaFinite : SigmaFinite bondMeasure := by
  refine Measure.sigmaFinite_of_countable (Set.countable_range bondSector) ?_ ?_
  · rintro _ ⟨s,rfl⟩
    rw [← Measure.restrict_apply_univ,bondMeasure_restrict_sector,
      Measure.map_apply (measurable_history_mk s) MeasurableSet.univ,Set.preimage_univ,
      sectorMeasure,Measure.restrict_apply_univ]
    exact (fin_set_volume_bound _ zero_le_one).trans_lt (by simp)
  · ext x
    simp only [Set.sUnion_range,Set.mem_iUnion,Set.mem_univ,iff_true]
    exact ⟨x.1,(bondSector_iff _ _).mpr rfl⟩

variable {E : Type*} [Fintype E]

def manyBondSector (s : E → MarkShape) : Set (E → BondHistory) :=
  univ.pi (fun e => bondSector (s e))

def manyBondHistory (s : E → MarkShape) (x : ∀ e, Times (s e).1) : E → BondHistory :=
  fun e => ⟨s e,x e⟩

theorem manyBondHistory_measurable (s : E → MarkShape) :
    Measurable (manyBondHistory s) :=
  measurable_pi_lambda _ (fun e => (measurable_history_mk (s e)).comp (measurable_pi_apply e))

lemma manyBondSector_measurable (s : E → MarkShape) : MeasurableSet (manyBondSector s) :=
  MeasurableSet.univ_pi fun e => bondSector_measurable (s e)

lemma manyBondSector_pairwise :
    Pairwise (fun s t : E → MarkShape => Disjoint (manyBondSector s) (manyBondSector t)) := by
  intro s t hst
  apply Set.disjoint_left.mpr
  intro x hx ht
  apply hst
  funext e
  have he := (bondSector_iff _ _).mp (Set.mem_univ_pi.mp hx e)
  have hf := (bondSector_iff _ _).mp (Set.mem_univ_pi.mp ht e)
  exact he.symm.trans hf

theorem manyBond_measure_expansion (F : (E → BondHistory) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x,F x ∂(Measure.pi fun _ : E => bondMeasure)) =
      ∑' s : E → MarkShape, ∫⁻ x,F (manyBondHistory s x) ∂
        (Measure.pi fun e => sectorMeasure (s e)) := by
  letI : SigmaFinite bondMeasure := bondMeasure_sigmaFinite
  have hu : ⋃ s : E → MarkShape, manyBondSector s = univ := by
    ext x
    simp only [Set.mem_iUnion,mem_univ,iff_true]
    exact ⟨fun e => (x e).1,Set.mem_univ_pi.mpr (fun e => (bondSector_iff _ _).mpr rfl)⟩
  let m : Measure (E → BondHistory) := Measure.pi fun _ : E => bondMeasure
  change (∫⁻ x,F x ∂m) = _
  conv_lhs => rw [← Measure.restrict_univ (μ := m),← hu,
    lintegral_iUnion manyBondSector_measurable manyBondSector_pairwise]
  apply tsum_congr
  intro s
  unfold manyBondSector
  rw [Measure.restrict_pi_pi]
  simp_rw [bondMeasure_restrict_sector]
  letI (e : E) : IsFiniteMeasure (sectorMeasure (s e)) := ⟨by
    rw [sectorMeasure,Measure.restrict_apply_univ]
    exact (fin_set_volume_bound _ zero_le_one).trans_lt (by simp)⟩
  have hmap := Measure.pi_map_pi (μ := fun e => sectorMeasure (s e))
    (f := fun e x => (⟨s e,x⟩ : BondHistory)) (fun e => (measurable_history_mk (s e)).aemeasurable)
  rw [← hmap]
  exact lintegral_map hF (manyBondHistory_measurable s)

#print axioms manyBond_measure_expansion
end BoseTransfer

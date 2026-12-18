import BoseShufflePartition
import BoseShuffleOrder
import BoseMarkedPhysical

open Set MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Operator
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1200000

def sortingEquiv (s t : MarkShape) (p : Equiv.Perm (Fin (s.1+t.1))) :
    (Times s.1 × Times t.1) ≃ᵐ Times (s.1+t.1) :=
  (mergeTimeEquiv s.1 t.1).trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (s.1+t.1) => ℝ) p.symm)

theorem sorting_times (s t : MarkShape) (p : Equiv.Perm (Fin (s.1+t.1)))
    (x : Times s.1 × Times t.1) :
    sortingEquiv s t p x = mergeTimeEquiv s.1 t.1 x ∘ p := by
  funext k
  change Equiv.piCongrLeft (fun _ : Fin (s.1+t.1) => ℝ) p.symm
    (mergeTimeEquiv s.1 t.1 x) k = mergeTimeEquiv s.1 t.1 x (p k)
  rw [Equiv.piCongrLeft_apply_eq_cast]
  simp

theorem sorting_preserves_volume (s t : MarkShape) (p : Equiv.Perm (Fin (s.1+t.1))) :
    MeasurePreserving (sortingEquiv s t p)
      ((volume : Measure (Times s.1)).prod (volume : Measure (Times t.1))) volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin (s.1+t.1) => ℝ) p.symm).comp
    (measurePreserving_mergeTimes s.1 t.1)

theorem chamberOnSector_reindex (s t : MarkShape) (p : Equiv.Perm (Fin (s.1+t.1)))
    (hp : validShuffle s.1 t.1 p) (f : Times (s.1+t.1) → ℝ≥0∞) :
    (∫⁻ x in chamberOnSector s t p, f (sortingEquiv s t p x)
        ∂((sectorMeasure s).prod (sectorMeasure t))) =
      ∫⁻ y in timeSimplex (s.1+t.1) 1, f y := by
  let e := sortingEquiv s t p
  have eP := sorting_preserves_volume s t p
  have he : chamberOnSector s t p = e ⁻¹' timeSimplex (s.1+t.1) 1 := by
    ext x
    change (mergeTimeEquiv s.1 t.1 x ∘ p) ∈ timeSimplex _ _ ↔ e x ∈ timeSimplex _ _
    rw [sorting_times]
  have hsub : chamberOnSector s t p ⊆ timeSimplex s.1 1 ×ˢ timeSimplex t.1 1 := fun x hx =>
    (side_order_iff s t p x 1 hx).mpr hp
  unfold sectorMeasure
  rw [Measure.prod_restrict,Measure.restrict_restrict (chamberOnSector_measurable s t p),
    Set.inter_eq_left.mpr hsub,he]
  exact ((eP.restrict_preimage_emb e.measurableEmbedding _).lintegral_map_equiv f e).symm

theorem invalid_chamber_null (s t : MarkShape) (p : Equiv.Perm (Fin (s.1+t.1)))
    (hp : ¬ validShuffle s.1 t.1 p) :
    ((sectorMeasure s).prod (sectorMeasure t)).restrict (chamberOnSector s t p) = 0 := by
  have he : chamberOnSector s t p ∩ (timeSimplex s.1 1 ×ˢ timeSimplex t.1 1) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hp ((side_order_iff s t p x 1 hx.1).mp hx.2)
  unfold sectorMeasure
  rw [Measure.prod_restrict,Measure.restrict_restrict (chamberOnSector_measurable s t p),he,Measure.restrict_empty]

end BoseTransfer

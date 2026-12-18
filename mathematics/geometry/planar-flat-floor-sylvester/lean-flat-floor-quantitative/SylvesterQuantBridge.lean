import SylvesterFullEvent
import SylvesterFloor
import SylvesterPentagonIdentity

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Sylvester

theorem fullEvent_eq (z : Sample) : z ∈ fullEvent ↔ floorEvent z := by
  rw [floorEvent_eq]
  unfold fullEvent event H
  simp only [Set.mem_setOf_eq,generators_range]

theorem actual_quantitative_from_count (hcount : 63478 ≤ goodSet.card) :
    K = T '' convexHull ℝ pentagonVertices ∧
    IsCompact K ∧ Convex ℝ K ∧ planar K = 1 ∧
    (∀ z ∈ K, 0 ≤ z.2) ∧ (∀ x, (x,0) ∈ K ↔ x ∈ Icc 0 1) ∧
    probability univ = 1 ∧ MeasurableSet {z | floorEvent z} ∧
    ENNReal.ofReal (1644157209101/7881787089701) ≤
      probability {z | floorEvent z} := by
  have hM : MeasurableSet {z | floorEvent z} := by
    have he : {z | floorEvent z} = fullEvent := Set.ext fun z => (fullEvent_eq z).symm
    rw [he]
    exact fullEvent_measurable
  have he : {z | floorEvent z} = {z | event z} :=
    Set.ext fun z => floorEvent_eq z
  exact ⟨by unfold K; rw [pentagon_exact],k_compact,K_convex,K_unit,K_upper,K_floor,law_total,hM,
    by rw [he]; exact (probability_result hcount).le⟩

#print axioms actual_quantitative_from_count
end Sylvester

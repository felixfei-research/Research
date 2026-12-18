import SylvesterAssemble
import SylvesterFloor
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Sylvester

theorem actual_flat_floor_counterexample :
    IsCompact K ∧ Convex ℝ K ∧ planar K = 1 ∧
    (∀ z ∈ K, 0 ≤ z.2) ∧ (∀ x, (x,0) ∈ K ↔ x ∈ Icc 0 1) ∧
    probability univ = 1 ∧
    ENNReal.ofReal (5/36) < probability {z | floorEvent z} := by
  have he : {z | floorEvent z} = {z | event z} :=
    Set.ext fun z => floorEvent_eq z
  rw [he]
  exact ⟨k_compact,K_convex,K_unit,K_upper,K_floor,law_total,probability_result enough_cells⟩

theorem measurable_successful_boxes :
    ∃ B : Set (Fin 3 → Pt), MeasurableSet B ∧
      B ⊆ {z | floorEvent z} ∧ ENNReal.ofReal (5/36) < probability B := by
  classical
  refine ⟨⋃ j : Index, box j, MeasurableSet.iUnion box_measurable, ?_, ?_⟩
  · apply iUnion_subset
    intro j z hz
    exact (floorEvent_eq z).mpr (box_subset_event j hz)
  · rw [measure_iUnion boxes_disjoint box_measurable, tsum_fintype]
    have hm := Finset.sum_le_sum (fun (j : Index) (_ : j∈Finset.univ) => box_weight j)
    have hc : 37542 ≤ Fintype.card Index := by
      simp only [Index,Fintype.card_prod,Fintype.card_coe,Fintype.card_perm,Fintype.card_fin]
      have hb := enough_cells
      norm_num [Nat.factorial] at *
      omega
    have hnum : ENNReal.ofReal (5/36) < (37542:ℝ≥0∞)*ENNReal.ofReal ((99/6400)^3) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    apply hnum.trans_le
    refine (mul_le_mul_right' (by exact_mod_cast hc : (37542:ℝ≥0∞) ≤ Fintype.card Index) _).trans ?_
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hm

end Sylvester
#print axioms Sylvester.enough_cells
#print axioms Sylvester.actual_flat_floor_counterexample
#print axioms Sylvester.measurable_successful_boxes

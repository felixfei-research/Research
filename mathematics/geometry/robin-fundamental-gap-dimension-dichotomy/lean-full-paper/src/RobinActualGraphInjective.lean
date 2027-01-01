import RobinActualWeakGraph

noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology ContDiff
namespace RobinFull
set_option maxHeartbeats 2000000

theorem bulk_distribution_unique {n : ℕ} (D : Region n) (v : BulkL2 D.carrier)
    (h : ∀ φ : Point n → ℝ, ∀ hφ : ContDiff ℝ ∞ φ, HasCompactSupport φ →
      tsupport φ ⊆ D.carrier → bulkPair D φ hφ.continuous v = 0) : v = 0 := by
  have hloc : LocallyIntegrableOn (fun z => v z) D.carrier (BulkMeasure D.carrier) :=
    ((Lp.memLp v).locallyIntegrable (by norm_num)).locallyIntegrableOn _
  have H := D.open_carrier.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    (fun φ hφ hC hD => by
      have hh := h φ hφ hC hD
      rw [bulk_pair_integral] at hh
      simpa [smul_eq_mul] using hh)
  have hI : ∀ᵐ z ∂BulkMeasure D.carrier, z ∈ D.carrier :=
    ae_restrict_mem D.open_carrier.measurableSet
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [H,hI] with z hz hi
  exact hz hi

theorem actual_H1_mass_zero {n : ℕ} (D : Region n) (u : H1 D)
    (h : massMap D.carrier u.val = 0) : u = 0 := by
  have H (i : Fin n) : partialMap D.carrier i u.val = 0 := by
    apply bulk_distribution_unique D
    intro φ hφ hC hD
    have hh := graph_weak D u i φ (hφ.of_le (by norm_num)) hC hD
    rw [h] at hh
    simpa [bulkPair] using hh
  apply Subtype.ext
  apply bulkGraph_ext
  · change massMap D.carrier u.val = massMap D.carrier 0
    rw [h,map_zero]
  · intro i
    change partialMap D.carrier i u.val = partialMap D.carrier i 0
    rw [H i,map_zero]

theorem actual_H1_mass_injective {n : ℕ} (D : Region n) :
    Function.Injective (fun u : H1 D => massMap D.carrier u.val) := by
  intro u v h
  change massMap D.carrier u.val = massMap D.carrier v.val at h
  apply sub_eq_zero.mp
  apply actual_H1_mass_zero D
  change massMap D.carrier (u.val-v.val) = 0
  rw [map_sub,h,sub_self]

#print axioms bulk_distribution_unique
#print axioms actual_H1_mass_injective
end RobinFull

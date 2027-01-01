import RobinAmbientWeakPair
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ}
set_option maxHeartbeats 600000
theorem bulk_pair_restrict (D A : Region dim) (hDA : D.carrier⊆A.carrier)
    (f : Point dim→ℝ) (hf : Continuous f) (hS : Function.support f⊆D.carrier) (u : BulkL2 A.carrier) :
    bulkPair D f hf (endoLpRestrict (Measure.restrict_mono hDA le_rfl) u)=bulkPair A f hf u := by
  rw [bulk_pair_integral,bulk_pair_integral]
  trans ∫ z,f z*u z ∂BulkMeasure D.carrier
  · apply integral_congr_ae
    filter_upwards [endo_Lp_restrict_coe (Measure.restrict_mono hDA le_rfl) u] with z hz
    rw [hz]
  · change (∫ z,f z*u z ∂volume.restrict D.carrier)=∫ z,f z*u z ∂volume.restrict A.carrier
    have he : (volume.restrict A.carrier).restrict D.carrier=volume.restrict D.carrier := by
      rw [Measure.restrict_restrict D.open_carrier.measurableSet,inter_eq_left.mpr hDA]
    rw [←he,←integral_indicator D.open_carrier.measurableSet]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z∈D.carrier
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      have hf0 : f z=0 := Function.notMem_support.mp (fun h=>hz (hS h))
      rw [hf0,zero_mul]
theorem bulk_partial_support {f : Point dim→ℝ} (i : Fin dim) :
    Function.support (bulkPartial i f)⊆tsupport f := by
  intro z hz
  apply support_fderiv_subset ℝ
  intro h
  apply hz
  simp [bulkPartial,h]
#print axioms bulk_pair_restrict
#print axioms bulk_partial_support
end RobinFull

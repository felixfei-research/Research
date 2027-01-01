import RobinAmbientGraph
import RobinActualWeakGraph
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 600000
theorem bulk_pair_ambient (D A : Region dim) (hDA : D.carrier⊆A.carrier)
    (f : Point dim→ℝ) (hf : Continuous f) (u : BulkL2 D.carrier) :
    bulkPair A f hf (ambientEmbed D A u)=bulkPair D f hf u := by
  rw [bulk_pair_integral,bulk_pair_integral]
  trans ∫ z,(D.carrier.indicator (fun z=>f z*u z)) z ∂BulkMeasure A.carrier
  · apply integral_congr_ae
    filter_upwards [ambient_embed_ae D A u] with z hz
    rw [hz]
    by_cases hzD:z∈D.carrier <;> simp [hzD]
  · rw [integral_indicator D.open_carrier.measurableSet]
    change ∫ z,f z*u z ∂(volume.restrict A.carrier).restrict D.carrier=_
    rw [Measure.restrict_restrict D.open_carrier.measurableSet,inter_eq_left.mpr hDA]
#print axioms bulk_pair_ambient
end RobinFull

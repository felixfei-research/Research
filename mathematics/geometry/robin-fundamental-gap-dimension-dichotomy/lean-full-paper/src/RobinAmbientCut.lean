import RobinAmbientEmbedLinear
import RobinBoundedMulLp
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology
namespace RobinFull
open EndoConnected
variable {dim : ℕ}
set_option maxHeartbeats 600000
def ambientIndicator (D : Region dim) : Point dim→ℝ := D.carrier.indicator (fun _=>1)
theorem ambient_indicator_measurable (D : Region dim) : Measurable (ambientIndicator D) :=
  measurable_const.indicator D.open_carrier.measurableSet
theorem ambient_indicator_bound (D : Region dim) (x : Point dim) : |ambientIndicator D x|≤1 := by
  unfold ambientIndicator
  by_cases hx:x∈D.carrier <;> simp [hx]
def ambientCut (D A : Region dim) : BulkL2 A.carrier→L[ℝ]BulkL2 A.carrier :=
  robinMulCLM _ (ambientIndicator D) (ambient_indicator_measurable D).aestronglyMeasurable 1 zero_le_one
    (Eventually.of_forall (ambient_indicator_bound D))
theorem ambient_cut_ae (D A : Region dim) (v : BulkL2 A.carrier) :
    (ambientCut D A v : Point dim→ℝ)=ᵐ[BulkMeasure A.carrier] D.carrier.indicator v := by
  have H := robin_mul_ae (BulkMeasure A.carrier) (ambientIndicator D) (ambient_indicator_measurable D).aestronglyMeasurable
    1 zero_le_one (Eventually.of_forall (ambient_indicator_bound D)) v
  filter_upwards [H] with z hz
  change ambientCut D A v z=ambientIndicator D z*v z at hz
  rw [hz]
  unfold ambientIndicator
  by_cases h:z∈D.carrier <;> simp [h]
theorem ambient_cut_norm (D A : Region dim) (v : BulkL2 A.carrier) : ‖ambientCut D A v‖≤‖v‖ := by
  exact (robin_mul_norm_le _ (ambientIndicator D) (ambient_indicator_measurable D).aestronglyMeasurable 1 zero_le_one
    (Eventually.of_forall (ambient_indicator_bound D)) v).trans_eq (one_mul _)
#print axioms ambient_cut_ae
#print axioms ambient_cut_norm
end RobinFull

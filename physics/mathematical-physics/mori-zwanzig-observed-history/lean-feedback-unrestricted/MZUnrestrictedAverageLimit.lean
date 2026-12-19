/- Generalization of published finite-feedback module MZFeedbackAverageLimitDraft.lean; see source receipts. -/
import MZFeedbackBochnerAverage
import MZUnrestrictedAverageEnergy

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem feedbackAverage_converges_continuous (q : ℝ → H) (hqc : Continuous q) (t : ℝ) :
    Tendsto (fun h => feedbackAverage h q t) (𝓝[>] (0:ℝ)) (𝓝 (q t)) := by
  simpa [feedbackAverage,add_comm] using
    (continuous_primitive_deriv q hqc t).tendsto_slope_zero_right

theorem feedbackAverage_converges_ae (f : ℝ → E) (hf : LocallyIntegrable f volume) :
    ∀ᵐ t : ℝ ∂volume, Tendsto (fun h => feedbackAverage h f t) (𝓝[>] (0:ℝ)) (𝓝 (f t)) := by
  filter_upwards [forward_average_bochner f hf] with t ht
  refine ht.congr fun h => ?_
  unfold feedbackAverage MZRaw.prim
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  rw [intervalIntegral.integral_interval_sub_left (hi 0 _) (hi 0 _)]

#print axioms feedbackAverage_converges_ae
end MZFeedbackUnrestricted

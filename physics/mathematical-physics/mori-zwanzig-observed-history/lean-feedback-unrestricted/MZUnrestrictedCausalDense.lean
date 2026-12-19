import MZUnrestrictedCausalCoreDense

open MeasureTheory Set Filter
open scoped ENNReal SchwartzMap
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

theorem causal_positiveCore_closure (f : L2) (hf : Causal f) :
    f ∈ closure (positiveCompactCore (E:=E)) := by
  let R : L2 → L2 := restrictL2 (Ioi 0) measurableSet_Ioi
  have hC : IsClosed {f | R f ∈ closure (positiveCompactCore (E:=E))} :=
    isClosed_closure.preimage (restrictL2_lipschitz (E:=E) (Ioi 0) measurableSet_Ioi).continuous
  have hRf : R f ∈ closure (positiveCompactCore (E:=E)) :=
    (@MZVectorLine.schwartz_toLp_dense E _ _ _).induction_on f hC
      (fun s => restrict_schwartz_in_positive_closure s)
  have he : R f=f := by
    apply Lp.ext
    have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simpa using (measure_singleton (0:ℝ) : volume {0} = 0)
    filter_upwards [restrictL2_ae (Ioi 0) measurableSet_Ioi f, hf, hn] with x hx hz h0
    rw [hx]
    rcases h0.lt_or_gt with h | h
    · rw [indicator_of_notMem (show x ∉ Ioi (0:ℝ) from not_lt.mpr h.le),hz h]
    · exact indicator_of_mem h _
  rwa [he] at hRf


end MZFeedbackUnrestricted

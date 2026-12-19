import AABRankValue
import AABRepairOnlineCauchy
open Filter
open scoped Topology
noncomputable section
namespace AABRank

def rankOnlyValue (n : ℕ) : ℝ := sInf (rankExpectedCosts n)

theorem literal_D_eq_raw : rankOnlyValue = AABFluid.trueSpanningExpectedValue :=
  funext rank_value_eq_raw

theorem literal_D_converges : ∃ L : ℝ, 0 ≤ L ∧ Tendsto rankOnlyValue atTop (𝓝 L) := by
  rw [literal_D_eq_raw]
  exact AABFluid.actualOnlineSpanningValue_converges

#print axioms rank_sorted_joint
#print axioms decode_law
#print axioms rankPast_decode
#print axioms frozen_schedule_invariance
#print axioms rank_value_eq_raw
#print axioms literal_D_converges
end AABRank

import ASEP1DSingleJumpGridGood
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem gridStopPrefixSum {α:Type*} (good:ℕ→α→Prop) (f:ℕ→α→ℝ) (N:ℕ) (a:α):
    (∑i∈Finset.range N,if gridAlive good i a then f i a else 0)=∑i∈Finset.range (gridStop good N a),f i a:=by
  let k:=gridStop good N a
  have hk:k≤N:=gridStop_le good N a
  rw [←Finset.sum_subset (Finset.range_mono hk) (f:=fun i=>if gridAlive good i a then f i a else 0)]
  · apply Finset.sum_congr rfl
    intro i hi
    have hi':i<k:=Finset.mem_range.mp hi
    exact if_pos ((gridStop_alive_iff good N i a (hi'.trans_le hk)).mp hi')
  · intro i hi hnot
    rw [Finset.mem_range] at hi hnot
    exact if_neg (fun H=>hnot ((gridStop_alive_iff good N i a hi).2 H))
theorem gridStopPrefix_integral (f:ℝ→ℝ) (τ:ℕ→ℝ) (hτ:Monotone τ) (hI:∀i,IntervalIntegrable f volume (τ i) (τ (i+1))) (N:ℕ):
    ∑i∈Finset.range N,(∫v in τ i..τ (i+1),f v)=∫v in τ 0..τ N,f v:=by
  induction N with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_range_succ,ih,intervalIntegral.integral_add_adjacent_intervals]
    · exact IntervalIntegrable.trans_iterate (fun k hk=>hI k)
    · exact hI n
#print axioms gridStopPrefixSum
#print axioms gridStopPrefix_integral
end
end ASEP1D

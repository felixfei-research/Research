import ASEP1DCentralGapExitDrift
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
def gridAlive {α:Type*} (good:ℕ→α→Prop) (n:ℕ) (a:α):Prop:=∀i≤n,good i a
def gridStop {α:Type*} (good:ℕ→α→Prop) (N:ℕ) (a:α):ℕ:=if h:∃i≤N,¬good i a then Nat.find h else N
theorem gridStop_le {α:Type*} (good:ℕ→α→Prop) (N:ℕ) (a:α):gridStop good N a≤N:=by
  unfold gridStop
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl
theorem gridStop_alive_iff {α:Type*} (good:ℕ→α→Prop) (N n:ℕ) (a:α) (hn:n<N):
    n<gridStop good N a↔gridAlive good n a:=by
  unfold gridStop gridAlive
  split_ifs with h
  · constructor
    · intro hh i hi
      by_contra H
      have K:Nat.find h ≤ i:=Nat.find_min' h ⟨by omega,H⟩
      omega
    · intro hh
      by_contra! H
      exact (Nat.find_spec h).2 (hh _ H)
  · constructor
    · intro _ i hi
      by_contra H
      exact h ⟨i,by omega,H⟩
    · intro _
      exact hn
theorem gridStop_telescoping {α:Type*} (good:ℕ→α→Prop) (F:ℕ→α→ℝ) (N:ℕ) (a:α):
    F (gridStop good N a) a-F 0 a=
      ∑i∈Finset.range N,if gridAlive good i a then F (i+1) a-F i a else 0:=by
  let k:=gridStop good N a
  have hk:k≤N:=gridStop_le good N a
  have H:∑i∈Finset.range N,(if gridAlive good i a then F (i+1) a-F i a else 0)=
      ∑i∈Finset.range k,(F (i+1) a-F i a):=by
    rw [←Finset.sum_subset (Finset.range_mono hk) (f:=fun i=>if gridAlive good i a then F (i+1) a-F i a else 0)]
    · apply Finset.sum_congr rfl
      intro i hi
      have hi':i<k:=Finset.mem_range.mp hi
      exact if_pos ((gridStop_alive_iff good N i a (hi'.trans_le hk)).mp hi')
    · intro i hi hnot
      rw [Finset.mem_range] at hi hnot
      exact if_neg (fun H=>(hnot ((gridStop_alive_iff good N i a hi).2 H)))
  rw [H]
  exact (Finset.sum_range_sub (fun i=>F i a) k).symm
#print axioms gridStop_le
#print axioms gridStop_alive_iff
#print axioms gridStop_telescoping
end
end ASEP1D

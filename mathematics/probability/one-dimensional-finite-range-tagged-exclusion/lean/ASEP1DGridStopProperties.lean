import ASEP1DAmbientMeshStopExpectationBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 800000
theorem gridStop_beforeGood {α:Type*} (good:ℕ→α→Prop) (N:ℕ) (a:α) (i:ℕ) (hi:i<gridStop good N a):
    good i a:=((gridStop_alive_iff good N i a (hi.trans_le (gridStop_le good N a))).mp hi) i le_rfl
theorem gridStop_exitOrEnd {α:Type*} (good:ℕ→α→Prop) (N:ℕ) (a:α):
    gridStop good N a=N∨¬good (gridStop good N a) a:=by
  unfold gridStop
  split_ifs with h
  · exact Or.inr (Nat.find_spec h).2
  · exact Or.inl rfl
theorem gridStop_positive {α:Type*} (good:ℕ→α→Prop) (N:ℕ) (hN:0<N) (a:α) (h0:good 0 a):
    0<gridStop good N a:=by
  unfold gridStop
  split_ifs with h
  · by_contra! H
    have h':Nat.find h=0:=by omega
    have hbad:¬good (Nat.find h) a:=(Nat.find_spec h).2
    rw [h'] at hbad
    exact hbad h0
  · exact hN
theorem gridStop_endpoint_bound (f:ℕ→ℕ) (a K N:ℕ) (D:ℤ) (hN:0<N)
    (h0:a≤f 0∧f 0<K) (hD:∀i<N,|(f (i+1):ℤ)-(f i:ℤ)|≤D):
    let j:=gridStop (fun i (_:Unit)=>a≤f i∧f i<K) N ()
    (a:ℤ)-D≤(f j:ℤ)∧(f j:ℤ)≤(K:ℤ)+D:=by
  dsimp only
  let good:=fun i (_:Unit)=>a≤f i∧f i<K
  let j:=gridStop good N ()
  change (a:ℤ)-D≤(f j:ℤ)∧(f j:ℤ)≤(K:ℤ)+D
  have hj:=gridStop_positive good N hN () h0
  have hprev:=gridStop_beforeGood good N () (j-1) (by omega)
  have hjN:=gridStop_le good N ()
  have H:=hD (j-1) (by omega)
  rw [show j-1+1=j by omega,abs_le] at H
  change a≤f (j-1)∧f (j-1)<K at hprev
  omega
#print axioms gridStop_beforeGood
#print axioms gridStop_exitOrEnd
#print axioms gridStop_positive
#print axioms gridStop_endpoint_bound
end
end ASEP1D

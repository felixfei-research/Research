import ASEP1DOrderPositionEnumeration
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem orderPosition_consecutive_count (η:ℤ→Bool) (hR:∀k:ℤ,∃x≥k,η x=true) (hL:∀k:ℤ,∃x≤k,η x=true) (j:ℤ):
    orderedIntervalCount (palmOccupation η) (orderPosition η j) (orderPosition η (j+1))=1:=by
  have ht:orderPosition η j<orderPosition η (j+1):=orderPosition_strictMono η (by omega)
  rw [intervalCount_right _ _ _ ht,Finset.Ioc_eq_cons_Ioo ht,Finset.sum_cons]
  have H:=orderPosition_occupied η hR hL (j+1)
  have H0:∑x∈Finset.Ioo (orderPosition η j) (orderPosition η (j+1)),occupationInt (palmOccupation η) x=0:=by
    apply Finset.sum_eq_zero;intro x hx
    obtain ⟨hj,hx'⟩:=Finset.mem_Ioo.mp hx
    simp [occupationInt,orderPosition_between_vacant η hR hL j x hj hx']
  rw [H0]
  simp [occupationInt,H]
theorem orderPosition_count (η:ℤ→Bool) (hR:∀k:ℤ,∃x≥k,η x=true) (hL:∀k:ℤ,∃x≤k,η x=true) (j:ℤ):
    orderedIntervalCount (palmOccupation η) 0 (orderPosition η j)=j:=by
  let f:=fun j:ℤ=>orderedIntervalCount (palmOccupation η) 0 (orderPosition η j)
  have h0:f 0=0:=by simp [f,orderPosition_zero,orderedIntervalCount_same]
  have hstep:∀j,f (j+1)=f j+1:=by
    intro j
    have H:=orderedIntervalCount_add (palmOccupation η) 0 (orderPosition η j) (orderPosition η (j+1))
    rw [orderPosition_consecutive_count η hR hL j] at H
    exact H.symm
  have hpos:∀n:ℕ,f n=n:=by
    intro n;induction n with
    | zero=>exact h0
    | succ n ih=>
      rw [Nat.cast_succ,hstep,ih]
  have hneg:∀n:ℕ,f (Int.negSucc n)=Int.negSucc n:=by
    intro n
    induction n with
    | zero=>
      have H:=hstep (-1)
      change f 0=f (-1)+1 at H
      rw [h0] at H
      change f (-1)= -1
      omega
    | succ n ih=>
      have H:=hstep (Int.negSucc (n+1))
      have he:Int.negSucc (n+1)+1=Int.negSucc n:=by omega
      rw [he,ih] at H
      omega
  cases j with
  | ofNat n=>exact hpos n
  | negSucc n=>exact hneg n
theorem orderPosition_relative_count (η:ℤ→Bool) (hR:∀k:ℤ,∃x≥k,η x=true) (hL:∀k:ℤ,∃x≤k,η x=true) (i j:ℤ):
    orderedIntervalCount (palmOccupation η) (orderPosition η i) (orderPosition η j)=j-i:=by
  have H:=orderedIntervalCount_add (palmOccupation η) 0 (orderPosition η i) (orderPosition η j)
  rw [orderPosition_count η hR hL i,orderPosition_count η hR hL j] at H
  omega
#print axioms orderPosition_consecutive_count
#print axioms orderPosition_count
#print axioms orderPosition_relative_count
end
end ASEP1D

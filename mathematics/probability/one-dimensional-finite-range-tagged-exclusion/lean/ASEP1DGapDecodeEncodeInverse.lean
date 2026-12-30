import ASEP1DGapDecodeInverse
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem gapPosition_decode_consecutive (g:ℤ→ℕ) (j:ℤ):
    orderedIntervalCount (palmOccupation (gapDecode g)) (gapPosition g j) (gapPosition g (j+1))=1:=by
  have ht:gapPosition g j<gapPosition g (j+1):=gapPosition_strictMono g (by omega)
  rw [intervalCount_right _ _ _ ht,Finset.Ioc_eq_cons_Ioo ht,Finset.sum_cons]
  have hX:palmOccupation (gapDecode g) (gapPosition g (j+1))=true:=(gapDecode_palm_iff g _).mpr ⟨_,rfl⟩
  have h0:∑x∈Finset.Ioo (gapPosition g j) (gapPosition g (j+1)),occupationInt (palmOccupation (gapDecode g)) x=0:=by
    apply Finset.sum_eq_zero;intro x hx
    obtain ⟨h1,h2⟩:=Finset.mem_Ioo.mp hx
    simp [occupationInt,gapPosition_between_decode_vacant g j x h1 h2]
  rw [h0]
  simp [occupationInt,hX]
theorem gapPosition_decode_count (g:ℤ→ℕ) (j:ℤ):
    orderedIntervalCount (palmOccupation (gapDecode g)) 0 (gapPosition g j)=j:=by
  let f:=fun j:ℤ=>orderedIntervalCount (palmOccupation (gapDecode g)) 0 (gapPosition g j)
  have h0:f 0=0:=by simp [f,gapPosition_zero,orderedIntervalCount_same]
  have hstep:∀j,f (j+1)=f j+1:=by
    intro j
    have H:=orderedIntervalCount_add (palmOccupation (gapDecode g)) 0 (gapPosition g j) (gapPosition g (j+1))
    rw [gapPosition_decode_consecutive g j] at H
    exact H.symm
  have hpos:∀n:ℕ,f n=n:=by
    intro n;induction n with
    | zero=>exact h0
    | succ n ih=>rw [Nat.cast_succ,hstep,ih]
  have hneg:∀n:ℕ,f (Int.negSucc n)=Int.negSucc n:=by
    intro n;induction n with
    | zero=>
      have H:=hstep (-1)
      change f 0=f (-1)+1 at H
      rw [h0] at H
      change f (-1)= -1
      omega
    | succ n ih=>
      have H:=hstep (Int.negSucc (n+1))
      rw [show Int.negSucc (n+1)+1=Int.negSucc n by omega,ih] at H
      omega
  cases j with
  | ofNat n=>exact hpos n
  | negSucc n=>exact hneg n
theorem orderPosition_decode (g:ℤ→ℕ) (j:ℤ):orderPosition (gapDecode g) j=gapPosition g j:=by
  have hη:=gapDecode_twoSided g
  obtain ⟨x,hx,hu⟩:=rootedLabel_unique (palmOccupation (gapDecode g)) 0 (by simp [palmOccupation]) (palmOccupation_twoSided _ hη) j
  exact (hu _ ⟨orderPosition_occupied _ hη.1 hη.2 j,orderPosition_count _ hη.1 hη.2 j⟩).trans
    (hu _ ⟨(gapDecode_palm_iff g _).mpr ⟨j,rfl⟩,gapPosition_decode_count g j⟩).symm
theorem gapSequence_decode (g:ℤ→ℕ):gapSequence (gapDecode g)=g:=by
  ext j
  have H:=orderPosition_step (gapDecode g) j
  rw [orderPosition_decode g j,orderPosition_decode g (j+1),gapPosition_step] at H
  omega
#print axioms gapPosition_decode_consecutive
#print axioms gapPosition_decode_count
#print axioms orderPosition_decode
#print axioms gapSequence_decode
end
end ASEP1D

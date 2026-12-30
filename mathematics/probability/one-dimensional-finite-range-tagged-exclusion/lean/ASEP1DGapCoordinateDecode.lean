import ASEP1DActualAmbientGapAdapted
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def gapPosition (g:ℤ→ℕ) (j:ℤ):ℤ:=
  match j with
  | .ofNat n=>∑i∈Finset.range n,((g (i:ℤ):ℤ)+1)
  | .negSucc n=> -(∑i∈Finset.range (n+1),((g (Int.negSucc i):ℤ)+1))
theorem gapPosition_zero (g:ℤ→ℕ):gapPosition g 0=0:=by simp [gapPosition]
theorem gapPosition_step (g:ℤ→ℕ) (j:ℤ):gapPosition g (j+1)-gapPosition g j=(g j:ℤ)+1:=by
  cases j with
  | ofNat n=>
    change (∑i∈Finset.range (n+1),((g (i:ℤ):ℤ)+1))-(∑i∈Finset.range n,((g (i:ℤ):ℤ)+1))=_
    rw [Finset.sum_range_succ,add_sub_cancel_left];rfl
  | negSucc n=>
    cases n with
    | zero=>
      rw [show Int.negSucc 0+1=0 by decide,gapPosition_zero]
      change 0- -(∑i∈Finset.range 1,((g (Int.negSucc i):ℤ)+1))=_
      simp
    | succ n=>
      change -(∑i∈Finset.range (n+1),((g (Int.negSucc i):ℤ)+1))- -(∑i∈Finset.range (n+1+1),((g (Int.negSucc i):ℤ)+1))=_
      have H:=Finset.sum_range_succ (fun i=>((g (Int.negSucc i):ℤ)+1)) (n+1)
      omega
theorem gapPosition_encode (η:ℤ→Bool) (j:ℤ):gapPosition (gapSequence η) j=orderPosition η j:=by
  have h0:gapPosition (gapSequence η) 0=orderPosition η 0:=by rw [gapPosition_zero,orderPosition_zero]
  have hstep:∀j,gapPosition (gapSequence η) (j+1)-gapPosition (gapSequence η) j=orderPosition η (j+1)-orderPosition η j:=by
    intro j;rw [gapPosition_step,orderPosition_step]
  have hpos:∀n:ℕ,gapPosition (gapSequence η) n=orderPosition η n:=by
    intro n;induction n with
    | zero=>exact h0
    | succ n ih=>have H:=hstep (n:ℤ);push_cast;omega
  have hneg:∀n:ℕ,gapPosition (gapSequence η) (Int.negSucc n)=orderPosition η (Int.negSucc n):=by
    intro n;induction n with
    | zero=>
      have H:=hstep (Int.negSucc 0)
      rw [show Int.negSucc 0+1=0 by decide,h0] at H
      omega
    | succ n ih=>
      have H:=hstep (Int.negSucc (n+1))
      rw [show Int.negSucc (n+1)+1=Int.negSucc n by omega] at H
      omega
  cases j with
  | ofNat n=>exact hpos n
  | negSucc n=>exact hneg n
theorem gapPosition_measurable (j:ℤ):Measurable (fun g:ℤ→ℕ=>gapPosition g j):=by
  cases j with
  | ofNat n=>
    unfold gapPosition
    apply Finset.measurable_sum;intro i _
    exact ((Measurable.of_discrete : Measurable fun x:ℕ=>(x:ℤ)).comp (measurable_pi_apply (i:ℤ))).add measurable_const
  | negSucc n=>
    unfold gapPosition
    apply Measurable.neg
    apply Finset.measurable_sum;intro i _
    exact ((Measurable.of_discrete : Measurable fun x:ℕ=>(x:ℤ)).comp (measurable_pi_apply (Int.negSucc i))).add measurable_const
def gapDecode (g:ℤ→ℕ) (x:ℤ):Bool:=if ∃j:ℤ,gapPosition g j=unsqueeze x then true else false
theorem gapDecode_measurable:Measurable gapDecode:=by
  apply measurable_pi_iff.mpr;intro x
  unfold gapDecode
  have h:MeasurableSet {g:ℤ→ℕ|∃j:ℤ,gapPosition g j=unsqueeze x}:=by
    rw [show {g:ℤ→ℕ|∃j:ℤ,gapPosition g j=unsqueeze x}=⋃j:ℤ,(fun g=>gapPosition g j)⁻¹'{unsqueeze x} from by ext g;simp]
    exact MeasurableSet.iUnion fun j=>(measurableSet_singleton _).preimage (gapPosition_measurable j)
  exact Measurable.ite h measurable_const measurable_const
theorem gapDecode_encode (η:ℤ→Bool) (hR:∀k:ℤ,∃x≥k,η x=true) (hL:∀k:ℤ,∃x≤k,η x=true):
    gapDecode (gapSequence η)=η:=by
  funext x
  have he:palmOccupation η (unsqueeze x)=η x:=by simp [palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze]
  unfold gapDecode
  simp_rw [gapPosition_encode]
  have H:=orderPosition_enumerates η hR hL (unsqueeze x)
  rw [he] at H
  split_ifs with h
  · obtain ⟨j,hj⟩:=h
    exact ((H.mpr ⟨j,hj,fun i hi=>(orderPosition_strictMono η).injective (hi.trans hj.symm)⟩)).symm
  · cases hx:η x
    · rfl
    · exfalso;apply h
      obtain ⟨j,hj,_⟩:=H.mp hx
      exact ⟨j,hj⟩
#print axioms gapPosition_zero
#print axioms gapPosition_step
#print axioms gapPosition_encode
#print axioms gapPosition_measurable
#print axioms gapDecode_measurable
#print axioms gapDecode_encode
end
end ASEP1D

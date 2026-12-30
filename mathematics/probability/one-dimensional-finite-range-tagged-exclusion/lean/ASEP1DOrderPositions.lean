import ASEP1DIntegerGapProduct
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def orderPosition (η:ℤ→Bool):ℤ→ℤ
  | .ofNat n=>scanStart η n
  | .negSucc n=> -scanStart (reflectConfig η) (n+1)
theorem orderPosition_zero (η:ℤ→Bool):orderPosition η 0=0:=rfl
theorem gapSequence_ofNat (η:ℤ→Bool) (n:ℕ):gapSequence η n=rightGapSequence η n:=rfl
theorem gapSequence_negSucc (η:ℤ→Bool) (n:ℕ):gapSequence η (Int.negSucc n)=leftGapSequence η n:=rfl
theorem orderPosition_step (η:ℤ→Bool) (j:ℤ):
    orderPosition η (j+1)-orderPosition η j=(gapSequence η j:ℤ)+1:=by
  cases j with
  | ofNat n=>
    change scanStart η (n+1)-scanStart η n=(rightGapSequence η n:ℤ)+1
    rw [scanStart_succ];ring
  | negSucc n=>
    cases n with
    | zero=>
      change scanStart η 0 - (-scanStart (reflectConfig η) 1)=(rightGapSequence (reflectConfig η) 0:ℤ)+1
      rw [scanStart_succ];simp [scanStart]
    | succ n=>
      change -scanStart (reflectConfig η) (n+1) - (-scanStart (reflectConfig η) (n+2))=(rightGapSequence (reflectConfig η) (n+1):ℤ)+1
      rw [scanStart_succ (reflectConfig η) (n+1)];ring
theorem orderPosition_strictMono (η:ℤ→Bool):StrictMono (orderPosition η):=by
  apply strictMono_int_of_lt_succ
  intro j
  have H:=orderPosition_step η j
  have H0:0≤(gapSequence η j:ℤ):=Int.ofNat_nonneg _
  omega
theorem orderPosition_measurable (j:ℤ):Measurable (fun η=>orderPosition η j):=by
  cases j with
  | ofNat n=>exact scanStart_measurable n
  | negSucc n=>exact ((scanStart_measurable (n+1)).comp reflectConfig_measurable).neg
theorem orderPosition_occupied (η:ℤ→Bool) (hR:∀k:ℤ,∃x≥k,η x=true) (hL:∀k:ℤ,∃x≤k,η x=true) (j:ℤ):
    palmOccupation η (orderPosition η j)=true:=by
  cases j with
  | ofNat n=>
    cases n with
    | zero=>simp [orderPosition,scanStart,palmOccupation]
    | succ n=>
      change palmOccupation η (scanStart η (n+1))=true
      have hp:0<scanStart η (n+1):=by simpa [scanStart] using (scanStart_strictMono η (show 0<n+1 by omega))
      rw [palmOccupation,if_neg (ne_of_gt hp),squeeze,if_pos hp,scanStart_succ]
      have H:=nextGap_spec η (scanStart η n) (hasNext_of_unbounded η hR _)
      change η (scanStart η n+(rightGapSequence η n:ℤ))=true at H
      have he:scanStart η n+(rightGapSequence η n:ℤ)+1-1=scanStart η n+(rightGapSequence η n:ℤ):=by omega
      rwa [he]
  | negSucc n=>
    change palmOccupation η (-scanStart (reflectConfig η) (n+1))=true
    have hp:0<scanStart (reflectConfig η) (n+1):=by
      have H:=scanStart_strictMono (reflectConfig η) (show 0<n+1 by omega)
      change scanStart (reflectConfig η) 0<scanStart (reflectConfig η) (n+1) at H
      simpa only [scanStart] using H
    rw [palmOccupation,if_neg (by omega),squeeze,if_neg (by omega),scanStart_succ]
    have H:=nextGap_spec (reflectConfig η) (scanStart (reflectConfig η) n) (hasNext_of_unbounded _ (reflect_rightUnbounded η hL) _)
    change η (reflectRaw (scanStart (reflectConfig η) n+(rightGapSequence (reflectConfig η) n:ℤ)))=true at H
    change η (-1-(scanStart (reflectConfig η) n+(rightGapSequence (reflectConfig η) n:ℤ)))=true at H
    convert H using 2 <;> omega
theorem orderPosition_between_vacant (η:ℤ→Bool) (hR:∀k:ℤ,∃x≥k,η x=true) (hL:∀k:ℤ,∃x≤k,η x=true)
    (j x:ℤ) (hj:orderPosition η j<x) (hx:x<orderPosition η (j+1)):
    palmOccupation η x=false:=by
  cases j with
  | ofNat n=>
    change scanStart η n<x at hj
    change x<scanStart η (n+1) at hx
    have hp0:0≤scanStart η n:=by
      have H:=(scanStart_strictMono η).monotone (Nat.zero_le n)
      simpa only [scanStart] using H
    have hp:0<x:=hp0.trans_lt hj
    rw [palmOccupation,if_neg (ne_of_gt hp),squeeze,if_pos hp]
    let k:ℕ:=(x-1-scanStart η n).toNat
    have hk:(k:ℤ)=x-1-scanStart η n:=Int.toNat_of_nonneg (by omega)
    have hlt:k<rightGapSequence η n:=by
      rw [scanStart_succ] at hx
      omega
    have H:=nextGap_min η (scanStart η n) (hasNext_of_unbounded η hR _) k hlt
    rwa [hk,show scanStart η n+(x-1-scanStart η n)=x-1 by omega] at H
  | negSucc n=>
    change -scanStart (reflectConfig η) (n+1)<x at hj
    have hx':x< -scanStart (reflectConfig η) n:=by
      cases n with
      | zero=>exact hx
      | succ n=>exact hx
    have hp:x<0:=by
      have H:0≤scanStart (reflectConfig η) n:=by have H:=(scanStart_strictMono (reflectConfig η)).monotone (Nat.zero_le n);simpa only [scanStart] using H
      omega
    rw [palmOccupation,if_neg (ne_of_lt hp),squeeze,if_neg (not_lt_of_ge hp.le)]
    let k:ℕ:=(-1-x-scanStart (reflectConfig η) n).toNat
    have hk:(k:ℤ)= -1-x-scanStart (reflectConfig η) n:=Int.toNat_of_nonneg (by omega)
    rw [scanStart_succ] at hj
    have hlt:k<rightGapSequence (reflectConfig η) n:=by omega
    have H:=nextGap_min (reflectConfig η) (scanStart (reflectConfig η) n) (hasNext_of_unbounded _ (reflect_rightUnbounded η hL) _) k hlt
    change η (-1-(scanStart (reflectConfig η) n+(k:ℤ)))=false at H
    rw [hk] at H
    convert H using 2 <;> omega
#print axioms orderPosition_zero
#print axioms gapSequence_ofNat
#print axioms gapSequence_negSucc
#print axioms orderPosition_step
#print axioms orderPosition_strictMono
#print axioms orderPosition_measurable
#print axioms orderPosition_occupied
#print axioms orderPosition_between_vacant
end
end ASEP1D

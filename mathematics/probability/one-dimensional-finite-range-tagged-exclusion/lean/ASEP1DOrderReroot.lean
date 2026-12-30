import ASEP1DOrderPositionRankCount
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def orderReroot (η:ℤ→Bool) (k:ℤ):ℤ→Bool:=fun x=>palmOccupation η (orderPosition η k+unsqueeze x)
theorem orderReroot_palm (η:ℤ→Bool) (k:ℤ) (hR:∀i:ℤ,∃x:ℤ,x ≥ i ∧ η x=true) (hL:∀i:ℤ,∃x:ℤ,x ≤ i ∧ η x=true) (x:ℤ):
    palmOccupation (orderReroot η k) x=palmOccupation η (orderPosition η k+x):=by
  by_cases hx:x=0
  · subst x;change true=palmOccupation η (orderPosition η k+0);rw [add_zero,orderPosition_occupied η hR hL k]
  · unfold palmOccupation
    rw [if_neg hx]
    change palmOccupation η (orderPosition η k+unsqueeze (squeeze x))=_
    rw [unsqueeze_squeeze x hx]
    rfl
theorem orderReroot_unboundedRight (η:ℤ→Bool) (k:ℤ) (hR:∀i:ℤ,∃x:ℤ,x ≥ i ∧ η x=true) (hL:∀i:ℤ,∃x:ℤ,x ≤ i ∧ η x=true):
    ∀i:ℤ,∃x:ℤ,x ≥ i ∧ orderReroot η k x=true:=by
  intro i
  obtain ⟨x,hx,hxocc⟩:=hR (max 0 (orderPosition η k+max 0 i+1))
  let y:=x+1-orderPosition η k
  have hY:0<y:=by unfold y;omega
  have hpos:0<x+1:=by omega
  refine ⟨y-1,by omega,?_⟩
  unfold orderReroot
  have he:unsqueeze (y-1)=y:=by unfold unsqueeze;rw [if_pos (by omega)];omega
  rw [he,show orderPosition η k+y=x+1 by unfold y;omega,palmOccupation,if_neg (ne_of_gt hpos),squeeze,if_pos hpos]
  simpa using hxocc
theorem orderReroot_unboundedLeft (η:ℤ→Bool) (k:ℤ) (hR:∀i:ℤ,∃x:ℤ,x ≥ i ∧ η x=true) (hL:∀i:ℤ,∃x:ℤ,x ≤ i ∧ η x=true):
    ∀i:ℤ,∃x:ℤ,x ≤ i ∧ orderReroot η k x=true:=by
  intro i
  obtain ⟨x,hx,hxocc⟩:=hL (min (-1) (orderPosition η k+min (-1) i))
  let y:=x-orderPosition η k
  have hy:y<0:=by unfold y;omega
  have hneg:x<0:=by omega
  refine ⟨y,by unfold y;omega,?_⟩
  unfold orderReroot
  rw [show unsqueeze y=y by unfold unsqueeze;rw [if_neg (not_le.mpr hy)],
     show orderPosition η k+y=x by unfold y;omega,palmOccupation,if_neg (ne_of_lt hneg),squeeze,if_neg (not_lt.mpr hneg.le)]
  exact hxocc
theorem orderedIntervalCount_translate (X a b:ℤ) (ζ:ℤ→Bool):
    orderedIntervalCount (fun x=>ζ (X+x)) a b=orderedIntervalCount ζ (X+a) (X+b):=by
  unfold orderedIntervalCount
  apply Finset.sum_bij (fun x _=>X+x)
  · intro x hx;simp only [Finset.mem_Ioc] at *;omega
  · intro x hx y hy he;omega
  · intro x hx;refine ⟨x-X,?_,by omega⟩;simp only [Finset.mem_Ioc] at *;omega
  · intro x hx
    congr 1
    unfold intervalCutWeight leftIndicator
    have h1:X+x≤X+a↔x≤a:=by omega
    have h2:X+x≤X+b↔x≤b:=by omega
    simp [h1,h2]
theorem orderPosition_reroot (η:ℤ→Bool) (k j:ℤ) (hR:∀i:ℤ,∃x:ℤ,x ≥ i ∧ η x=true) (hL:∀i:ℤ,∃x:ℤ,x ≤ i ∧ η x=true):
    orderPosition (orderReroot η k) j=orderPosition η (k+j)-orderPosition η k:=by
  let θ:=orderReroot η k
  have hR':∀i:ℤ,∃x:ℤ,x ≥ i ∧ θ x=true:=orderReroot_unboundedRight η k hR hL
  have hL':∀i:ℤ,∃x:ℤ,x ≤ i ∧ θ x=true:=orderReroot_unboundedLeft η k hR hL
  let x:=orderPosition η (k+j)-orderPosition η k
  have hx:palmOccupation θ x=true:=by
    unfold θ
    rw [orderReroot_palm η k hR hL,show orderPosition η k+x=orderPosition η (k+j) by unfold x;omega]
    exact orderPosition_occupied η hR hL _
  obtain ⟨i,hi,_⟩:∃!i:ℤ,orderPosition θ i=x:=(orderPosition_enumerates θ hR' hL' x).mp hx
  have hcount:orderedIntervalCount (palmOccupation θ) 0 x=j:=by
    have he:palmOccupation θ=fun x=>palmOccupation η (orderPosition η k+x):=funext fun x=>orderReroot_palm η k hR hL x
    rw [he,orderedIntervalCount_translate,add_zero,show orderPosition η k+x=orderPosition η (k+j) by unfold x;omega,
      orderPosition_relative_count η hR hL];ring
  rw [←hi,orderPosition_count θ hR' hL'] at hcount
  change orderPosition θ j=x
  rw [←hcount,hi]
theorem gapSequence_reroot (η:ℤ→Bool) (k j:ℤ) (hR:∀i:ℤ,∃x:ℤ,x ≥ i ∧ η x=true) (hL:∀i:ℤ,∃x:ℤ,x ≤ i ∧ η x=true):
    gapSequence (orderReroot η k) j=gapSequence η (k+j):=by
  have H:=orderPosition_step (orderReroot η k) j
  rw [orderPosition_reroot η k (j+1) hR hL,orderPosition_reroot η k j hR hL,←add_assoc] at H
  have H':=orderPosition_step η (k+j)
  omega
#print axioms orderReroot_palm
#print axioms orderReroot_unboundedRight
#print axioms orderReroot_unboundedLeft
#print axioms orderedIntervalCount_translate
#print axioms orderPosition_reroot
#print axioms gapSequence_reroot
end
end ASEP1D

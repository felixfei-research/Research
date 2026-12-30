import ASEP1DOrderArrowFiniteSupport
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def rootedEnv (ζ:ℤ→Bool) (X:ℤ):ℤ→Bool:=fun x=>ζ (X+unsqueeze x)
theorem rootedEnv_palm (ζ:ℤ→Bool) (X:ℤ) (h:ζ X=true) (x:ℤ):
    palmOccupation (rootedEnv ζ X) x=ζ (X+x):=by
  unfold palmOccupation rootedEnv
  by_cases hx:x=0
  · subst x;simp [h]
  · rw [if_neg hx,unsqueeze_squeeze x hx]
theorem rootedEnv_twoSided (ζ:ℤ→Bool) (X:ℤ) (h:labTwoSided ζ):labTwoSided (rootedEnv ζ X):=by
  constructor
  · intro k
    obtain ⟨x,hx,he⟩:=h.1 (X+max k 0+1)
    have hn:x-X≠0:=by omega
    refine ⟨squeeze (x-X),?_,?_⟩
    · unfold squeeze;rw [if_pos (by omega)];omega
    · unfold rootedEnv;rw [unsqueeze_squeeze _ hn,show X+(x-X)=x by omega,he]
  · intro k
    obtain ⟨x,hx,he⟩:=h.2 (X+min k (-1))
    have hn:x-X≠0:=by omega
    refine ⟨squeeze (x-X),?_,?_⟩
    · unfold squeeze;rw [if_neg (by omega)];omega
    · unfold rootedEnv;rw [unsqueeze_squeeze _ hn,show X+(x-X)=x by omega,he]
theorem rootedLabel_unique (ζ:ℤ→Bool) (X:ℤ) (hX:ζ X=true) (h:labTwoSided ζ) (j:ℤ):
    ∃!x:ℤ,ζ x=true∧orderedIntervalCount ζ X x=j:=by
  let η:=rootedEnv ζ X
  have hη:=rootedEnv_twoSided ζ X h
  let x:=X+orderPosition η j
  have hcount:=orderPosition_count η hη.1 hη.2 j
  have hP:palmOccupation η=fun x=>ζ (X+x):=funext fun x=>rootedEnv_palm ζ X hX x
  rw [hP,orderedIntervalCount_translate,add_zero] at hcount
  have hocc:=orderPosition_occupied η hη.1 hη.2 j
  rw [hP] at hocc
  refine ⟨x,⟨hocc,hcount⟩,?_⟩
  intro y hy
  have hocc':palmOccupation η (y-X)=true:=by rw [hP];change ζ (X+(y-X))=true;rw [show X+(y-X)=y by omega];exact hy.1
  obtain ⟨i,hi,_⟩:=(orderPosition_enumerates η hη.1 hη.2 _).mp hocc'
  have H:=orderPosition_count η hη.1 hη.2 i
  rw [hi,hP,orderedIntervalCount_translate,add_zero,show X+(y-X)=y by omega,hy.2] at H
  subst i
  unfold x;omega
theorem shiftedLabel_unique (ζ:ℤ→Bool) (X:ℤ) (hX:ζ X=true) (h:labTwoSided ζ) (k j:ℤ):
    ∃!x:ℤ,ζ x=true∧orderedIntervalCount ζ 0 x+k=j:=by
  obtain ⟨x,hx,hu⟩:=rootedLabel_unique ζ X hX h (j-k-orderedIntervalCount ζ 0 X)
  refine ⟨x,⟨hx.1,?_⟩,?_⟩
  · have H:=orderedIntervalCount_add ζ 0 X x
    omega
  · intro y hy
    apply hu y
    refine ⟨hy.1,?_⟩
    have H:=orderedIntervalCount_add ζ 0 X y
    omega
theorem ordinaryJump_twoSided (ζ:ℤ→Bool) (u v:ℤ) (h:labTwoSided ζ):
    labTwoSided (ordinaryJump ζ u v):=by
  apply labTwoSided_twoSiteReverse _ ζ u v h
  intro x hx hx';simp [ordinaryJump,hx,hx']
#print axioms rootedEnv_palm
#print axioms rootedEnv_twoSided
#print axioms rootedLabel_unique
#print axioms shiftedLabel_unique
#print axioms ordinaryJump_twoSided
end
end ASEP1D

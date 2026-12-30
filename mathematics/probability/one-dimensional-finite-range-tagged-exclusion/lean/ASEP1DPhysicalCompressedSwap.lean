import ASEP1DActualRankFunctionalBracketKV
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem compressedNeighbor_distance (i:ℤ):
    unsqueeze (i+1)-unsqueeze i=1 ∨ unsqueeze (i+1)-unsqueeze i=2:=by
  unfold unsqueeze
  split_ifs <;> omega
theorem compressedSwap_equal (i j:ℤ) (η:ℤ→Bool) (h:η i=η j):
    η∘Equiv.swap i j=η:=by
  funext x
  by_cases hi:x=i
  · subst x;simpa using h.symm
  · by_cases hj:x=j
    · subst x;simpa using h
    · simp [Equiv.swap_apply_of_ne_of_ne hi hj]
theorem compressedNeighbor_square (i:ℤ) (F:(ℤ→Bool)→ℝ) (η:ℤ→Bool):
    (F (η∘Equiv.swap i (i+1))-F η)^2 =
      (F (markedArrowUpdate (unsqueeze i) (unsqueeze (i+1)-unsqueeze i) η)-F η)^2+
      (F (markedArrowUpdate (unsqueeze (i+1)) (unsqueeze i-unsqueeze (i+1)) η)-F η)^2:=by
  let u:=unsqueeze i
  let v:=unsqueeze (i+1)
  have hu:u≠0:=unsqueeze_nonzero _
  have hv:v≠0:=unsqueeze_nonzero _
  have hU:squeeze u=i:=squeeze_unsqueeze _
  have hV:squeeze v=i+1:=squeeze_unsqueeze _
  have h1:u+(v-u)=v:=by ring
  have h2:v+(u-v)=u:=by ring
  have h3:¬(u=0∨u= -(v-u)):=by omega
  have h4:¬(v=0∨v= -(u-v)):=by omega
  change _=(F (markedArrowUpdate u (v-u) η)-F η)^2+(F (markedArrowUpdate v (u-v) η)-F η)^2
  rw [markedArrowUpdate,if_neg hu,markedArrowUpdate,if_neg hv]
  unfold bulkUpdate
  simp only [bulkGate,if_neg h3,if_neg h4,h1,h2,hU,hV]
  cases a:η i <;> cases b:η (i+1)
  · rw [compressedSwap_equal i (i+1) η (a.trans b.symm)]
    simp [a,b]
  · simp [a,b,Equiv.swap_comm,Function.comp_def]
  · simp [a,b,Function.comp_def]
  · rw [compressedSwap_equal i (i+1) η (a.trans b.symm)]
    simp [a,b]
#print axioms compressedNeighbor_distance
#print axioms compressedSwap_equal
#print axioms compressedNeighbor_square
end
end ASEP1D

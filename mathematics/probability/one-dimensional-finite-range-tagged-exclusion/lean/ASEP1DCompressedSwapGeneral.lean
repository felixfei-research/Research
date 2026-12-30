import ASEP1DGeneralRankLocalEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
theorem compressedSwap_square_general (i j:ℤ) (F:(ℤ→Bool)→ℝ) (η:ℤ→Bool):
    (F (η∘Equiv.swap i j)-F η)^2 =
      (F (markedArrowUpdate (unsqueeze i) (unsqueeze j-unsqueeze i) η)-F η)^2+
      (F (markedArrowUpdate (unsqueeze j) (unsqueeze i-unsqueeze j) η)-F η)^2:=by
  let u:=unsqueeze i
  let v:=unsqueeze j
  have hu:u≠0:=unsqueeze_nonzero _
  have hv:v≠0:=unsqueeze_nonzero _
  have hU:squeeze u=i:=squeeze_unsqueeze _
  have hV:squeeze v=j:=squeeze_unsqueeze _
  have h1:u+(v-u)=v:=by ring
  have h2:v+(u-v)=u:=by ring
  have h3:¬(u=0∨u= -(v-u)):=by omega
  have h4:¬(v=0∨v= -(u-v)):=by omega
  change _=(F (markedArrowUpdate u (v-u) η)-F η)^2+(F (markedArrowUpdate v (u-v) η)-F η)^2
  rw [markedArrowUpdate,if_neg hu,markedArrowUpdate,if_neg hv]
  unfold bulkUpdate
  simp only [bulkGate,if_neg h3,if_neg h4,h1,h2,hU,hV]
  cases a:η i <;> cases b:η j
  · rw [compressedSwap_equal i j η (a.trans b.symm)]
    simp [a,b]
  · simp [a,b,Equiv.swap_comm,Function.comp_def]
  · simp [a,b,Function.comp_def]
  · rw [compressedSwap_equal i j η (a.trans b.symm)]
    simp [a,b]
#print axioms compressedSwap_square_general
end
end ASEP1D

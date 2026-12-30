import ASEP1DTaggedVacancyLoopLeft
import ASEP1DPalmPermutation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem physicalTagIndex_inverse (z x:ℤ) (hz:z≠0):physicalTagIndex (-z) (physicalTagIndex z x)=x:=by
  unfold physicalTagIndex
  have hx:=unsqueeze_nonzero x
  let y:=if unsqueeze x= -z then z else unsqueeze x+z
  have hy:y≠0:=by unfold y;split_ifs<;>omega
  change squeeze (if unsqueeze (squeeze y)= - -z then -z else unsqueeze (squeeze y)+ -z)=x
  rw [unsqueeze_squeeze y hy,neg_neg]
  by_cases H:unsqueeze x= -z
  · have he:y=z:=if_pos H
    rw [he,if_pos rfl,←H,squeeze_unsqueeze]
  · have he:y=unsqueeze x+z:=if_neg H
    have hn:y≠z:=by omega
    rw [if_neg hn,he,show unsqueeze x+z+ -z=unsqueeze x by omega,squeeze_unsqueeze]
def taggedArrowPermutation (z:ℤ) (hz:z≠0):ℤ≃ℤ where
  toFun:=physicalTagIndex z
  invFun:=physicalTagIndex (-z)
  left_inv:=fun x=>physicalTagIndex_inverse z x hz
  right_inv:=fun x=>by simpa using physicalTagIndex_inverse (-z) x (neg_ne_zero.mpr hz)
theorem tagUpdate_gatedPerm (z:ℤ) (hz:z≠0) (η:ℤ→Bool) (h:η (squeeze z)=false):
    tagUpdate z η=η ∘ taggedArrowPermutation z hz:=by ext x;simp [tagUpdate,h,taggedArrowPermutation]
theorem bulkUpdate_gatedPerm (z u:ℤ) (η:ℤ→Bool) (h:bulkGate z u η=true):
    bulkUpdate z u η=η ∘ Equiv.swap (squeeze u) (squeeze (u+z)):=by ext x;simp [bulkUpdate,h]
#print axioms physicalTagIndex_inverse
#print axioms tagUpdate_gatedPerm
#print axioms bulkUpdate_gatedPerm
end
end ASEP1D

import ASEPFiniteRangeLocalArrowBranches
import TaggedFiniteRangeRankFlux
open Classical Finset BigOperators MeasureTheory Set
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def lineSite (x:ℤ):Site := (x,0)
def lineConfig (η:Site→Bool):ℤ→Bool := fun x=>η (lineSite x)
def squeeze (x:ℤ):ℤ := if 0<x then x-1 else x
def unsqueeze (x:ℤ):ℤ := if 0≤x then x+1 else x
theorem lineSite_injective : Function.Injective lineSite := fun _ _ h=>congrArg Prod.fst h
theorem squeeze_line (x:ℤ):squeezeSite (lineSite x)=lineSite (squeeze x):=by
  simp [squeezeSite,lineSite,squeeze]; split_ifs <;> rfl
theorem unsqueeze_line (x:ℤ):unSqueezeSite (lineSite x)=lineSite (unsqueeze x):=by
  simp [unSqueezeSite,lineSite,unsqueeze]; split_ifs <;> rfl
theorem unsqueeze_nonzero (x:ℤ):unsqueeze x≠0:=by
  unfold unsqueeze;split_ifs <;> omega
theorem squeeze_unsqueeze (x:ℤ):squeeze (unsqueeze x)=x:=by
  apply lineSite_injective
  rw [←squeeze_line,←unsqueeze_line,squeeze_unSqueeze]
theorem unsqueeze_squeeze (x:ℤ) (hx:x≠0):unsqueeze (squeeze x)=x:=by
  apply lineSite_injective
  rw [←unsqueeze_line,←squeeze_line,unSqueeze_squeeze]
  simpa [lineSite,Prod.mk.injEq] using hx
def palmOccupation (η:ℤ→Bool) (x:ℤ):Bool:=if x=0 then true else η (squeeze x)
def physicalTagIndex (z x:ℤ):ℤ:=squeeze (if unsqueeze x= -z then z else unsqueeze x+z)
theorem physicalTagIndex_line (z x:ℤ) (hz:z≠0):
    asepFiniteRangePalmEquiv (lineSite z) (lineSite x)=lineSite (physicalTagIndex z x):=by
  have h:lineSite z≠0:=by simpa [lineSite,Prod.mk.injEq] using hz
  unfold asepFiniteRangePalmEquiv
  rw [dif_pos h]
  change actualPalmSqueezedSiteShift (lineSite z) (lineSite x)=_
  unfold actualPalmSqueezedSiteShift
  rw [unsqueeze_line]
  unfold physicalTagIndex
  rw [←squeeze_line]
  unfold physicalPalmSiteShift lineSite
  simp only [Prod.mk.injEq,neg_zero,add_zero,true_and,and_true]
  split_ifs <;> rfl
theorem tag_gate_line (z:ℤ) (η:Site→Bool):
    asepFiniteRangeArrowGate (lineSite z,none) η= !(lineConfig η (squeeze z)):=by
  simp [asepFiniteRangeArrowGate,lineConfig,squeeze_line]
theorem tag_update_line (z:ℤ) (hz:z≠0) (η:Site→Bool):
    lineConfig (asepFiniteRangeArrowUpdate (lineSite z,none) η)=
    fun x=>if !(lineConfig η (squeeze z)) then lineConfig η (physicalTagIndex z x) else lineConfig η x:=by
  funext x
  change asepFiniteRangeArrowUpdate (lineSite z,none) η (lineSite x)=_
  unfold asepFiniteRangeArrowUpdate
  rw [tag_gate_line]
  split_ifs
  · simp [asepFiniteRangeArrowPermutation,physicalTagIndex_line z x hz,lineConfig]
  · rfl
theorem lineConfig_measurable : Measurable lineConfig :=
  measurable_pi_iff.mpr fun x=>measurable_pi_apply (lineSite x)
#print axioms lineSite_injective
#print axioms squeeze_line
#print axioms unsqueeze_line
#print axioms unsqueeze_nonzero
#print axioms squeeze_unsqueeze
#print axioms unsqueeze_squeeze
#print axioms physicalTagIndex_line
#print axioms tag_gate_line
#print axioms tag_update_line
#print axioms lineConfig_measurable
end
end ASEP1D

import ASEP1DPhysicalLine
open Classical Finset BigOperators MeasureTheory Set
open ASEPTwoPin
namespace ASEP1D
noncomputable section
theorem line_add (x z:ℤ):lineSite (x+z)=lineSite x+lineSite z:=rfl
theorem line_neg (z:ℤ):lineSite (-z)= -lineSite z:=rfl
def bulkGate (z x:ℤ) (η:ℤ→Bool):Bool:=
  if x=0∨x= -z then false else η (squeeze x) && !(η (squeeze (x+z)))
theorem bulkGate_line (z x:ℤ) (η:Site→Bool):
    asepFiniteRangeArrowGate (lineSite z,some (lineSite x)) η=bulkGate z x (lineConfig η):=by
  simp only [asepFiniteRangeArrowGate,actualPalmBulkGate,bulkGate,lineConfig,←line_add,←line_neg,squeeze_line]
  simp [lineSite,Prod.mk.injEq]
theorem swap_line (a b x:ℤ):
    Equiv.swap (lineSite a) (lineSite b) (lineSite x)=lineSite (Equiv.swap a b x):=by
  by_cases h:x=a
  · subst x; simp
  · by_cases h2:x=b
    · subst x; simp
    · rw [Equiv.swap_apply_of_ne_of_ne h h2,Equiv.swap_apply_of_ne_of_ne (fun he=>h (lineSite_injective he)) (fun he=>h2 (lineSite_injective he))]
def bulkUpdate (z x:ℤ) (η:ℤ→Bool):ℤ→Bool:=
  fun y=>if bulkGate z x η then η (Equiv.swap (squeeze x) (squeeze (x+z)) y) else η y
theorem bulk_update_line (z x:ℤ) (η:Site→Bool):
    lineConfig (asepFiniteRangeArrowUpdate (lineSite z,some (lineSite x)) η)=bulkUpdate z x (lineConfig η):=by
  funext y
  change asepFiniteRangeArrowUpdate (lineSite z,some (lineSite x)) η (lineSite y)=_
  unfold asepFiniteRangeArrowUpdate bulkUpdate
  rw [bulkGate_line]
  split_ifs
  · simp [asepFiniteRangeArrowPermutation,←line_add,squeeze_line,swap_line,lineConfig]
  · rfl
theorem squeeze_offline (x y:ℤ) (hy:y≠0):squeezeSite (x,y)=(x,y):=by
  simp [squeezeSite,hy]
theorem bulk_update_offline (z x y:ℤ) (hy:y≠0) (η:Site→Bool):
    lineConfig (asepFiniteRangeArrowUpdate (lineSite z,some (x,y)) η)=lineConfig η:=by
  funext w
  change asepFiniteRangeArrowUpdate (lineSite z,some (x,y)) η (lineSite w)=η (lineSite w)
  unfold asepFiniteRangeArrowUpdate
  split_ifs
  · change η (Equiv.swap (squeezeSite (x,y)) (squeezeSite ((x,y)+lineSite z)) (lineSite w))=_
    rw [squeeze_offline x y hy,show (x,y)+lineSite z=(x+z,y) by simp [lineSite],squeeze_offline _ _ hy]
    rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [lineSite,hy,Ne.symm hy]
  · rfl
#print axioms line_add
#print axioms line_neg
#print axioms bulkGate_line
#print axioms swap_line
#print axioms bulk_update_line
#print axioms squeeze_offline
#print axioms bulk_update_offline
end
end ASEP1D

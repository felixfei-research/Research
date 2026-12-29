import ASEPFiniteRangeCycleExpectationSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeAbsoluteArrowMark (b x y:Site):ASEPFiniteRangeArrowMark:=
  (y-x,if x=b then none else some (x-b))

theorem asepFiniteRangeAbsoluteArrowUpdateExact (f:ActualPalmObservable) (b x y:Site) (hxy:x≠y) (η:Site→Bool):
    asepFiniteRangeAbsoluteArrowIncrement f b x y η=
      f (asepFiniteRangeArrowUpdate (asepFiniteRangeAbsoluteArrowMark b x y) η)-f η:=by
  unfold asepFiniteRangeAbsoluteArrowIncrement asepFiniteRangeAbsoluteArrowMark asepFiniteRangeArrowUpdate
  by_cases hx:x=b
  · subst x
    rw [if_neg (Ne.symm hxy),if_pos rfl,if_pos rfl]
    unfold asepFiniteRangeArrowGate asepFiniteRangeArrowPermutation
    dsimp only
    cases H:η (squeezeSite (y-b)) <;> simp [H]
  · simp only [if_neg hx]
    unfold asepFiniteRangeArrowGate asepFiniteRangeArrowPermutation actualPalmBulkGate
    dsimp only
    have h0:x-b≠0:=sub_ne_zero.mpr hx
    have he:x-b+(y-x)=y-b:=by abel
    by_cases hy:y=b
    · have h:x-b= -(y-x):=by rw [hy];abel
      rw [if_pos hy,if_pos (Or.inr h)]
      simp
    · have h1:x-b≠ -(y-x):=by
        intro H
        apply hy
        have H':x-b+(y-x)=0:=by rw [H,neg_add_cancel]
        rw [he] at H'
        exact sub_eq_zero.mp H'
      rw [if_neg hy,if_neg (show ¬(x-b=0∨x-b= -(y-x)) from not_or.mpr ⟨h0,h1⟩),he]
      cases hX:η (squeezeSite (x-b)) <;> cases hY:η (squeezeSite (y-b)) <;> simp [hX,hY]

theorem asepFiniteRangeAbsoluteArrowIncrementOutside (V:Finset Site) (F:ActualPalmObservable)
    (hF:actualPalmObservableSupport V F) (b x y:Site) (hxy:x≠y) (hx:x≠b)
    (h:x-b∉actualPalmBulkAffectedSites V (y-x)) (η:Site→Bool):
    asepFiniteRangeAbsoluteArrowIncrement F b x y η=0:=by
  rw [asepFiniteRangeAbsoluteArrowUpdateExact F b x y hxy]
  unfold asepFiniteRangeAbsoluteArrowMark
  rw [if_neg hx]
  exact asepFiniteRangeBulkArrowOutsideSupport V F hF _ _ h η

#print axioms asepFiniteRangeAbsoluteArrowUpdateExact
#print axioms asepFiniteRangeAbsoluteArrowIncrementOutside
end
end ASEPTwoPin

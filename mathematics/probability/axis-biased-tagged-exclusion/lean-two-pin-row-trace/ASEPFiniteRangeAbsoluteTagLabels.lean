import ASEPFiniteRangeNeutralCycleSpan
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeAbsoluteTagLabels (a:Site) (η:Site→Bool) (x:Site):Fin 3:=
  if x=a then 2 else if η (squeezeSite (x-a)) then 1 else 0

theorem asepFiniteRangeAbsoluteTagLabelsTag (a x:Site) (η:Site→Bool):
    asepFiniteRangeAbsoluteTagLabels a η x=2↔x=a:=by
  unfold asepFiniteRangeAbsoluteTagLabels
  by_cases h:x=a <;> simp [h]
  split_ifs <;> decide

theorem asepFiniteRangeAbsoluteTagLabelsVacancy (a x:Site) (η:Site→Bool) (hx:x≠a):
    asepFiniteRangeAbsoluteTagLabels a η x=0↔η (squeezeSite (x-a))=false:=by
  simp only [asepFiniteRangeAbsoluteTagLabels,if_neg hx]
  cases h:η (squeezeSite (x-a)) <;> simp [h]

theorem asepFiniteRangeAbsoluteTagLabelsPullback (a b:Site) (η:Site→Bool) (π:Equiv.Perm Site)
    (hπ:π b=a):
    asepFiniteRangeAbsoluteTagLabels b (η∘asepFiniteRangeRelativePullback a b π)=
      asepFiniteRangeAbsoluteTagLabels a η∘π:=by
  funext x
  by_cases hx:x=b
  · subst x
    simp [asepFiniteRangeAbsoluteTagLabels,hπ]
  · have hxx:π x≠a:=fun h=>hx (π.injective (h.trans hπ.symm))
    have hz:x-b≠0:=sub_ne_zero.mpr hx
    simp only [asepFiniteRangeAbsoluteTagLabels,if_neg hx,Function.comp_apply,if_neg hxx]
    unfold asepFiniteRangeRelativePullback
    simp only [unSqueeze_squeeze _ hz,show b+(x-b)=x by abel]

theorem asepFiniteRangeAbsoluteTagLabelsInjective (a:Site):
    Function.Injective (asepFiniteRangeAbsoluteTagLabels a):=by
  intro η θ h
  funext x
  have hx:a+unSqueezeSite x≠a:=by
    intro H
    exact asepUnSqueezeNonzero x (add_left_cancel (show a+unSqueezeSite x=a+0 by simpa using H))
  have H:=congrFun h (a+unSqueezeSite x)
  simp only [asepFiniteRangeAbsoluteTagLabels,if_neg hx] at H
  rw [show a+unSqueezeSite x-a=unSqueezeSite x by abel,squeeze_unSqueeze] at H
  cases hη:η x <;> cases hθ:θ x <;> simp_all

#print axioms asepFiniteRangeAbsoluteTagLabelsTag
#print axioms asepFiniteRangeAbsoluteTagLabelsVacancy
#print axioms asepFiniteRangeAbsoluteTagLabelsPullback
#print axioms asepFiniteRangeAbsoluteTagLabelsInjective
end
end ASEPTwoPin

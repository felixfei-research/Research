import ASEPFiniteRangeCycleTagCardOne
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeAbsoluteTagDecode (a:Site) (L:Site→Fin 3) (x:Site):Bool:=
  decide (L (a+unSqueezeSite x)=1)

theorem asepFiniteRangeAbsoluteTagDecodeEncode (a:Site) (η:Site→Bool):
    asepFiniteRangeAbsoluteTagDecode a (asepFiniteRangeAbsoluteTagLabels a η)=η:=by
  funext x
  have hx:a+unSqueezeSite x≠a:=by
    intro H
    exact asepUnSqueezeNonzero x (add_left_cancel (show a+unSqueezeSite x=a+0 by simpa using H))
  unfold asepFiniteRangeAbsoluteTagDecode asepFiniteRangeAbsoluteTagLabels
  simp only [if_neg hx,show a+unSqueezeSite x-a=unSqueezeSite x by abel,squeeze_unSqueeze]
  cases h:η x <;> simp [h]

theorem asepFiniteRangeAbsoluteTagEncodeDecode (a:Site) (L:Site→Fin 3)
    (hL:∀x,L x=2↔x=a):
    asepFiniteRangeAbsoluteTagLabels a (asepFiniteRangeAbsoluteTagDecode a L)=L:=by
  funext x
  by_cases hx:x=a
  · subst x; simp [asepFiniteRangeAbsoluteTagLabels,(hL a).mpr rfl]
  unfold asepFiniteRangeAbsoluteTagLabels asepFiniteRangeAbsoluteTagDecode
  simp only [if_neg hx,unSqueeze_squeeze _ (sub_ne_zero.mpr hx),show a+(x-a)=x by abel]
  have H:L x≠2:=fun h=>hx ((hL x).mp h)
  generalize he:L x=k at H ⊢
  fin_cases k <;> simp_all

theorem asepFiniteRangeAbsoluteTagDecodePullback (a b:Site) (L:Site→Fin 3) (π:Equiv.Perm Site)
    (hπ:π b=a) (hL:∀x,L x=2↔x=a):
    asepFiniteRangeAbsoluteTagDecode b (L∘π)=asepFiniteRangeAbsoluteTagDecode a L∘asepFiniteRangeRelativePullback a b π:=by
  have H:=asepFiniteRangeAbsoluteTagLabelsPullback a b (asepFiniteRangeAbsoluteTagDecode a L) π hπ
  rw [asepFiniteRangeAbsoluteTagEncodeDecode a L hL] at H
  have H1:=congrArg (asepFiniteRangeAbsoluteTagDecode b) H
  rw [asepFiniteRangeAbsoluteTagDecodeEncode] at H1
  exact H1.symm

#print axioms asepFiniteRangeAbsoluteTagDecodeEncode
#print axioms asepFiniteRangeAbsoluteTagEncodeDecode
#print axioms asepFiniteRangeAbsoluteTagDecodePullback
end
end ASEPTwoPin

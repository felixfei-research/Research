import ASEPFiniteRangePuncturedRayInvariant
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeBulkArrowSwapDifference (F:ActualPalmObservable) (z:Site) (hz:z≠0) (x:Site)
    (hx:x≠0) (hy:x+z≠0) (η:Site→Bool):
    let a:=squeezeSite x
    let b:=squeezeSite (x+z)
    let e:=Equiv.swap a b
    let D:=fun ζ=>F (asepFiniteRangeArrowUpdate (z,some x) ζ)-F ζ
    F (η∘e)-F η=D η-D (η∘e):=by
  dsimp only
  let a:=squeezeSite x
  let b:=squeezeSite (x+z)
  let e:=Equiv.swap a b
  have hab:a≠b:=by
    intro h
    have he:=congrArg unSqueezeSite h
    have he':x=x+z:=by simpa [a,b,unSqueeze_squeeze x hx,unSqueeze_squeeze (x+z) hy] using he
    exact hz (add_left_cancel (show x+z=x+0 by simpa using he'.symm))
  have hneq:x≠-z:=fun h=>hy (by change x+z=0;rw [h,neg_add_cancel])
  have hep:(η∘e)∘e=η:=by
    funext y
    change η (e (e y))=η y
    rw [Equiv.swap_apply_self]
  unfold asepFiniteRangeArrowUpdate asepFiniteRangeArrowGate asepFiniteRangeArrowPermutation actualPalmBulkGate
  simp only [Prod.fst,Prod.snd,hx,hneq,or_self,if_false]
  change F (η∘e)-F η=
    (F (if η a && !(η b) then η∘e else η)-F η)-
    (F (if (η∘e) a && !((η∘e) b) then (η∘e)∘e else η∘e)-F (η∘e))
  simp only [Function.comp_apply,hep]
  change _=(F (if η a && !(η b) then η∘e else η)-F η)-
    (F (if η (e a) && !(η (e b)) then η else η∘e)-F (η∘e))
  rw [show e a=b from Equiv.swap_apply_left _ _,show e b=a from Equiv.swap_apply_right _ _]
  have hsame (h:η a=η b):η∘e=η:=by
    funext y
    change η (Equiv.swap a b y)=η y
    by_cases hy:y=a
    · subst y;rw [Equiv.swap_apply_left];exact h.symm
    · by_cases hy':y=b
      · subst y;rw [Equiv.swap_apply_right];exact h
      · rw [Equiv.swap_apply_of_ne_of_ne hy hy']
  cases ha:η a <;> cases hb:η b
  · rw [hsame (by rw [ha,hb])];simp [ha,hb]
  · simp [ha,hb]
  · simp [ha,hb]
  · rw [hsame (by rw [ha,hb])];simp [ha,hb]


#print axioms asepFiniteRangeBulkArrowSwapDifference
end
end ASEPTwoPin

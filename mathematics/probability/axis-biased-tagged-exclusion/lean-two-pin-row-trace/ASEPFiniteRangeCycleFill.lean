import ASEPFiniteRangeAbsoluteTagDecode
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeCycleFill {ι:Type*} (v:ι↪Site) (a:ASEPFiniteRangeCycleState ι) (L:Site→Fin 3) (x:Site):Fin 3:=
  if h:∃i,v i=x then a h.choose else L x

theorem asepFiniteRangeCycleFillVertex {ι:Type*} (v:ι↪Site) (a:ASEPFiniteRangeCycleState ι) (L:Site→Fin 3) (j:ι):
    asepFiniteRangeCycleFill v a L (v j)=a j:=by
  unfold asepFiniteRangeCycleFill
  have h:∃i,v i=v j:=⟨j,rfl⟩
  rw [dif_pos h,v.injective h.choose_spec]

theorem asepFiniteRangeCycleFillOutside {ι:Type*} (v:ι↪Site) (a:ASEPFiniteRangeCycleState ι) (L:Site→Fin 3) (x:Site)
    (hx:¬∃i,v i=x):
    asepFiniteRangeCycleFill v a L x=L x:=dif_neg hx

theorem asepFiniteRangeCycleFillSwap {ι:Type*} [DecidableEq ι] (v:ι↪Site) (a:ASEPFiniteRangeCycleState ι)
    (L:Site→Fin 3) (e:ι≃ι) (i:ι):
    asepFiniteRangeCycleFill v (asepFiniteRangeCycleSwap e i a) L=
      asepFiniteRangeCycleFill v a L∘Equiv.swap (v i) (v (e i)):=by
  funext x
  by_cases hx:∃j,v j=x
  · obtain ⟨j,rfl⟩:=hx
    rw [asepFiniteRangeCycleFillVertex,Function.comp_apply,asepFiniteRangeCycleAbsoluteSwapComm,asepFiniteRangeCycleFillVertex]
    rfl
  · have h1:x≠v i:=fun H=>hx ⟨i,H.symm⟩
    have h2:x≠v (e i):=fun H=>hx ⟨e i,H.symm⟩
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h1 h2,asepFiniteRangeCycleFillOutside _ _ _ _ hx,
      asepFiniteRangeCycleFillOutside _ _ _ _ hx]

theorem asepFiniteRangeCycleFillInsideUniqueTag {ι:Type*} [Fintype ι] (v:ι↪Site)
    (a:ASEPFiniteRangeCycleState ι) (L:Site→Fin 3)
    (ha:(asepFiniteRangeCycleTagIndices a).card=1) (hL:∀x,L x≠2):
    ∀x,asepFiniteRangeCycleFill v a L x=2↔x=v (asepFiniteRangeCycleTagIndex a ha):=by
  intro x
  by_cases hx:∃j,v j=x
  · obtain ⟨j,rfl⟩:=hx
    rw [asepFiniteRangeCycleFillVertex,asepFiniteRangeCycleTagIndexExact a ha]
    exact ⟨fun h=>congrArg v h,fun h=>v.injective h⟩
  · rw [asepFiniteRangeCycleFillOutside _ _ _ _ hx]
    exact ⟨fun h=>(hL x h).elim,fun h=>(hx ⟨_,h.symm⟩).elim⟩

theorem asepFiniteRangeCycleFillOutsideUniqueTag {ι:Type*} (v:ι↪Site)
    (a:ASEPFiniteRangeCycleState ι) (L:Site→Fin 3) (b:Site)
    (ha:∀i,a i≠2) (hb:¬∃i,v i=b) (hL:∀x,L x=2↔x=b):
    ∀x,asepFiniteRangeCycleFill v a L x=2↔x=b:=by
  intro x
  by_cases hx:∃j,v j=x
  · obtain ⟨j,rfl⟩:=hx
    rw [asepFiniteRangeCycleFillVertex]
    exact ⟨fun h=>(ha j h).elim,fun h=>(hb ⟨j,h⟩).elim⟩
  · rw [asepFiniteRangeCycleFillOutside _ _ _ _ hx,hL]

#print axioms asepFiniteRangeCycleFillVertex
#print axioms asepFiniteRangeCycleFillSwap
#print axioms asepFiniteRangeCycleFillInsideUniqueTag
#print axioms asepFiniteRangeCycleFillOutsideUniqueTag
end
end ASEPTwoPin

import ASEPFiniteRangeCycleFill
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeCycleFillInsideTagUpdate {ι:Type*} [Fintype ι] [DecidableEq ι] (v:ι↪Site)
    (a:ASEPFiniteRangeCycleState ι) (L:Site→Fin 3) (e:ι≃ι) (i:ι)
    (ha:(asepFiniteRangeCycleTagIndices a).card=1)
    (hb:(asepFiniteRangeCycleTagIndices (asepFiniteRangeCycleSwap e i a)).card=1)
    (hL:∀x,L x≠2) (hAct:asepFiniteRangeCycleActive e i a):
    let t:=asepFiniteRangeCycleTagIndex a ha
    let t':=asepFiniteRangeCycleTagIndex (asepFiniteRangeCycleSwap e i a) hb
    let η:=asepFiniteRangeAbsoluteTagDecode (v t) (asepFiniteRangeCycleFill v a L)
    let η':=asepFiniteRangeAbsoluteTagDecode (v t') (asepFiniteRangeCycleFill v (asepFiniteRangeCycleSwap e i a) L)
    if t=i then
      t'=e i∧η'=η∘asepFiniteRangePalmEquiv (v (e i)-v i)
    else
      t'=t∧η'=η∘Equiv.swap (squeezeSite (v i-v t)) (squeezeSite (v (e i)-v t)):=by
  dsimp only
  let t:=asepFiniteRangeCycleTagIndex a ha
  let t':=asepFiniteRangeCycleTagIndex (asepFiniteRangeCycleSwap e i a) hb
  have ht:t'=Equiv.swap i (e i) t:=asepFiniteRangeCycleTagIndexSwap e i a ha hb
  have ht2:t≠e i:=by
    intro he
    have H: a (e i)=2:=(asepFiniteRangeCycleTagIndexExact a ha _).mpr he.symm
    rw [hAct.2] at H; contradiction
  have hn:i≠e i:=by intro H;exact hAct.1 (H.symm ▸ hAct.2)
  have Hfill:=asepFiniteRangeCycleFillInsideUniqueTag v a L ha hL
  change (if t=i then t'=e i∧_ else t'=t∧_)
  by_cases h:t=i
  · rw [if_pos h]
    have ht':t'=e i:=by rw [ht,h,Equiv.swap_apply_left]
    refine ⟨ht',?_⟩
    change asepFiniteRangeAbsoluteTagDecode (v t') (asepFiniteRangeCycleFill v (asepFiniteRangeCycleSwap e i a) L)=asepFiniteRangeAbsoluteTagDecode (v t) (asepFiniteRangeCycleFill v a L)∘_
    rw [asepFiniteRangeCycleFillSwap,ht',h]
    have H:=asepFiniteRangeAbsoluteTagDecodePullback (v i) (v (e i)) (asepFiniteRangeCycleFill v a L)
      (Equiv.swap (v i) (v (e i))) (Equiv.swap_apply_right _ _) (by simpa [t,h] using Hfill)
    rw [H]
    congr 1
    exact funext (asepFiniteRangeRelativePullbackTag _ _ (fun H=>hn (v.injective H)))
  · rw [if_neg h]
    have ht':t'=t:=by rw [ht,Equiv.swap_apply_of_ne_of_ne h ht2]
    refine ⟨ht',?_⟩
    change asepFiniteRangeAbsoluteTagDecode (v t') (asepFiniteRangeCycleFill v (asepFiniteRangeCycleSwap e i a) L)=asepFiniteRangeAbsoluteTagDecode (v t) (asepFiniteRangeCycleFill v a L)∘Equiv.swap (squeezeSite (v i-v t)) (squeezeSite (v (e i)-v t))
    rw [asepFiniteRangeCycleFillSwap,ht']
    have h1:v i≠v t:=fun H=>h (v.injective H).symm
    have h2:v (e i)≠v t:=fun H=>ht2 (v.injective H).symm
    rw [asepFiniteRangeAbsoluteTagDecodePullback (v t) (v t) (asepFiniteRangeCycleFill v a L) _ (Equiv.swap_apply_of_ne_of_ne h1.symm h2.symm) Hfill]
    congr 1
    exact funext (asepFiniteRangeRelativePullbackBulk _ _ _ h1 h2)

theorem asepFiniteRangeCycleFillOutsideBulkUpdate {ι:Type*} [DecidableEq ι] (v:ι↪Site)
    (a:ASEPFiniteRangeCycleState ι) (L:Site→Fin 3) (b:Site) (e:ι≃ι) (i:ι)
    (ha:∀j,a j≠2) (hb:¬∃j,v j=b) (hL:∀x,L x=2↔x=b):
    asepFiniteRangeAbsoluteTagDecode b (asepFiniteRangeCycleFill v (asepFiniteRangeCycleSwap e i a) L)=
      asepFiniteRangeAbsoluteTagDecode b (asepFiniteRangeCycleFill v a L)∘
        Equiv.swap (squeezeSite (v i-b)) (squeezeSite (v (e i)-b)):=by
  have h1:v i≠b:=fun H=>hb ⟨i,H⟩
  have h2:v (e i)≠b:=fun H=>hb ⟨e i,H⟩
  rw [asepFiniteRangeCycleFillSwap,asepFiniteRangeAbsoluteTagDecodePullback b b _ _ (Equiv.swap_apply_of_ne_of_ne h1.symm h2.symm) (asepFiniteRangeCycleFillOutsideUniqueTag v a L b ha hb hL)]
  congr 1
  exact funext (asepFiniteRangeRelativePullbackBulk _ _ _ h1 h2)

#print axioms asepFiniteRangeCycleFillInsideTagUpdate
#print axioms asepFiniteRangeCycleFillOutsideBulkUpdate
end
end ASEPTwoPin

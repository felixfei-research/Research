import ASEPFiniteRangeCycleOutsideMaskPartition
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeAbsoluteArrowIncrement (f:(Site→Bool)→ℂ) (b x y:Site) (η:Site→Bool):ℂ:=
  if y=b then 0 else
  if x=b then
    if η (squeezeSite (y-b))=false then f (η∘asepFiniteRangePalmEquiv (y-b))-f η else 0
  else
    if η (squeezeSite (x-b))=true∧η (squeezeSite (y-b))=false then
      f (η∘Equiv.swap (squeezeSite (x-b)) (squeezeSite (y-b)))-f η else 0

theorem asepFiniteRangeAbsoluteTagLabelsOccupied (b x:Site) (η:Site→Bool) (hx:x≠b):
    asepFiniteRangeAbsoluteTagLabels b η x≠0↔η (squeezeSite (x-b))=true:=by
  unfold asepFiniteRangeAbsoluteTagLabels
  rw [if_neg hx]
  cases h:η (squeezeSite (x-b)) <;> simp [h]

theorem asepFiniteRangeInsideCyclePhysicalArrowIncrement {ι:Type*} [Fintype ι] [DecidableEq ι]
    (v:ι↪Site) (L:Site→Fin 3) (f:(Site→Bool)→ℂ)
    (a:ASEPFiniteRangeCycleState ι) (e:ι≃ι) (i:ι)
    (ha:(asepFiniteRangeCycleTagIndices a).card=1) (hL:∀x,L x≠2):
    let t:=asepFiniteRangeCycleTagIndex a ha
    let η:=asepFiniteRangeAbsoluteTagDecode (v t) (asepFiniteRangeCycleFill v a L)
    asepFiniteRangeAbsoluteArrowIncrement f (v t) (v i) (v (e i)) η=
      if asepFiniteRangeCycleActive e i a then
      asepFiniteRangeInsideCycleObservable v L f (asepFiniteRangeCycleSwap e i a)-asepFiniteRangeInsideCycleObservable v L f a else 0:=by
  dsimp only
  let t:=asepFiniteRangeCycleTagIndex a ha
  let η:=asepFiniteRangeAbsoluteTagDecode (v t) (asepFiniteRangeCycleFill v a L)
  have hfill:=asepFiniteRangeCycleFillInsideUniqueTag v a L ha hL
  have hEncode:asepFiniteRangeAbsoluteTagLabels (v t) η=asepFiniteRangeCycleFill v a L:=
    asepFiniteRangeAbsoluteTagEncodeDecode _ _ hfill
  have he(j:ι):asepFiniteRangeAbsoluteTagLabels (v t) η (v j)=a j:=by rw [hEncode,asepFiniteRangeCycleFillVertex]
  have hobs:asepFiniteRangeInsideCycleObservable v L f a=f η:=by
    unfold asepFiniteRangeInsideCycleObservable
    rw [dif_pos ha]
  change asepFiniteRangeAbsoluteArrowIncrement f (v t) (v i) (v (e i)) η=_
  rw [hobs]
  unfold asepFiniteRangeAbsoluteArrowIncrement
  by_cases hy:v (e i)=v t
  · have htag:a (e i)=2:=by rw [←he,hy];simp [asepFiniteRangeAbsoluteTagLabels]
    have hna:¬asepFiniteRangeCycleActive e i a:=fun h=>by have H:=h.2;rw [htag] at H;exact (by decide: (2:Fin 3)≠0) H
    simp [hy,hna]
  · rw [if_neg hy]
    have hv:η (squeezeSite (v (e i)-v t))=false↔a (e i)=0:=by
      rw [←asepFiniteRangeAbsoluteTagLabelsVacancy _ _ _ hy,he]
    by_cases hx:v i=v t
    · rw [if_pos hx]
      have htag:a i=2:=by rw [←he,hx];simp [asepFiniteRangeAbsoluteTagLabels]
      have hact:asepFiniteRangeCycleActive e i a↔η (squeezeSite (v (e i)-v t))=false:=by
        unfold asepFiniteRangeCycleActive
        rw [htag,←hv]
        simp
      rw [hact]
      split_ifs with H
      · have HAct:asepFiniteRangeCycleActive e i a:=hact.mpr H
        have H1:=asepFiniteRangeInsideCycleObservableUpdate v L f a e i ha hL HAct
        have Ht:t=i:=(v.injective hx).symm
        change _=(if t=i then _ else _) at H1
        rw [if_pos Ht] at H1
        rw [H1,hx]
      · rfl
    · rw [if_neg hx]
      have ho:η (squeezeSite (v i-v t))=true↔a i≠0:=by
        rw [←asepFiniteRangeAbsoluteTagLabelsOccupied _ _ _ hx,he]
      have hact:asepFiniteRangeCycleActive e i a↔η (squeezeSite (v i-v t))=true∧η (squeezeSite (v (e i)-v t))=false:=by
        unfold asepFiniteRangeCycleActive
        rw [←hv,←ho]
      rw [hact]
      split_ifs with H
      · have H1:=asepFiniteRangeInsideCycleObservableUpdate v L f a e i ha hL (hact.mpr H)
        have Ht:t≠i:=fun h=>hx (congrArg v h.symm)
        change _=(if t=i then _ else _) at H1
        rw [if_neg Ht] at H1
        rw [H1]
      · rfl

#print axioms asepFiniteRangeAbsoluteTagLabelsOccupied
#print axioms asepFiniteRangeInsideCyclePhysicalArrowIncrement
end
end ASEPTwoPin

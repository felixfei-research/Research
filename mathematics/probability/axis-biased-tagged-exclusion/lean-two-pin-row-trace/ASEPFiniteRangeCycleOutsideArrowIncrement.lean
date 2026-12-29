import ASEPFiniteRangeCyclePhysicalArrowIncrement
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeOutsideCyclePhysicalArrowIncrement {ι:Type*} [DecidableEq ι]
    (v:ι↪Site) (L:Site→Fin 3) (b:Site) (f:(Site→Bool)→ℂ)
    (a:ASEPFiniteRangeCycleState ι) (e:ι≃ι) (i:ι)
    (ha:∀i,a i≠2) (hb:¬∃i,v i=b) (hL:∀x,L x=2↔x=b):
    let η:=asepFiniteRangeAbsoluteTagDecode b (asepFiniteRangeCycleFill v a L)
    asepFiniteRangeAbsoluteArrowIncrement f b (v i) (v (e i)) η=
      if asepFiniteRangeCycleActive e i a then
      asepFiniteRangeOutsideCycleObservable v L b f (asepFiniteRangeCycleSwap e i a)-asepFiniteRangeOutsideCycleObservable v L b f a else 0:=by
  dsimp only
  let η:=asepFiniteRangeAbsoluteTagDecode b (asepFiniteRangeCycleFill v a L)
  have hfill:=asepFiniteRangeCycleFillOutsideUniqueTag v a L b ha hb hL
  have hEncode:asepFiniteRangeAbsoluteTagLabels b η=asepFiniteRangeCycleFill v a L:=asepFiniteRangeAbsoluteTagEncodeDecode _ _ hfill
  have he(j:ι):asepFiniteRangeAbsoluteTagLabels b η (v j)=a j:=by rw [hEncode,asepFiniteRangeCycleFillVertex]
  have hx:v i≠b:=fun H=>hb ⟨i,H⟩
  have hy:v (e i)≠b:=fun H=>hb ⟨e i,H⟩
  have hv:η (squeezeSite (v (e i)-b))=false↔a (e i)=0:=by
    rw [←asepFiniteRangeAbsoluteTagLabelsVacancy _ _ _ hy,he]
  have ho:η (squeezeSite (v i-b))=true↔a i≠0:=by
    rw [←asepFiniteRangeAbsoluteTagLabelsOccupied _ _ _ hx,he]
  have hact:asepFiniteRangeCycleActive e i a↔η (squeezeSite (v i-b))=true∧η (squeezeSite (v (e i)-b))=false:=by
    unfold asepFiniteRangeCycleActive
    rw [←hv,←ho]
  change asepFiniteRangeAbsoluteArrowIncrement f b (v i) (v (e i)) η=_
  unfold asepFiniteRangeAbsoluteArrowIncrement
  rw [if_neg hy,if_neg hx,hact]
  unfold asepFiniteRangeOutsideCycleObservable
  rw [asepFiniteRangeCycleFillOutsideBulkUpdate v a L b e i ha hb hL]
  split_ifs <;> rfl

#print axioms asepFiniteRangeOutsideCyclePhysicalArrowIncrement
end
end ASEPTwoPin

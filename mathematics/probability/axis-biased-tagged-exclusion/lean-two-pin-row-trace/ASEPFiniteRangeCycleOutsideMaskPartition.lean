import ASEPFiniteRangeCycleInsideMaskSplit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeCycleOutsidePartition {ι:Type*} (v:ι↪Site) (K:Finset Site) (b:Site)
    (hK:∀i,v i∈K) (hb:¬∃i,v i=b):
    (ι⊕ASEPFiniteRangeCycleOutsideSites v (K.erase b))≃{x:Site//x∈K.erase b}:=by
  let F:(ι⊕ASEPFiniteRangeCycleOutsideSites v (K.erase b))→{x:Site//x∈K.erase b}:=
    Sum.elim (fun i=>⟨v i,Finset.mem_erase.mpr ⟨fun H=>hb ⟨i,H⟩,hK i⟩⟩) (fun x=>⟨x.val,x.property.1⟩)
  apply Equiv.ofBijective F
  constructor
  · rintro (i|x) (j|y) he
    · exact congrArg Sum.inl (v.injective (congrArg Subtype.val he))
    · exact (y.property.2 ⟨i,congrArg Subtype.val he⟩).elim
    · exact (x.property.2 ⟨j,(congrArg Subtype.val he).symm⟩).elim
    · have H:x.val=y.val:=congrArg (fun p:{z:Site//z∈K.erase b}=>p.val) he
      exact congrArg Sum.inr (Subtype.ext H)
  · intro x
    by_cases hx:∃i,v i=x.val
    · obtain ⟨i,hi⟩:=hx
      exact ⟨Sum.inl i,Subtype.ext hi⟩
    · exact ⟨Sum.inr ⟨x.val,x.property,hx⟩,Subtype.ext rfl⟩

def asepFiniteRangeCycleOutsideTaggedLabels {ι:Type*} (v:ι↪Site) (K:Finset Site) (b:Site)
    (n:ASEPFiniteRangeCycleOutsideSites v (K.erase b)→Bool) (x:Site):Fin 3:=
  if x=b then 2 else asepFiniteRangeCycleOutsideMaskLabels v (K.erase b) n x

theorem asepFiniteRangeCycleOutsideTaggedLabelsTag {ι:Type*} (v:ι↪Site) (K:Finset Site) (b:Site)
    (n:ASEPFiniteRangeCycleOutsideSites v (K.erase b)→Bool) (x:Site):
    asepFiniteRangeCycleOutsideTaggedLabels v K b n x=2↔x=b:=by
  unfold asepFiniteRangeCycleOutsideTaggedLabels
  by_cases h:x=b <;> simp [h,asepFiniteRangeCycleOutsideMaskLabelsNoTag]

theorem asepFiniteRangeCycleOutsideMaskFillExact {ι:Type*} (v:ι↪Site) (K:Finset Site) (b:Site)
    (hK:∀i,v i∈K) (hb:¬∃i,v i=b) (m:ι→Bool) (n:ASEPFiniteRangeCycleOutsideSites v (K.erase b)→Bool):
    asepFiniteRangeCycleFill v (asepFiniteRangeCycleOutsideMask m) (asepFiniteRangeCycleOutsideTaggedLabels v K b n)=
      asepFiniteRangeAbsoluteMaskLabels K b (Sum.elim m n∘(asepFiniteRangeCycleOutsidePartition v K b hK hb).symm):=by
  funext x
  let e:=asepFiniteRangeCycleOutsidePartition v K b hK hb
  by_cases hx:∃i,v i=x
  · obtain ⟨i,rfl⟩:=hx
    rw [asepFiniteRangeCycleFillVertex]
    have hi:v i≠b:=fun h=>hb ⟨i,h⟩
    have H:v i∈K.erase b:=Finset.mem_erase.mpr ⟨hi,hK i⟩
    have H0:e.symm ⟨v i,H⟩=Sum.inl i:=by
      apply e.injective
      rw [e.apply_symm_apply]
      rfl
    unfold asepFiniteRangeAbsoluteMaskLabels asepFiniteRangeCycleOutsideMask
    rw [if_neg hi,dif_pos H]
    change _=if (Sum.elim m n) (e.symm ⟨v i,H⟩) then 1 else 0
    rw [H0]
    rfl
  · rw [asepFiniteRangeCycleFillOutside _ _ _ _ hx]
    by_cases h:x=b
    · simp [asepFiniteRangeCycleOutsideTaggedLabels,asepFiniteRangeAbsoluteMaskLabels,h]
    · by_cases hk:x∈K.erase b
      · have H0:e.symm ⟨x,hk⟩=Sum.inr ⟨x,hk,hx⟩:=by
          apply e.injective;rw [e.apply_symm_apply];rfl
        unfold asepFiniteRangeAbsoluteMaskLabels asepFiniteRangeCycleOutsideTaggedLabels asepFiniteRangeCycleOutsideMaskLabels
        rw [if_neg h,if_neg h,dif_pos hk,dif_pos (show x∈K.erase b∧¬∃i,v i=x from ⟨hk,hx⟩)]
        change _=if (Sum.elim m n) (e.symm ⟨x,hk⟩) then 1 else 0
        rw [H0]
        rfl
      · simp [asepFiniteRangeAbsoluteMaskLabels,asepFiniteRangeCycleOutsideTaggedLabels,asepFiniteRangeCycleOutsideMaskLabels,h,hk]

#print axioms asepFiniteRangeCycleOutsidePartition
#print axioms asepFiniteRangeCycleOutsideTaggedLabelsTag
#print axioms asepFiniteRangeCycleOutsideMaskFillExact
end
end ASEPTwoPin

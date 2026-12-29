import ASEPFiniteRangeAbsoluteMaskMean
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

abbrev ASEPFiniteRangeCycleOutsideSites {ι:Type*} (v:ι↪Site) (K:Finset Site):Type:=
  {x:Site//x∈K∧¬∃i,v i=x}

def asepFiniteRangeCycleInsidePartition {ι:Type*} (v:ι↪Site) (K:Finset Site)
    (hK:∀i,v i∈K) (t:ι):
    ({i:ι//i≠t}⊕ASEPFiniteRangeCycleOutsideSites v K)≃{x:Site//x∈K.erase (v t)}:=by
  let F:({i:ι//i≠t}⊕ASEPFiniteRangeCycleOutsideSites v K)→{x:Site//x∈K.erase (v t)}:=
    Sum.elim (fun i=>⟨v i.val,Finset.mem_erase.mpr ⟨fun h=>i.property (v.injective h),hK i.val⟩⟩)
      (fun x=>⟨x.val,Finset.mem_erase.mpr ⟨fun h=>x.property.2 ⟨t,h.symm⟩,x.property.1⟩⟩)
  apply Equiv.ofBijective F
  constructor
  · rintro (i|x) (j|y) he
    · exact congrArg Sum.inl (Subtype.ext (v.injective (congrArg Subtype.val he)))
    · exact (y.property.2 ⟨i.val,congrArg Subtype.val he⟩).elim
    · exact (x.property.2 ⟨j.val,(congrArg Subtype.val he).symm⟩).elim
    · have H:x.val=y.val:=congrArg (fun p:{z:Site//z∈K.erase (v t)}=>p.val) he;exact congrArg Sum.inr (Subtype.ext H)
  · intro x
    by_cases hx:∃i,v i=x.val
    · obtain ⟨i,hi⟩:=hx
      have h:i≠t:=fun H=>(Finset.mem_erase.mp x.property).1 (hi.symm.trans (congrArg v H))
      exact ⟨Sum.inl ⟨i,h⟩,Subtype.ext hi⟩
    · exact ⟨Sum.inr ⟨x.val,(Finset.mem_erase.mp x.property).2,hx⟩,Subtype.ext rfl⟩

theorem asepFiniteRangeCycleInsidePartitionInl {ι:Type*} (v:ι↪Site) (K:Finset Site)
    (hK:∀i,v i∈K) (t:ι) (i:{i:ι//i≠t}):
    (asepFiniteRangeCycleInsidePartition v K hK t (Sum.inl i)).val=v i.val:=rfl

theorem asepFiniteRangeCycleInsidePartitionInr {ι:Type*} (v:ι↪Site) (K:Finset Site)
    (hK:∀i,v i∈K) (t:ι) (x:ASEPFiniteRangeCycleOutsideSites v K):
    (asepFiniteRangeCycleInsidePartition v K hK t (Sum.inr x)).val=x.val:=rfl

#print axioms asepFiniteRangeCycleInsidePartition
end
end ASEPTwoPin

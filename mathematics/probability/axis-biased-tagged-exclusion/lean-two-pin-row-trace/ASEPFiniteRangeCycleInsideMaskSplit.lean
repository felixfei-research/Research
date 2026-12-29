import ASEPFiniteRangeCycleMaskPartition
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeCycleOutsideSiteFintype {ι:Type*} (v:ι↪Site) (K:Finset Site):
    Fintype (ASEPFiniteRangeCycleOutsideSites v K):=
  Fintype.ofInjective (fun x:ASEPFiniteRangeCycleOutsideSites v K=>(⟨x.val,x.property.1⟩:{x:Site//x∈K})) (fun _ _ h=>Subtype.ext (congrArg (fun p:{x:Site//x∈K}=>p.val) h))

def asepFiniteRangeCycleOutsideMaskLabels {ι:Type*} (v:ι↪Site) (K:Finset Site) (m:ASEPFiniteRangeCycleOutsideSites v K→Bool)
    (x:Site):Fin 3:=
  if h:x∈K∧¬∃i,v i=x then if m ⟨x,h⟩ then 1 else 0 else 0

theorem asepFiniteRangeCycleOutsideMaskLabelsNoTag {ι:Type*} (v:ι↪Site) (K:Finset Site)
    (m:ASEPFiniteRangeCycleOutsideSites v K→Bool) (x:Site):
    asepFiniteRangeCycleOutsideMaskLabels v K m x≠2:=by
  unfold asepFiniteRangeCycleOutsideMaskLabels
  split_ifs <;> decide

theorem asepFiniteRangeCycleInsideMaskFillExact {ι:Type*} (v:ι↪Site) (K:Finset Site)
    (hK:∀i,v i∈K) (t:ι) (m:({i:ι//i≠t})→Bool) (n:ASEPFiniteRangeCycleOutsideSites v K→Bool):
    asepFiniteRangeCycleFill v (asepFiniteRangeCycleInsideMask t m) (asepFiniteRangeCycleOutsideMaskLabels v K n)=
      asepFiniteRangeAbsoluteMaskLabels K (v t) (Sum.elim m n∘(asepFiniteRangeCycleInsidePartition v K hK t).symm):=by
  funext x
  let e:=asepFiniteRangeCycleInsidePartition v K hK t
  by_cases hx:∃i,v i=x
  · obtain ⟨i,rfl⟩:=hx
    rw [asepFiniteRangeCycleFillVertex]
    by_cases hi:i=t
    · subst i
      simp [asepFiniteRangeCycleInsideMask,asepFiniteRangeAbsoluteMaskLabels]
    · have H:v i∈K.erase (v t):=Finset.mem_erase.mpr ⟨fun H=>hi (v.injective H),hK i⟩
      have H0:e.symm ⟨v i,H⟩=Sum.inl ⟨i,hi⟩:=by
        apply e.injective
        rw [e.apply_symm_apply]
        apply Subtype.ext
        exact (asepFiniteRangeCycleInsidePartitionInl v K hK t ⟨i,hi⟩).symm
      unfold asepFiniteRangeAbsoluteMaskLabels asepFiniteRangeCycleInsideMask
      rw [if_neg (fun H=>hi (v.injective H)),dif_pos H,dif_neg hi]
      change _=if (Sum.elim m n) (e.symm ⟨v i,H⟩) then 1 else 0
      rw [H0]
      rfl
  · rw [asepFiniteRangeCycleFillOutside _ _ _ _ hx]
    have ht:x≠v t:=fun H=>hx ⟨t,H.symm⟩
    by_cases hk:x∈K
    · have H:x∈K.erase (v t):=Finset.mem_erase.mpr ⟨ht,hk⟩
      have H0:e.symm ⟨x,H⟩=Sum.inr ⟨x,hk,hx⟩:=by
        apply e.injective
        rw [e.apply_symm_apply]
        rfl
      unfold asepFiniteRangeAbsoluteMaskLabels asepFiniteRangeCycleOutsideMaskLabels
      rw [if_neg ht,dif_pos H,dif_pos (show x∈K∧¬∃i,v i=x from ⟨hk,hx⟩)]
      change _=if (Sum.elim m n) (e.symm ⟨x,H⟩) then 1 else 0
      rw [H0]
      rfl
    · have H:x∉K.erase (v t):=fun H=>hk (Finset.mem_erase.mp H).2
      simp [asepFiniteRangeAbsoluteMaskLabels,asepFiniteRangeCycleOutsideMaskLabels,ht,H,hk]

#print axioms asepFiniteRangeCycleOutsideMaskLabelsNoTag
#print axioms asepFiniteRangeCycleInsideMaskFillExact
end
end ASEPTwoPin

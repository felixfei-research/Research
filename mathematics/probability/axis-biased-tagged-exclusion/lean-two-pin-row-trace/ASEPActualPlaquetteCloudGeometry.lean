import ASEPActualPlaquetteLocalSector
import ASEPActualConveyorRowEnergy
open Finset BigOperators
namespace ASEPTwoPin
noncomputable section
open ASEPPlaquette

def qSite (j:ℕ) (i:Fin 4) : Site := if i=0 then (j,0) else if i=1 then ((j:ℤ)+1,0) else if i=2 then ((j:ℤ)+1,-1) else (j,-1)

theorem qSite_inj (j:ℕ) : Function.Injective (qSite j) := by
  intro i k h
  fin_cases i <;> fin_cases k <;> simp [qSite,Prod.mk.injEq] at h ⊢ <;> omega

def qEmbedding (j:ℕ) : Fin 4 ↪ Site := ⟨qSite j,qSite_inj j⟩

def qVertices (j:ℕ) : Finset Site := Finset.univ.image (qSite j)

theorem qSite_mem (j:ℕ) (i:Fin 4) : qSite j i∈qVertices j:=Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem qSite0 (j:ℕ):qSite j 0=((j:ℤ),0):=rfl
theorem qSite1 (j:ℕ):qSite j 1=((j:ℤ)+1,0):=rfl
theorem qSite2 (j:ℕ):qSite j 2=((j:ℤ)+1,-1):=rfl
theorem qSite3 (j:ℕ):qSite j 3=((j:ℤ),-1):=rfl

theorem next0 : next (0:Fin 4)=1:=by decide
theorem next1 : next (1:Fin 4)=2:=by decide
theorem next2 : next (2:Fin 4)=3:=by decide
theorem next3 : next (3:Fin 4)=0:=by decide

theorem qEdge_rowBond (j:ℕ) (i:Fin 4) : rowBond (qSite j i) (qSite j (next i)) := by
  fin_cases i
  · change rowBond (qSite j 0) (qSite j (next 0));rw [next0];norm_num [qSite0,qSite1,qSite2,qSite3,rowBond,neighbor]
  · change rowBond (qSite j 1) (qSite j (next 1));rw [next1];norm_num [qSite0,qSite1,qSite2,qSite3,rowBond,neighbor]
  · change rowBond (qSite j 2) (qSite j (next 2));rw [next2];norm_num [qSite0,qSite1,qSite2,qSite3,rowBond,neighbor]
  · change rowBond (qSite j 3) (qSite j (next 3));rw [next3];norm_num [qSite0,qSite1,qSite2,qSite3,rowBond,neighbor]

def orientedPlaquetteEdge (p:ℕ×Fin 4) : Site×Site := (qSite p.1 p.2,qSite p.1 (next p.2))

def direction (i:Fin 4) : Site := if i=0 then (1,0) else if i=1 then (0,-1) else if i=2 then (-1,0) else (0,1)

theorem direction0:direction 0=(1,0):=rfl
theorem direction1:direction 1=(0,-1):=rfl
theorem direction2:direction 2=(-1,0):=rfl
theorem direction3:direction 3=(0,1):=rfl

theorem direction_inj : ∀ i k:Fin 4,direction i=direction k→i=k := by decide

theorem qEdge_direction (j:ℕ) (i:Fin 4) : ((qSite j (next i)).1-(qSite j i).1,(qSite j (next i)).2-(qSite j i).2)=direction i := by
  fin_cases i
  · change ((qSite j (next 0)).1-(qSite j 0).1,(qSite j (next 0)).2-(qSite j 0).2)=direction 0; rw [next0];norm_num [qSite0,qSite1,qSite2,qSite3,direction0,direction1,direction2,direction3]
  · change ((qSite j (next 1)).1-(qSite j 1).1,(qSite j (next 1)).2-(qSite j 1).2)=direction 1; rw [next1];norm_num [qSite0,qSite1,qSite2,qSite3,direction0,direction1,direction2,direction3]
  · change ((qSite j (next 2)).1-(qSite j 2).1,(qSite j (next 2)).2-(qSite j 2).2)=direction 2; rw [next2];norm_num [qSite0,qSite1,qSite2,qSite3,direction0,direction1,direction2,direction3]
  · change ((qSite j (next 3)).1-(qSite j 3).1,(qSite j (next 3)).2-(qSite j 3).2)=direction 3; rw [next3];norm_num [qSite0,qSite1,qSite2,qSite3,direction0,direction1,direction2,direction3]

theorem orientedPlaquetteEdge_inj : Function.Injective orientedPlaquetteEdge := by
  intro p q h
  rcases p with ⟨j,i⟩;rcases q with ⟨k,l⟩
  have he:=congrArg (fun e:Site×Site=>(e.2.1-e.1.1,e.2.2-e.1.2)) h
  change ((qSite j (next i)).1-(qSite j i).1,(qSite j (next i)).2-(qSite j i).2)=((qSite k (next l)).1-(qSite k l).1,(qSite k (next l)).2-(qSite k l).2) at he
  rw [qEdge_direction,qEdge_direction] at he
  have hi:=direction_inj i l he
  subst l
  have h1:=congrArg Prod.fst h
  change qSite j i=qSite k i at h1
  apply Prod.ext
  · change j=k
    fin_cases i <;> simp [qSite,Prod.mk.injEq] at h1 <;> omega
  · rfl

def outside (j:ℕ) (C:Finset Site) : Finset Site := C\qVertices j

def inside (j:ℕ) (C:Finset Site) : State := Finset.univ.filter (fun i=>qSite j i∈C)

def liftCloud (j:ℕ) (A:Finset Site) (B:State) : Finset Site := A∪B.map (qEmbedding j)

theorem outside_disjoint (j:ℕ) (C:Finset Site) : Disjoint (outside j C) (qVertices j) := by
  rw [Finset.disjoint_left]
  intro x hx hy;exact (Finset.mem_sdiff.mp hx).2 hy

theorem lift_mem_inside (j:ℕ) (A:Finset Site) (B:State) (ha:Disjoint A (qVertices j)) (i:Fin 4) : qSite j i∈liftCloud j A B↔i∈B := by
  unfold liftCloud
  constructor
  · intro h;rcases Finset.mem_union.mp h with hh|hh
    · exact (Finset.disjoint_left.mp ha hh (qSite_mem j i)).elim
    · obtain ⟨k,hk,he⟩:=Finset.mem_map.mp hh
      have he':qSite j k=qSite j i:=he
      rwa [qSite_inj j he'] at hk
  · intro h;exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨i,h,rfl⟩))

theorem lift_card (j:ℕ) (A:Finset Site) (B:State) (ha:Disjoint A (qVertices j)) : (liftCloud j A B).card=A.card+B.card := by
  unfold liftCloud
  have hd:Disjoint A (B.map (qEmbedding j)):=by
    rw [Finset.disjoint_left];intro x hx hy
    obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hy
    exact Finset.disjoint_left.mp ha hx (qSite_mem j i)
  rw [Finset.card_union_of_disjoint hd,Finset.card_map]

theorem lift_reconstruct (j:ℕ) (C:Finset Site) : liftCloud j (outside j C) (inside j C)=C := by
  ext x;constructor
  · intro hx;rcases Finset.mem_union.mp hx with h|h
    · exact (Finset.mem_sdiff.mp h).1
    · obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h
      exact (Finset.mem_filter.mp hi).2
  · intro hx
    by_cases hy:x∈qVertices j
    · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hy
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hx,hy⟩))

theorem lift_outside (j:ℕ) (A:Finset Site) (B:State) (ha:Disjoint A (qVertices j)) : outside j (liftCloud j A B)=A := by
  ext x;constructor
  · intro hx
    obtain ⟨h,hnot⟩:=Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp h with ha|hb
    · exact ha
    · obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hb
      exact (hnot (qSite_mem j i)).elim
  · intro hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl hx),Finset.disjoint_left.mp ha hx⟩

theorem lift_inside (j:ℕ) (A:Finset Site) (B:State) (ha:Disjoint A (qVertices j)) : inside j (liftCloud j A B)=B := by
  ext i; rw [inside,Finset.mem_filter];simp [lift_mem_inside j A B ha i]

theorem lift_injective (j:ℕ) : Set.InjOn (fun p:Finset Site×State=>liftCloud j p.1 p.2)
    {p|Disjoint p.1 (qVertices j)} := by
  intro p hp q hq h;apply Prod.ext
  · simpa [lift_outside j p.1 p.2 hp,lift_outside j q.1 q.2 hq] using congrArg (outside j) h
  · simpa [lift_inside j p.1 p.2 hp,lift_inside j q.1 q.2 hq] using congrArg (inside j) h

theorem swap_qSite (j:ℕ) (i k:Fin 4) : Equiv.swap (qSite j i) (qSite j (next i)) (qSite j k)=qSite j (Equiv.swap i (next i) k) := by
  by_cases h:k=i
  · subst k;simp
  · by_cases h':k=next i
    · subst k;simp
    · rw [Equiv.swap_apply_of_ne_of_ne (fun hh=>h (qSite_inj j hh)) (fun hh=>h' (qSite_inj j hh)),Equiv.swap_apply_of_ne_of_ne h h']

theorem swap_liftCloud (j:ℕ) (A:Finset Site) (B:State) (ha:Disjoint A (qVertices j)) (i:Fin 4) :
    swapSet (qSite j i) (qSite j (next i)) (liftCloud j A B)=liftCloud j A (lswap i B) := by
  have hfix : swapSet (qSite j i) (qSite j (next i)) A=A := by
    apply swapSet_fixed_of_both
    exact iff_of_false (Finset.disjoint_left.mp ha · (qSite_mem j i)) (Finset.disjoint_left.mp ha · (qSite_mem j (next i)))
  unfold liftCloud
  rw [swapSet,Finset.map_union,←swapSet,hfix]
  congr 1
  rw [Finset.map_map,lswap,Finset.map_map]
  congr 1
  apply Function.Embedding.ext;intro k
  exact swap_qSite j i k

#print axioms qEdge_rowBond
#print axioms orientedPlaquetteEdge_inj
#print axioms lift_reconstruct
#print axioms lift_injective
#print axioms swap_liftCloud
end
end ASEPTwoPin

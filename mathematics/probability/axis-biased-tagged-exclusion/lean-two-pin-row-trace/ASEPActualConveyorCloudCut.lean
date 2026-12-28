import ASEPActualExchangeMarginal
open Finset BigOperators
namespace ASEPTwoPin
noncomputable section

def conveyorSite (k:ℤ) : Site := if k<0 then (-k-1,-1) else (k,0)

def onConveyor (p:Site) : Prop := 0≤p.1 ∧ (p.2=(-1) ∨ p.2=0)

def conveyorIndex (p:Site) : ℤ := if p.2=(-1) then -p.1-1 else p.1

theorem conveyorSite_on (k:ℤ) : onConveyor (conveyorSite k) := by
  unfold conveyorSite; split <;> simp [onConveyor] <;> omega

theorem conveyorSite_index (k:ℤ) : conveyorIndex (conveyorSite k)=k := by
  unfold conveyorSite;split <;> simp [conveyorIndex] <;> omega

theorem conveyorIndex_site (p:Site) (hp:onConveyor p) : conveyorSite (conveyorIndex p)=p := by
  rcases p with ⟨x,y⟩
  rcases hp with ⟨hx,hy|hy⟩
  · change y=(-1) at hy;subst y
    have hneg:-x-1<0:=by omega
    simp [conveyorIndex,conveyorSite,hneg]
  · change y=0 at hy;subst y
    have hnon:¬x<0:=by omega
    simp [conveyorIndex,conveyorSite,hnon]

theorem conveyorSite_inj : Function.Injective conveyorSite := fun _ _ h=>by simpa [conveyorSite_index] using congrArg conveyorIndex h

theorem conveyorSite_neighbor (k:ℤ) : neighbor (conveyorSite k) (conveyorSite (k+1)) := by
  by_cases hk:k<0 <;> by_cases hk':k+1<0 <;> simp [conveyorSite,hk,hk',neighbor] <;> omega

def advanceCut (x:ℤ) (p:Site) : Site := by
  classical
  exact if onConveyor p ∧ x<conveyorIndex p then conveyorSite (conveyorIndex p+1) else p

def undoCut (x:ℤ) (p:Site) : Site := by
  classical
  exact if onConveyor p ∧ x+1<conveyorIndex p then conveyorSite (conveyorIndex p-1) else p

theorem advance_index (x k:ℤ) : advanceCut x (conveyorSite k)=conveyorSite (if x<k then k+1 else k) := by
  simp [advanceCut,conveyorSite_on,conveyorSite_index]; split_ifs <;> rfl

theorem undo_index (x k:ℤ) : undoCut x (conveyorSite k)=conveyorSite (if x+1<k then k-1 else k) := by
  simp [undoCut,conveyorSite_on,conveyorSite_index];split_ifs <;> rfl

theorem undo_advance (x:ℤ) (p:Site) : undoCut x (advanceCut x p)=p := by
  by_cases hp:onConveyor p
  · rw [←conveyorIndex_site p hp,advance_index,undo_index]
    split_ifs <;> congr 1 <;> omega
  · simp [advanceCut,undoCut,hp]

theorem advance_inj (x:ℤ) : Function.Injective (advanceCut x) := fun _ _ h=>by simpa [undo_advance] using congrArg (undoCut x) h

theorem advance_undo (x:ℤ) (p:Site) (hp:p≠conveyorSite (x+1)) : advanceCut x (undoCut x p)=p := by
  by_cases hon:onConveyor p
  · have hn:conveyorIndex p≠x+1:=fun h=>hp (by rw [←h,conveyorIndex_site p hon])
    rw [←conveyorIndex_site p hon,undo_index,advance_index]
    split_ifs <;> congr 1 <;> omega
  · simp [advanceCut,undoCut,hon]

theorem advance_missing (x:ℤ) (p:Site) : advanceCut x p≠conveyorSite (x+1) := by
  by_cases hp:onConveyor p
  · rw [←conveyorIndex_site p hp,advance_index]
    intro h
    have hh:=conveyorSite_inj h
    split_ifs at hh <;> omega
  · simp [advanceCut,hp]
    rintro rfl
    exact hp (conveyorSite_on _)

theorem advance_active (x:ℤ) : advanceCut x (conveyorSite x)=conveyorSite x := by simp [advance_index]

def cloudCut (x:ℤ) (B:Finset Site) : Finset Site := B.map ⟨advanceCut x,advance_inj x⟩

def cloudUndo (x:ℤ) (C:Finset Site) : Finset Site := C.image (undoCut x)

theorem cloudCut_card (x:ℤ) (B:Finset Site) : (cloudCut x B).card=B.card := by simp [cloudCut]

theorem cloudCut_missing (x:ℤ) (B:Finset Site) : conveyorSite (x+1)∉cloudCut x B := by
  intro h;obtain ⟨p,hp,he⟩:=Finset.mem_map.mp h;exact advance_missing x p he

theorem cloudCut_active (x:ℤ) (B:Finset Site) : conveyorSite x∈cloudCut x B↔conveyorSite x∈B := by
  constructor
  · intro h;obtain ⟨p,hp,he⟩:=Finset.mem_map.mp h
    have hh:advanceCut x p=advanceCut x (conveyorSite x):=he.trans (advance_active x).symm
    rwa [advance_inj x hh] at hp
  · intro h;exact Finset.mem_map.mpr ⟨conveyorSite x,h,advance_active x⟩

theorem cloudUndo_cut (x:ℤ) (B:Finset Site) : cloudUndo x (cloudCut x B)=B := by
  ext p;unfold cloudUndo cloudCut
  constructor
  · intro h;obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨r,hr,rfl⟩:=Finset.mem_map.mp hq
    simpa [undo_advance] using hr
  · intro h
    exact Finset.mem_image.mpr ⟨advanceCut x p,Finset.mem_map.mpr ⟨p,h,rfl⟩,undo_advance x p⟩

theorem cloudCut_undo (x:ℤ) (C:Finset Site) (hC:conveyorSite (x+1)∉C) : cloudCut x (cloudUndo x C)=C := by
  ext p;unfold cloudUndo cloudCut
  constructor
  · intro h;obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp h
    obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hq
    have hn:r≠conveyorSite (x+1):=fun h=>hC (h ▸ hr)
    simpa [advance_undo x r hn] using hr
  · intro h
    have hn:p≠conveyorSite (x+1):=fun hp=>hC (hp ▸ h)
    exact Finset.mem_map.mpr ⟨undoCut x p,Finset.mem_image.mpr ⟨p,h,rfl⟩,advance_undo x p hn⟩

/-- Exact unique downstream reconstruction for every occupied-to-vacant conveyor move. -/
theorem cloudEdge_bijection (n:ℕ) (x:ℤ) (C:Finset Site) (hcard:C.card=n) (hx:conveyorSite x∈C) (hy:conveyorSite (x+1)∉C) :
    ∃! B:Finset Site,B.card=n ∧ conveyorSite x∈B ∧ cloudCut x B=C := by
  refine ⟨cloudUndo x C,?_,?_⟩
  · have hh:=cloudCut_undo x C hy
    have hc:=cloudCut_card x (cloudUndo x C); rw [hh] at hc
    have hmem:conveyorSite x∈cloudCut x (cloudUndo x C):=by rwa [hh]
    exact ⟨hc.symm.trans hcard,(cloudCut_active x _).mp hmem,hh⟩
  · intro B hB
    rw [←hB.2.2,cloudUndo_cut]

#print axioms conveyorSite_neighbor
#print axioms undo_advance
#print axioms advance_undo
#print axioms cloudEdge_bijection
end
end ASEPTwoPin

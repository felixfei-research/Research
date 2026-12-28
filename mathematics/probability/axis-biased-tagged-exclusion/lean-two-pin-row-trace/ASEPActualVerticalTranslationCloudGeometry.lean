import ASEPActualConveyorCloudStep
open Finset BigOperators
namespace ASEPTwoPin
noncomputable section

def ty (p:Site) : Site := (p.1,p.2+1)
def tyInv (p:Site) : Site := (p.1,p.2-1)
def above (p q:Site) : Prop := q.1<p.1 ∨ (q.1=p.1 ∧ q.2<p.2)

theorem ty_inv (p:Site) : tyInv (ty p)=p:=by simp [ty,tyInv]
theorem tyInv_inv (p:Site) : ty (tyInv p)=p:=by simp [ty,tyInv]
theorem ty_inj : Function.Injective ty:=fun _ _ h=>by simpa [ty_inv] using congrArg tyInv h

theorem ty_above (p q:Site) : above (ty p) (ty q)↔above p q := by unfold above ty; simp

theorem above_next_implies (p q:Site) (h:above p (ty q)) : above p q := by unfold above ty at *; simp only at *;omega

theorem above_gap (p q:Site) (h:above p q) (hn:¬above p (ty q)) : p=ty q := by
  apply Prod.ext <;> unfold above ty at * <;> simp only at * <;> omega

def vAdvance (q p:Site) : Site := by classical exact if above p q then ty p else p

def vUndo (q p:Site) : Site := by classical exact if above p (ty q) then tyInv p else p

theorem vUndo_advance (q p:Site) : vUndo q (vAdvance q p)=p := by
  classical
  by_cases hp:above p q
  · simp [vAdvance,vUndo,hp,(ty_above p q).mpr hp,ty_inv]
  · have hh:¬above p (ty q):=fun h=>hp (above_next_implies p q h)
    simp [vAdvance,vUndo,hp,hh]

theorem vAdvance_inj (q:Site) : Function.Injective (vAdvance q) := fun _ _ h=>by simpa [vUndo_advance] using congrArg (vUndo q) h

theorem vAdvance_undo (q p:Site) (hp:p≠ty q) : vAdvance q (vUndo q p)=p := by
  classical
  by_cases h:above p (ty q)
  · have hh:above (tyInv p) q:=(ty_above (tyInv p) q).mp (by rwa [tyInv_inv])
    simp [vAdvance,vUndo,h,hh,tyInv_inv]
  · have hh:¬above p q:=fun hh=>hp (above_gap p q hh h)
    simp [vAdvance,vUndo,h,hh]

theorem vAdvance_missing (q p:Site) : vAdvance q p≠ty q := by
  classical
  by_cases hp:above p q
  · rw [vAdvance,if_pos hp]
    intro h;have he:=ty_inj h;subst p; simp [above] at hp
  · rw [vAdvance,if_neg hp]
    intro h;apply hp;rw [h];unfold above ty;simp

theorem vAdvance_active (q:Site) : vAdvance q q=q:=by simp [vAdvance,above]

def vCloudCut (q:Site) (B:Finset Site) : Finset Site := B.map ⟨vAdvance q,vAdvance_inj q⟩

def vCloudUndo (q:Site) (C:Finset Site) : Finset Site := C.image (vUndo q)

theorem vCloudCut_card (q:Site) (B:Finset Site) : (vCloudCut q B).card=B.card:=by simp [vCloudCut]

theorem vCloudCut_missing (q:Site) (B:Finset Site) : ty q∉vCloudCut q B := by
  intro h;obtain ⟨p,hp,he⟩:=Finset.mem_map.mp h;exact vAdvance_missing q p he

theorem vCloudCut_active (q:Site) (B:Finset Site) : q∈vCloudCut q B↔q∈B := by
  constructor
  · intro h;obtain ⟨p,hp,he⟩:=Finset.mem_map.mp h
    have hh:vAdvance q p=vAdvance q q:=he.trans (vAdvance_active q).symm
    rwa [vAdvance_inj q hh] at hp
  · intro h;exact Finset.mem_map.mpr ⟨q,h,vAdvance_active q⟩

theorem vCloudUndo_cut (q:Site) (B:Finset Site) : vCloudUndo q (vCloudCut q B)=B:=by
  ext p;unfold vCloudUndo vCloudCut
  constructor
  · intro h;obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨r,hr,rfl⟩:=Finset.mem_map.mp ha
    simpa [vUndo_advance] using hr
  · intro h;exact Finset.mem_image.mpr ⟨vAdvance q p,Finset.mem_map.mpr ⟨p,h,rfl⟩,vUndo_advance q p⟩

theorem vCloudCut_undo (q:Site) (C:Finset Site) (hC:ty q∉C) : vCloudCut q (vCloudUndo q C)=C:=by
  ext p;unfold vCloudUndo vCloudCut
  constructor
  · intro h;obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp h
    obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp ha
    have hn:r≠ty q:=fun h=>hC (h ▸ hr)
    simpa [vAdvance_undo q r hn] using hr
  · intro h
    have hn:p≠ty q:=fun hp=>hC (hp ▸ h)
    exact Finset.mem_map.mpr ⟨vUndo q p,Finset.mem_image.mpr ⟨p,h,rfl⟩,vAdvance_undo q p hn⟩

theorem vAdvance_step (q p:Site) : vAdvance (tyInv q) p=Equiv.swap q (ty q) (vAdvance q p) := by
  classical
  by_cases h:p=q
  · subst p;rw [vAdvance_active,Equiv.swap_apply_left,vAdvance,if_pos (by unfold above tyInv;simp)]
  · have hm:vAdvance q p≠q:=fun hh=>h (vAdvance_inj q (hh.trans (vAdvance_active q).symm))
    rw [Equiv.swap_apply_of_ne_of_ne hm (vAdvance_missing q p)]
    have he:above p (tyInv q)↔above p q:=by unfold above tyInv; simp only;rcases p with ⟨px,py⟩;rcases q with ⟨qx,qy⟩;simp only [Prod.mk.injEq] at h;omega
    simp [vAdvance,he]

theorem vCloudCut_step (q:Site) (B:Finset Site) : vCloudCut (tyInv q) B=swapSet q (ty q) (vCloudCut q B) := by
  unfold vCloudCut swapSet;rw [Finset.map_map];congr 1;apply Function.Embedding.ext;intro p;exact vAdvance_step q p

theorem vCloudCut_inactive (q:Site) (B:Finset Site) (hq:q∉B) : vCloudCut (tyInv q) B=vCloudCut q B := by
  rw [vCloudCut_step];apply swapSet_fixed_of_both
  simp [vCloudCut_active,hq,vCloudCut_missing]

#print axioms vUndo_advance
#print axioms vAdvance_undo
#print axioms vCloudCut_undo
#print axioms vCloudCut_step
end
end ASEPTwoPin

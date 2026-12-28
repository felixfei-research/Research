import ASEPActualTranslationConveyorSkew
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section

def verticalShiftSite (k:ℤ) (p:Site) : Site := (p.1,p.2+k)
def verticalShiftEquiv (k:ℤ) : Site≃Site :=
  ⟨verticalShiftSite k,verticalShiftSite (-k),by intro p;simp [verticalShiftSite],by intro p;simp [verticalShiftSite]⟩
def verticalShiftCloud (k:ℤ) (B:Finset Site) : Finset Site := B.map (verticalShiftEquiv k).toEmbedding
def rowHitShifts (B:Finset Site) (D:Finset ℤ) : Finset ℤ := (B×ˢD).image fun p=>p.2-p.1.2

theorem rowHitShift_iff (B:Finset Site) (D:Finset ℤ) (k:ℤ) :
    k∈rowHitShifts B D ↔ ∃ p∈verticalShiftCloud k B,p.2∈D := by
  unfold rowHitShifts verticalShiftCloud
  constructor
  · intro h
    obtain ⟨⟨q,d⟩,hqd,he⟩:=Finset.mem_image.mp h
    obtain ⟨hq,hd⟩:=Finset.mem_product.mp hqd
    refine ⟨verticalShiftSite k q,Finset.mem_map.mpr ⟨q,hq,rfl⟩,?_⟩
    change q.2+k∈D
    rw [←he,add_sub_cancel]
    exact hd
  · rintro ⟨p,hp,hd⟩
    obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hp
    refine Finset.mem_image.mpr ⟨(q,q.2+k),Finset.mem_product.mpr ⟨hq,hd⟩,?_⟩
    simp

theorem rowHitShifts_card (B:Finset Site) (D:Finset ℤ) :
    (rowHitShifts B D).card≤B.card*D.card:=by
  unfold rowHitShifts
  exact Finset.card_image_le.trans_eq (Finset.card_product B D)

theorem conveyorCloud_fixed_withoutRows (B:Finset Site)
    (h:∀ p∈B,p.2∉({-1,0}:Finset ℤ)) : successorCloud B=B:=by
  ext p
  unfold successorCloud
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hp
    have hn:¬onConveyor q:=by
      intro hh
      exact h q hq (by simpa using hh.2)
    simpa [successorEquiv,successorSite,hn] using hq
  · intro hp
    have hn:¬onConveyor p:=by
      intro hh
      exact h p hp (by simpa using hh.2)
    exact Finset.mem_map.mpr ⟨p,hp,by simp [successorEquiv,successorSite,hn]⟩

theorem actualConveyorOrbitSupport (B:Finset Site) (f:Finset Site→ℂ) (k:ℤ)
    (hk : k∉rowHitShifts B ({-1,0}:Finset ℤ)) :
    f (successorCloud (verticalShiftCloud k B))-f (verticalShiftCloud k B)=0:=by
  rw [conveyorCloud_fixed_withoutRows]
  · simp
  · intro p hp hd
    exact hk ((rowHitShift_iff _ _ _).mpr ⟨p,hp,hd⟩)

theorem actualConveyorRowOrbitCard (B:Finset Site) :
    (rowHitShifts B ({-1,0}:Finset ℤ)).card≤2*B.card:=by
  have h:=rowHitShifts_card B ({-1,0}:Finset ℤ)
  norm_num at h
  omega

#print axioms rowHitShift_iff
#print axioms actualConveyorOrbitSupport
#print axioms actualConveyorRowOrbitCard
end
end ASEPTwoPin

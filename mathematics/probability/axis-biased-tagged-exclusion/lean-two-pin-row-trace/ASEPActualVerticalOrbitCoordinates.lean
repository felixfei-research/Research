import ASEPActualVerticalOrbitRowSupport
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section

def cloudBottom (B:Finset Site) (h:B.Nonempty) : ℤ :=
  (B.image Prod.snd).min' (Finset.image_nonempty.mpr h)
theorem cloudBottom_le (B:Finset Site) (h:B.Nonempty) (p:Site) (hp:p∈B) :
    cloudBottom B h≤p.2:=Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
theorem cloudBottom_attain (B:Finset Site) (h:B.Nonempty) :
    ∃ p∈B,p.2=cloudBottom B h:=Finset.mem_image.mp (Finset.min'_mem _ _)
theorem shiftNonempty (k:ℤ) (B:Finset Site) (h:B.Nonempty) :
    (verticalShiftCloud k B).Nonempty:=Finset.map_nonempty.mpr h

theorem cloudBottom_shift (k:ℤ) (B:Finset Site) (h:B.Nonempty) :
    cloudBottom (verticalShiftCloud k B) (shiftNonempty k B h)=cloudBottom B h+k:=by
  apply le_antisymm
  · obtain ⟨p,hp,he⟩:=cloudBottom_attain B h
    have hp':verticalShiftSite k p∈verticalShiftCloud k B:=Finset.mem_map.mpr ⟨p,hp,rfl⟩
    have hh:=cloudBottom_le _ (shiftNonempty k B h) _ hp'
    change _≤p.2+k at hh
    rwa [he] at hh
  · obtain ⟨p,hp,he⟩:=cloudBottom_attain (verticalShiftCloud k B) (shiftNonempty k B h)
    obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hp
    change q.2+k=_ at he
    rw [←he]
    exact add_le_add_right (cloudBottom_le B h q hq) k

theorem verticalShiftCloud_add (j k:ℤ) (B:Finset Site) :
    verticalShiftCloud j (verticalShiftCloud k B)=verticalShiftCloud (k+j) B:=by
  ext p;unfold verticalShiftCloud
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hp
    obtain ⟨r,hr,rfl⟩:=Finset.mem_map.mp hq
    exact Finset.mem_map.mpr ⟨r,hr,by simp [verticalShiftEquiv,verticalShiftSite,add_assoc]⟩
  · intro hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hp
    exact Finset.mem_map.mpr ⟨verticalShiftSite k q,Finset.mem_map.mpr ⟨q,hq,rfl⟩,by simp [verticalShiftEquiv,verticalShiftSite,add_assoc]⟩

theorem verticalShiftCloud_zero (B:Finset Site) : verticalShiftCloud 0 B=B:=by
  ext p;unfold verticalShiftCloud
  simp [verticalShiftEquiv,verticalShiftSite]

def BottomCloud := {B:Finset Site // ∃ h:B.Nonempty, cloudBottom B h=0}
def positiveCloud := {B:Finset Site // B.Nonempty}
def orbitRep (B:positiveCloud) : BottomCloud :=
  ⟨verticalShiftCloud (-(cloudBottom B.val B.property)) B.val,
    ⟨shiftNonempty _ _ B.property,by rw [cloudBottom_shift _ _ B.property];omega⟩⟩

def orbitAssemble (p:BottomCloud×ℤ) : positiveCloud :=
  ⟨verticalShiftCloud p.2 p.1.val,shiftNonempty _ _ p.1.property.choose⟩

def orbitCoords (B:positiveCloud) : BottomCloud×ℤ := (orbitRep B,cloudBottom B.val B.property)

theorem orbitAssemble_coords (B:positiveCloud) : orbitAssemble (orbitCoords B)=B:=by
  apply Subtype.ext
  change verticalShiftCloud (cloudBottom B.val B.property) (verticalShiftCloud (-cloudBottom B.val B.property) B.val)=B.val
  rw [verticalShiftCloud_add,neg_add_cancel,verticalShiftCloud_zero]

theorem orbitCoords_assemble (p:BottomCloud×ℤ) : orbitCoords (orbitAssemble p)=p:=by
  rcases p with ⟨B,k⟩
  have he : cloudBottom (verticalShiftCloud k B.val) (shiftNonempty k B.val B.property.choose)=k:=by
    rw [cloudBottom_shift _ _ B.property.choose,B.property.choose_spec,zero_add]
  apply Prod.ext
  · apply Subtype.ext
    change verticalShiftCloud (-(cloudBottom (verticalShiftCloud k B.val) (shiftNonempty k B.val B.property.choose))) (verticalShiftCloud k B.val)=B.val
    rw [he,verticalShiftCloud_add,add_neg_cancel,verticalShiftCloud_zero]
  · exact he

def actualVerticalOrbitEquiv : positiveCloud≃BottomCloud×ℤ :=
  ⟨orbitCoords,orbitAssemble,orbitAssemble_coords,orbitCoords_assemble⟩

theorem actualVerticalOrbitFreeness (B:Finset Site) (h:B.Nonempty) (j k:ℤ)
    (he:verticalShiftCloud j B=verticalShiftCloud k B):j=k:=by
  have he' : (⟨verticalShiftCloud j B,shiftNonempty j B h⟩:positiveCloud)=⟨verticalShiftCloud k B,shiftNonempty k B h⟩:=Subtype.ext he
  have h1:=congrArg (fun A:positiveCloud=>cloudBottom A.val A.property) he'
  change cloudBottom (verticalShiftCloud j B) (shiftNonempty j B h)=cloudBottom (verticalShiftCloud k B) (shiftNonempty k B h) at h1
  rw [cloudBottom_shift _ _ h,cloudBottom_shift _ _ h] at h1
  omega

#print axioms actualVerticalOrbitEquiv
#print axioms actualVerticalOrbitFreeness
end
end ASEPTwoPin

import ASEPActualProjectionIdempotence
open Finset BigOperators ENNReal MeasureTheory Set
namespace ASEPTwoPin
noncomputable section

def horizontalShiftSite (k:ℤ) (p:Site):Site:=(p.1+k,p.2)
def horizontalShiftEquiv (k:ℤ):Site≃Site:=
  ⟨horizontalShiftSite k,horizontalShiftSite (-k),by intro p;simp [horizontalShiftSite],by intro p;simp [horizontalShiftSite]⟩
def horizontalShiftCloud (k:ℤ) (B:Finset Site):Finset Site:=B.map (horizontalShiftEquiv k).toEmbedding

theorem horizontalShiftCloud_card (k:ℤ) (B:Finset Site):(horizontalShiftCloud k B).card=B.card:=by simp [horizontalShiftCloud]
theorem horizontalShiftNonempty (k:ℤ) (B:Finset Site) (h:B.Nonempty):(horizontalShiftCloud k B).Nonempty:=Finset.map_nonempty.mpr h

theorem horizontalShiftCloud_add (j k:ℤ) (B:Finset Site):
    horizontalShiftCloud j (horizontalShiftCloud k B)=horizontalShiftCloud (k+j) B:=by
  ext p;unfold horizontalShiftCloud
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hp
    obtain ⟨r,hr,rfl⟩:=Finset.mem_map.mp hq
    exact Finset.mem_map.mpr ⟨r,hr,by simp [horizontalShiftEquiv,horizontalShiftSite,add_assoc]⟩
  · intro hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hp
    exact Finset.mem_map.mpr ⟨horizontalShiftSite k q,Finset.mem_map.mpr ⟨q,hq,rfl⟩,by simp [horizontalShiftEquiv,horizontalShiftSite,add_assoc]⟩

theorem horizontalShiftCloud_zero (B:Finset Site):horizontalShiftCloud 0 B=B:=by
  ext p;unfold horizontalShiftCloud;simp [horizontalShiftEquiv,horizontalShiftSite]

theorem horizontalVerticalCommute (j k:ℤ) (B:Finset Site):
    horizontalShiftCloud j (verticalShiftCloud k B)=verticalShiftCloud k (horizontalShiftCloud j B):=by
  unfold horizontalShiftCloud verticalShiftCloud
  rw [Finset.map_map,Finset.map_map]
  congr 1

def cloudLeft (B:Finset Site) (h:B.Nonempty):ℤ:=(B.image Prod.fst).min' (Finset.image_nonempty.mpr h)
theorem cloudLeft_le (B:Finset Site) (h:B.Nonempty) (p:Site) (hp:p∈B):cloudLeft B h≤p.1:=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
theorem cloudLeft_attain (B:Finset Site) (h:B.Nonempty):∃ p∈B,p.1=cloudLeft B h:=
  Finset.mem_image.mp (Finset.min'_mem _ _)

theorem cloudLeft_horizontal (k:ℤ) (B:Finset Site) (h:B.Nonempty):
    cloudLeft (horizontalShiftCloud k B) (horizontalShiftNonempty k B h)=cloudLeft B h+k:=by
  apply le_antisymm
  · obtain ⟨p,hp,he⟩:=cloudLeft_attain B h
    have hp':horizontalShiftSite k p∈horizontalShiftCloud k B:=Finset.mem_map.mpr ⟨p,hp,rfl⟩
    have hh:=cloudLeft_le _ (horizontalShiftNonempty k B h) _ hp'
    change _≤p.1+k at hh;rwa [he] at hh
  · obtain ⟨p,hp,he⟩:=cloudLeft_attain (horizontalShiftCloud k B) (horizontalShiftNonempty k B h)
    obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hp
    change q.1+k=_ at he
    rw [←he];exact add_le_add_right (cloudLeft_le B h q hq) k

theorem cloudBottom_horizontal (k:ℤ) (B:Finset Site) (h:B.Nonempty):
    cloudBottom (horizontalShiftCloud k B) (horizontalShiftNonempty k B h)=cloudBottom B h:=by
  apply le_antisymm
  · obtain ⟨p,hp,he⟩:=cloudBottom_attain B h
    have hp':horizontalShiftSite k p∈horizontalShiftCloud k B:=Finset.mem_map.mpr ⟨p,hp,rfl⟩
    have hh:=cloudBottom_le _ (horizontalShiftNonempty k B h) _ hp'
    change _≤p.2 at hh; rwa [he] at hh
  · obtain ⟨p,hp,he⟩:=cloudBottom_attain (horizontalShiftCloud k B) (horizontalShiftNonempty k B h)
    obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hp
    change q.2=_ at he
    rw [←he];exact cloudBottom_le B h q hq

def horizontalBottomDegreeShift (n:ℕ) (k:ℤ) (A:BottomDegreeCloud n):BottomDegreeCloud n:=
  ⟨⟨horizontalShiftCloud k A.val.val,
    ⟨horizontalShiftNonempty k A.val.val A.val.property.choose,
      (cloudBottom_horizontal k A.val.val A.val.property.choose).trans A.val.property.choose_spec⟩⟩,
    (horizontalShiftCloud_card _ _).trans A.property⟩

def JointDegreeRep (n:ℕ):={A:BottomDegreeCloud n//cloudLeft A.val.val A.val.property.choose=0}

def jointRep (n:ℕ) (A:BottomDegreeCloud n):JointDegreeRep n:=
  ⟨horizontalBottomDegreeShift n (-cloudLeft A.val.val A.val.property.choose) A,
    by change cloudLeft (horizontalShiftCloud _ A.val.val) _=0
       rw [cloudLeft_horizontal _ _ A.val.property.choose];omega⟩

def jointHorizontalCoords (n:ℕ) (A:BottomDegreeCloud n):JointDegreeRep n×ℤ :=
  (jointRep n A,cloudLeft A.val.val A.val.property.choose)

def jointHorizontalAssemble (n:ℕ) (p:JointDegreeRep n×ℤ):BottomDegreeCloud n:=
  horizontalBottomDegreeShift n p.2 p.1.val

theorem jointHorizontalAssemble_coords (n:ℕ) (A:BottomDegreeCloud n):
    jointHorizontalAssemble n (jointHorizontalCoords n A)=A:=by
  apply Subtype.ext;apply Subtype.ext
  change horizontalShiftCloud (cloudLeft A.val.val A.val.property.choose) (horizontalShiftCloud (-cloudLeft A.val.val A.val.property.choose) A.val.val)=A.val.val
  rw [horizontalShiftCloud_add,neg_add_cancel,horizontalShiftCloud_zero]

theorem jointHorizontalCoords_assemble (n:ℕ) (p:JointDegreeRep n×ℤ):
    jointHorizontalCoords n (jointHorizontalAssemble n p)=p:=by
  rcases p with ⟨A,k⟩
  have he:cloudLeft (horizontalShiftCloud k A.val.val.val) (horizontalShiftNonempty k A.val.val.val A.val.val.property.choose)=k:=by
    rw [cloudLeft_horizontal _ _ A.val.val.property.choose,A.property,zero_add]
  apply Prod.ext
  · apply Subtype.ext;apply Subtype.ext;apply Subtype.ext
    change horizontalShiftCloud (-(cloudLeft (horizontalShiftCloud k A.val.val.val) _)) (horizontalShiftCloud k A.val.val.val)=A.val.val.val
    rw [he,horizontalShiftCloud_add,add_neg_cancel,horizontalShiftCloud_zero]
  · exact he

def actualJointHorizontalEquiv (n:ℕ):BottomDegreeCloud n≃JointDegreeRep n×ℤ :=
  ⟨jointHorizontalCoords n,jointHorizontalAssemble n,jointHorizontalAssemble_coords n,jointHorizontalCoords_assemble n⟩

def actualJointOrbitEquiv (n:ℕ):DegreeCloud n≃JointDegreeRep n×(ℤ×ℤ):=
  (actualDegreeOrbitEquiv n).trans ((Equiv.prodCongr (actualJointHorizontalEquiv n) (Equiv.refl ℤ)).trans (Equiv.prodAssoc _ _ _))

theorem actualJointOrbit_assemble (n:ℕ) (q:JointDegreeRep n×(ℤ×ℤ)):
    ((actualJointOrbitEquiv n).symm q).val.val=
       verticalShiftCloud q.2.2 (horizontalShiftCloud q.2.1 q.1.val.val.val):=rfl

#print axioms actualJointOrbitEquiv
#print axioms actualJointOrbit_assemble
end
end ASEPTwoPin

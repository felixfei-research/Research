import ASEPActualAdjointPinDegreeSum
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def unSqueezeSite (a:Site):Site:=
  if a.2=0 ∧ 0≤a.1 then (a.1+1,0) else a

def squeezeSite (a:Site):Site:=
  if a.2=0 ∧ 0<a.1 then (a.1-1,0) else a

theorem unSqueezeSite_nonzero (a:Site):unSqueezeSite a≠(0,0):=by
  rcases a with ⟨x,y⟩
  unfold unSqueezeSite
  dsimp
  split_ifs with h
  · intro he
    have hx:=congrArg Prod.fst he
    dsimp at hx
    omega
  · intro he
    have hx:=congrArg Prod.fst he
    have hy:=congrArg Prod.snd he
    dsimp at hx hy
    exact h ⟨hy,by omega⟩

theorem squeeze_unSqueeze (a:Site):squeezeSite (unSqueezeSite a)=a:=by
  rcases a with ⟨x,y⟩
  unfold unSqueezeSite
  dsimp
  split_ifs with h
  · rcases h with ⟨rfl,hx⟩
    unfold squeezeSite
    simp only [Prod.snd,Prod.fst, true_and]
    rw [if_pos (by omega)]
    congr 1
    omega
  · unfold squeezeSite
    simp only [Prod.snd,Prod.fst]
    rw [if_neg (by intro hh;exact h ⟨hh.1,hh.2.le⟩)]

theorem unSqueeze_squeeze (a:Site) (ha:a≠(0,0)):unSqueezeSite (squeezeSite a)=a:=by
  rcases a with ⟨x,y⟩
  unfold squeezeSite
  dsimp
  split_ifs with h
  · rcases h with ⟨rfl,hx⟩
    unfold unSqueezeSite
    simp only [Prod.snd,Prod.fst,true_and]
    rw [if_pos (by omega)]
    congr 1
    omega
  · unfold unSqueezeSite
    simp only [Prod.snd,Prod.fst]
    rw [if_neg]
    intro hh
    have hz:x=0:=by have hneg:¬0<x:=fun hp=>h ⟨hh.1,hp⟩;omega
    exact ha (Prod.ext hz hh.1)

def actualSqueezeEquiv:Site≃{a:Site//a≠(0,0)}:=
  ⟨fun a=>⟨unSqueezeSite a,unSqueezeSite_nonzero a⟩,fun a=>squeezeSite a,
    squeeze_unSqueeze,fun a=>Subtype.ext (unSqueeze_squeeze a a.property)⟩

def squeezedNeighbor (a b:Site):Prop:=neighbor (unSqueezeSite a) (unSqueezeSite b)

theorem squeezedNeighbor_symm (a b:Site):squeezedNeighbor a b↔squeezedNeighbor b a:=neighbor_symm _ _

theorem unSqueeze_horizontal (x y:ℤ):
    squeezedNeighbor (x,y) (x+1,y)↔¬(y=0∧x= -1):=by
  unfold squeezedNeighbor unSqueezeSite neighbor
  dsimp
  by_cases hy:y=0
  · subst y
    simp only [true_and]
    by_cases hx:0≤x
    · rw [if_pos hx,if_pos (by omega)]
      norm_num [abs_sub_comm]
      omega
    · by_cases hx1:0≤x+1
      · have he:x= -1:=by omega
        subst x;norm_num
      · rw [if_neg hx,if_neg hx1]
        norm_num
        omega
  · simp [hy]

theorem squeezedNeighbor_vertical_up (x y:ℤ):
    squeezedNeighbor (x,y) (x,y+1)↔¬(0≤x∧(y= -1∨y=0)):=by
  unfold squeezedNeighbor unSqueezeSite neighbor
  dsimp
  by_cases hx:0≤x
  · by_cases hy:y=0
    · subst y;simp [hx]
    · by_cases hy1:y+1=0
      · have he:y= -1:=by omega
        subst y;simp [hx]
      · simp [hx,hy,hy1]
        omega
  · simp [hx]

theorem squeezedNeighbor_diagonal_up (x:ℤ) (hx:0≤x):
    squeezedNeighbor (x,0) (x+1,1):=by
  unfold squeezedNeighbor unSqueezeSite neighbor
  norm_num [hx]

theorem squeezedNeighbor_diagonal_down (x:ℤ) (hx:0≤x):
    squeezedNeighbor (x,0) (x+1,-1):=by
  unfold squeezedNeighbor unSqueezeSite neighbor
  norm_num [hx]

#print axioms actualSqueezeEquiv
#print axioms unSqueeze_horizontal
#print axioms squeezedNeighbor_vertical_up
#print axioms squeezedNeighbor_diagonal_up
#print axioms squeezedNeighbor_diagonal_down
end
end ASEPTwoPin

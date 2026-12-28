import ASEPActualSqueezeGeometry
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

def squeezedForward (a b:Site):Prop:=
  (b=(a.1+1,a.2) ∧ ¬(a.2=0∧a.1= -1)) ∨
  (b=(a.1,a.2+1) ∧ ¬(0≤a.1∧(a.2= -1∨a.2=0))) ∨
  (a.2=0 ∧ 0≤a.1 ∧ (b=(a.1+1,1)∨b=(a.1+1,-1)))

theorem squeezedForward_neighbor (a b:Site) (h:squeezedForward a b):squeezedNeighbor a b:=by
  rcases a with ⟨x,y⟩
  rcases h with h|h|h
  · rcases h with ⟨rfl,h⟩;exact (unSqueeze_horizontal x y).2 h
  · rcases h with ⟨rfl,h⟩;exact (squeezedNeighbor_vertical_up x y).2 h
  · rcases h with ⟨hy,hx,rfl|rfl⟩
    · dsimp at hy hx;subst y;exact squeezedNeighbor_diagonal_up x hx
    · dsimp at hy hx;subst y;exact squeezedNeighbor_diagonal_down x hx

theorem squeezedNeighbor_class (a b:Site):squeezedNeighbor a b↔squeezedForward a b∨squeezedForward b a:=by
  constructor
  · rcases a with ⟨x,y⟩
    rcases b with ⟨z,w⟩
    unfold squeezedNeighbor unSqueezeSite neighbor squeezedForward
    dsimp
    split_ifs with h1 h2
    all_goals
      intro h
      simp only [Prod.mk.injEq,Prod.fst,Prod.snd] at *
      rcases h with ⟨h,h'⟩|⟨h,h'⟩
      all_goals
        rw [abs_eq (by norm_num:0≤(1:ℤ))] at h'
        omega
  · rintro (h|h)
    · exact squeezedForward_neighbor a b h
    · exact (squeezedNeighbor_symm a b).2 (squeezedForward_neighbor b a h)

#print axioms squeezedNeighbor_class
end
end ASEPTwoPin

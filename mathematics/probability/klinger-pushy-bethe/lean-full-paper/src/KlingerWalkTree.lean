import KlingerUniformChoice

noncomputable section
open Set Classical
namespace PushyBethe

def RootedWalkTree (b : ℕ) (W : Set Address) : Prop :=
  []∈W ∧ (∀ a∈W,rootedAddress b a) ∧ ∀ a∈W,∀ x,addressPrefix x a→x∈W

theorem actualWalkable_rootedTree {b k : ℕ} (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool) :
    RootedWalkTree b (actualWalkable hb r.toPolicy ω) := by
  refine ⟨⟨0,Finset.mem_insert_self _ _⟩,fun a ha=>((physical_static_tree_exact hb r ω a).mp ha).1,?_⟩
  exact fun a ha x hx=>actualWalkable_prefix hb r.toPolicy ω ha hx

def treeNeighbors (b : ℕ) (a : Address) : Finset Address :=
  if a=[] then physicalChildren b a else insert a.dropLast (physicalChildren b a)

def feasibleNeighbors (b : ℕ) (W : Set Address) (a : Address) : Finset Address :=
  (treeNeighbors b a).filter (fun y=>y∈W)

theorem parent_length {a : Address} (h : a≠[]) : a.dropLast.length+1=a.length := by
  rw [List.length_dropLast]
  have hl:=List.length_pos_iff.mpr h
  omega

theorem parent_prefix (a : Address) : addressPrefix a.dropLast a := by
  by_cases h:a=[]
  · subst a; exact addressPrefix_refl []
  · exact ⟨[a.getLast h],(List.dropLast_append_getLast h).symm⟩

theorem parent_not_child (b : ℕ) {a : Address} (ha:a≠[]) : a.dropLast∉physicalChildren b a := by
  intro h
  have hh:=childAddress_length (show a.dropLast∈childAddress (if a=[] then b+1 else b) a from h)
  have hl:=parent_length ha
  omega

theorem treeNeighbors_card (b : ℕ) (a : Address) : (treeNeighbors b a).card=b+1 := by
  have hc : (physicalChildren b a).card=(if a=[] then b+1 else b) := by
    unfold physicalChildren
    rw [Finset.card_image_of_injective _ (fun i j h=>List.singleton_inj.mp (List.append_cancel_left h)),Finset.card_range]
  by_cases h:a=[]
  · rw [treeNeighbors,if_pos h,hc,if_pos h]
  · rw [treeNeighbors,if_neg h,Finset.card_insert_of_notMem (parent_not_child b h),hc,if_neg h]

theorem feasibleNeighbors_card_le (b : ℕ) (W : Set Address) (a : Address) :
    (feasibleNeighbors b W a).card≤b+1 := by
  simpa [treeNeighbors_card] using Finset.card_filter_le (s:=treeNeighbors b a) (fun y=>y∈W)

theorem treeAdjacent_eq_neighbors (b : ℕ) (a y : Address) (ha : rootedAddress b a) :
    treeAdjacent b a y ↔ y∈treeNeighbors b a := by
  classical
  unfold treeAdjacent ActualWalkerState.children treeNeighbors
  by_cases h:a=[]
  · subst a
    simp only [if_true]
    change y∈childAddress (b+1) [] ∨ []∈childAddress (if y=[] then b+1 else b) y ↔ y∈physicalChildren b []
    simp only [physicalChildren_eq,if_pos rfl]
    constructor
    · rintro (hh|hh)
      · exact hh
      · have hl:=childAddress_length hh; simp at hl
    · exact Or.inl
  · rw [if_neg h,if_neg h,Finset.mem_insert]
    rw [physicalChildren_eq,if_neg h]
    constructor
    · rintro (hh|hh)
      · exact Or.inr hh
      · obtain ⟨j,hj,rfl⟩:=childAddress_mem.mp hh
        exact Or.inl (by simp)
    · rintro (rfl|hh)
      · right
        have hEq : a=a.dropLast++[a.getLast h] := (List.dropLast_append_getLast h).symm
        exact childAddress_mem.mpr ⟨_,ha a.dropLast (a.getLast h) [] (by simpa using hEq),hEq⟩
      · exact Or.inl hh

#print axioms actualWalkable_rootedTree
#print axioms treeAdjacent_eq_neighbors
end PushyBethe

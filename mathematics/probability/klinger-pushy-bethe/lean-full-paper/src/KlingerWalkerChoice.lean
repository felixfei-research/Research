import KlingerWalkTree

noncomputable section
open Set MeasureTheory Classical
open scoped BigOperators ENNReal
namespace PushyBethe

inductive WalkConvention
  | attempted
  | feasible

def proposalSet (b : ℕ) (W : Set Address) (c : WalkConvention) (a : Address) : Finset Address :=
  match c with
  | .attempted => treeNeighbors b a
  | .feasible => if (feasibleNeighbors b W a).Nonempty then feasibleNeighbors b W a else {a}

theorem proposalSet_nonempty (b : ℕ) (W : Set Address) (c : WalkConvention) (a : Address) :
    (proposalSet b W c a).Nonempty := by
  cases c with
  | attempted => exact Finset.card_pos.mp (by simp [proposalSet,treeNeighbors_card])
  | feasible => unfold proposalSet; split_ifs; assumption; simp

theorem proposalSet_card_le (b : ℕ) (W : Set Address) (c : WalkConvention) (a : Address) :
    (proposalSet b W c a).card≤b+1 := by
  cases c with
  | attempted => simp [proposalSet,treeNeighbors_card]
  | feasible =>
    unfold proposalSet
    split_ifs
    · exact feasibleNeighbors_card_le b W a
    · simp

abbrev WalkerSeed (b : ℕ) := Fin ((b+1).factorial)

def chooseProposal (b : ℕ) (W : Set Address) (c : WalkConvention) (a : Address) (u : WalkerSeed b) : Address :=
  let F:=proposalSet b W c a
  let d:=Finset.card F
  let e : {x // x∈F} ≃ Fin d := Fintype.equivFinOfCardEq (by simp [d])
  (e.symm (uniformIndex (Finset.card_pos.mpr (proposalSet_nonempty b W c a)) u)).val

theorem chooseProposal_mem (b : ℕ) (W : Set Address) (c : WalkConvention) (a : Address) (u : WalkerSeed b) :
    chooseProposal b W c a u∈proposalSet b W c a := by
  unfold chooseProposal; exact Subtype.property _

theorem chooseProposal_uniform (b : ℕ) (W : Set Address) (c : WalkConvention) (a y : Address)
    (hy:y∈proposalSet b W c a) :
    uniformFiniteLaw (WalkerSeed b) {u | chooseProposal b W c a u=y} =
      ((proposalSet b W c a).card:ℝ≥0∞)⁻¹ := by
  let F:=proposalSet b W c a
  let d:=F.card
  let e : {x // x∈F} ≃ Fin d := Fintype.equivFinOfCardEq (by simp [d])
  have hD : 0<d := Finset.card_pos.mpr (proposalSet_nonempty b W c a)
  have he : {u : WalkerSeed b | chooseProposal b W c a u=y}={u | uniformIndex hD u=e ⟨y,hy⟩} := by
    ext u
    simp only [mem_setOf_eq]
    change (e.symm (uniformIndex hD u)).val=y ↔ _
    constructor
    · intro h
      exact (e.symm_apply_eq.mp (Subtype.ext h))
    · intro h
      rw [h,e.symm_apply_apply]
  rw [he]
  exact uniformIndex_singleton (Nat.factorial_pos _) hD
    (Nat.dvd_factorial hD (proposalSet_card_le b W c a)) _

def walkNext (b : ℕ) (W : Set Address) (c : WalkConvention) (a : Address) (u : WalkerSeed b) : Address :=
  let y:=chooseProposal b W c a u
  if y∈feasibleNeighbors b W a then y else a

theorem walkNext_valid (b : ℕ) (W : Set Address) (c : WalkConvention) {a : Address} (ha:a∈W) (u : WalkerSeed b) :
    walkNext b W c a u∈W := by
  simp only [walkNext]
  split_ifs with h
  · exact (Finset.mem_filter.mp h).2
  · exact ha

theorem walkNext_neighbor_or_hold (b : ℕ) (W : Set Address) (c : WalkConvention) (a : Address) (u : WalkerSeed b) :
    walkNext b W c a u∈treeNeighbors b a ∨ walkNext b W c a u=a := by
  simp only [walkNext]
  split_ifs with h
  · exact Or.inl (Finset.mem_filter.mp h).1
  · exact Or.inr rfl

theorem chooseProposal_contains_feasible (b : ℕ) (W : Set Address) (c : WalkConvention) (a y : Address)
    (h:y∈feasibleNeighbors b W a) : y∈proposalSet b W c a := by
  cases c with
  | attempted => exact (Finset.mem_filter.mp h).1
  | feasible => simp [proposalSet,show (feasibleNeighbors b W a).Nonempty from ⟨y,h⟩,h]

theorem walkNext_transition (b : ℕ) (W : Set Address) (c : WalkConvention) (a y : Address)
    (h:y∈feasibleNeighbors b W a) (hne:y≠a) :
    uniformFiniteLaw (WalkerSeed b) {u | walkNext b W c a u=y} =
      ((proposalSet b W c a).card:ℝ≥0∞)⁻¹ := by
  have he : {u : WalkerSeed b | walkNext b W c a u=y}={u | chooseProposal b W c a u=y} := by
    ext u
    unfold walkNext
    simp only [mem_setOf_eq]
    split_ifs with hh
    · rfl
    · exact ⟨fun he=>False.elim (hne he.symm),fun he=>False.elim (hh (he ▸ h))⟩
  rw [he]
  exact chooseProposal_uniform b W c a y (chooseProposal_contains_feasible b W c a y h)

#print axioms chooseProposal_uniform
#print axioms walkNext_transition
end PushyBethe

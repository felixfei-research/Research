import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic
open Finset BigOperators
namespace ASEPPlaquette
abbrev State := Finset (Fin 4)

def next (i:Fin 4) := i+1

def lswap (i:Fin 4) (B:State) : State := B.map (Equiv.swap i (next i)).toEmbedding

def occupiedMove (i:Fin 4) (B:State) : Prop := i∈B ∧ next i∉B

def vacantMove (i:Fin 4) (B:State) : Prop := i∉B ∧ next i∈B

instance (i:Fin 4) (B:State) : Decidable (occupiedMove i B) := inferInstanceAs (Decidable (i∈B ∧ next i∉B))
instance (i:Fin 4) (B:State) : Decidable (vacantMove i B) := inferInstanceAs (Decidable (i∉B ∧ next i∈B))

def sector (n:ℕ) : Finset State := Finset.univ.filter (fun B=>B.card=n)

def canonical (n:ℕ) : State := Finset.univ.filter (fun i=>i.val<n)

def bubble (B:State) : State := if vacantMove 0 B then lswap 0 B else if vacantMove 1 B then lswap 1 B else if vacantMove 2 B then lswap 2 B else B

def bubbleIter : ℕ→State→State
  | 0,B=>B
  | k+1,B=>bubble (bubbleIter k B)

theorem next_ne (i:Fin 4) : next i≠i := by decide+revert

theorem lswap_inv (i:Fin 4) (B:State) : lswap i (lswap i B)=B := by
  ext x; simp only [lswap,Finset.mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a,⟨b,hb,rfl⟩,rfl⟩;simpa using hb
  · intro h;exact ⟨Equiv.swap i (next i) x,⟨x,h,rfl⟩,by simp⟩

theorem lswap_mem (i:Fin 4) (x:Fin 4) (B:State) : x∈lswap i B↔Equiv.swap i (next i) x∈B := by
  simp only [lswap,Finset.mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a,ha,rfl⟩;simpa using ha
  · intro h;exact ⟨Equiv.swap i (next i) x,h,by simp⟩

theorem lswap_card (i:Fin 4) (B:State) : (lswap i B).card=B.card:=by simp [lswap]

theorem lswap_occ_vac (i:Fin 4) (B:State) : occupiedMove i (lswap i B)↔vacantMove i B := by
  simp [occupiedMove,vacantMove,lswap_mem,and_comm]

theorem lswap_vac_occ (i:Fin 4) (B:State) : vacantMove i (lswap i B)↔occupiedMove i B := by
  simp [occupiedMove,vacantMove,lswap_mem,and_comm]

theorem actualCycleBalance : ∀ B:State,
    (∑ i:Fin 4, if occupiedMove i B then (1:ℕ) else 0)=∑ i:Fin 4, if vacantMove i B then (1:ℕ) else 0 := by decide

theorem bubble_sorted : ∀ B:State,bubbleIter 6 B=canonical B.card := by decide

theorem all_state_count : (Finset.univ:Finset State).card=16 := by decide

theorem bubble_card (B:State) : (bubble B).card=B.card:=by unfold bubble;split_ifs <;> simp [lswap_card]

theorem bubbleIter_card (k:ℕ) (B:State) : (bubbleIter k B).card=B.card := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bubbleIter,bubble_card,ih]

theorem bubble_step (B:State) : bubble B=B ∨ ∃ i:Fin 4, bubble B=lswap i B := by
  unfold bubble;split_ifs
  · exact Or.inr ⟨0,rfl⟩
  · exact Or.inr ⟨1,rfl⟩
  · exact Or.inr ⟨2,rfl⟩
  · exact Or.inl rfl

#print axioms actualCycleBalance
#print axioms bubble_sorted
#print axioms all_state_count
#print axioms bubbleIter_card
end ASEPPlaquette

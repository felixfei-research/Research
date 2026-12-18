import FA1FLineCoupledAncestry
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
open scoped BigOperators
noncomputable section
namespace FA1FLine

abbrev Tracked := Layout × ℤ

def healsTrack (a : Ring) (y : Tracked) : Bool :=
  decide (a.1=y.2) && !a.2 && (y.1 (a.1-1) || y.1 (a.1+1))

def markedRefresh (a : Ring) (y : Tracked) : Tracked :=
  (refresh a y.1, if healsTrack a y then
    if y.1 (a.1-1) then a.1-1 else a.1+1 else y.2)

lemma healsTrack_spec (a : Ring) (y : Tracked) :
    healsTrack a y = true ↔ a.1=y.2 ∧ a.2=false ∧ (y.1 (a.1-1) || y.1 (a.1+1)) = true := by
  simp [healsTrack,and_assoc]

lemma markedRefresh_vacancy (a : Ring) (y : Tracked) (h : y.1 y.2 = true) :
    (markedRefresh a y).1 (markedRefresh a y).2 = true := by
  by_cases H : healsTrack a y = true
  · obtain ⟨hm,hb,HL⟩ := (healsTrack_spec a y).mp H
    by_cases hn : y.1 (a.1-1)=true
    · simp [markedRefresh,H,hn,refresh,show a.1-1≠a.1 by omega]
    · have hn' : y.1 (a.1+1)=true := by simpa [Bool.eq_false_of_not_eq_true hn] using HL
      simp [markedRefresh,H,hn,refresh,show a.1+1≠a.1 by omega,hn']
  · change refresh a y.1 (if healsTrack a y then _ else y.2)=true
    rw [if_neg H]
    unfold refresh
    split
    · rename_i C
      by_cases ha : a.2 = true
      · exact ha
      · exact (H ((healsTrack_spec a y).mpr ⟨C.1.symm,Bool.eq_false_of_not_eq_true ha,C.2⟩)).elim
    · exact h

def increment (a : Ring) (y : Tracked) : ℕ := if healsTrack a y then 1 else 0

lemma markedRefresh_step_dist (a : Ring) (y : Tracked) :
    Int.natAbs ((markedRefresh a y).2-y.2) ≤ increment a y := by
  unfold markedRefresh increment
  by_cases H : healsTrack a y = true
  · have E := ((healsTrack_spec a y).mp H).1
    simp only [H,if_true]
    split
    · rw [show a.1-1-y.2 = (-1:ℤ) by omega]; decide
    · rw [show a.1+1-y.2 = (1:ℤ) by omega]; decide
  · simp [H]

def runMarked : List Ring → Tracked → Tracked × ℕ
  | [], y => (y,0)
  | a::l, y =>
    let r := runMarked l (markedRefresh a y)
    (r.1,increment a y+r.2)

theorem runMarked_layout (l : List Ring) (y : Tracked) :
    (runMarked l y).1.1=run l y.1 := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih =>
    change (runMarked l (markedRefresh a y)).1.1=run l (refresh a y.1)
    exact ih _

theorem runMarked_tracks_vacancy (l : List Ring) (y : Tracked) (h : y.1 y.2 = true) :
    (runMarked l y).1.1 (runMarked l y).1.2 = true := by
  induction l generalizing y with
  | nil => exact h
  | cons a l ih => exact ih _ (markedRefresh_vacancy a y h)

theorem runMarked_dist_le_count (l : List Ring) (y : Tracked) :
    Int.natAbs ((runMarked l y).1.2-y.2) ≤ (runMarked l y).2 := by
  induction l generalizing y with
  | nil => simp [runMarked]
  | cons a l ih =>
    change Int.natAbs ((runMarked l (markedRefresh a y)).1.2-y.2) ≤ _
    rw [show (runMarked l (markedRefresh a y)).1.2-y.2 =
      ((runMarked l (markedRefresh a y)).1.2-(markedRefresh a y).2)+((markedRefresh a y).2-y.2) by ring]
    exact (Int.natAbs_add_le ..).trans ((Nat.add_le_add (ih _) (markedRefresh_step_dist a y)).trans_eq (Nat.add_comm ..))

#print axioms runMarked_tracks_vacancy
#print axioms runMarked_dist_le_count
end FA1FLine

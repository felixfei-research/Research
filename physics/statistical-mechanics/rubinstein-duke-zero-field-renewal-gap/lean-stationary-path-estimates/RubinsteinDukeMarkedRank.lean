import RubinsteinDukeProductStationarity

open Finset
namespace RubinsteinDuke

def actualRank {n : ℕ} (S : Finset (Fin (n+1))) (r : Fin (n+1)) : ℕ :=
  (S.filter (· < r)).card+1

theorem active_adjacent_swap_order (n : ℕ) (i : Fin n) (S : Finset (Fin (n+1)))
    (h : activeEdge i.castSucc i.succ S) (r z : Fin (n+1)) (hr : r∈S) (hz : z∈S) :
    Equiv.swap i.castSucc i.succ r < Equiv.swap i.castSucc i.succ z ↔ r < z := by
  have hn : ¬ (i.castSucc∈S ∧ i.succ∈S) := by unfold activeEdge at h; tauto
  have hne : i.castSucc ≠ i.succ := by
    intro he
    have hh := congrArg Fin.val he
    simp at hh
  by_cases hrL : r=i.castSucc
  · subst r
    by_cases hzL : z=i.castSucc
    · subst z; simp
    · by_cases hzR : z=i.succ
      · subst z; exact (hn ⟨hr,hz⟩).elim
      · rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hzL hzR]
        have hzl : z.val ≠ i.val := fun he => hzL (Fin.ext he)
        have hzr : z.val ≠ i.val+1 := fun he => hzR (Fin.ext he)
        change i.val+1 < z.val ↔ i.val < z.val
        omega
  · by_cases hrR : r=i.succ
    · subst r
      by_cases hzL : z=i.castSucc
      · subst z; exact (hn ⟨hz,hr⟩).elim
      · by_cases hzR : z=i.succ
        · subst z; simp
        · rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hzL hzR]
          have hzl : z.val ≠ i.val := fun he => hzL (Fin.ext he)
          have hzr : z.val ≠ i.val+1 := fun he => hzR (Fin.ext he)
          change i.val < z.val ↔ i.val+1 < z.val
          omega
    · by_cases hzL : z=i.castSucc
      · subst z
        rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hrL hrR]
        have hrl : r.val ≠ i.val := fun he => hrL (Fin.ext he)
        have hrr : r.val ≠ i.val+1 := fun he => hrR (Fin.ext he)
        change r.val < i.val+1 ↔ r.val < i.val
        omega
      · by_cases hzR : z=i.succ
        · subst z
          rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hrL hrR]
          have hrl : r.val ≠ i.val := fun he => hrL (Fin.ext he)
          have hrr : r.val ≠ i.val+1 := fun he => hrR (Fin.ext he)
          change r.val < i.val ↔ r.val < i.val+1
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hrL hrR,Equiv.swap_apply_of_ne_of_ne hzL hzR]

theorem actualRank_bulk_swap (n : ℕ) (i : Fin n) (S : Finset (Fin (n+1)))
    (h : activeEdge i.castSucc i.succ S) (r : Fin (n+1)) (hr : r∈S) :
    actualRank (S.map (Equiv.swap i.castSucc i.succ).toEmbedding)
      (Equiv.swap i.castSucc i.succ r) = actualRank S r := by
  let e := Equiv.swap i.castSucc i.succ
  have he : (S.filter (· < r)).map e.toEmbedding = (S.map e.toEmbedding).filter (· < e r) := by
    ext z
    simp only [Finset.mem_map_equiv,Finset.mem_filter]
    constructor
    · rintro ⟨hs,hlt⟩
      refine ⟨hs,?_⟩
      have hlt' := (active_adjacent_swap_order n i S h (e.symm z) r hs hr).mpr hlt
      change e (e.symm z) < e r at hlt'
      rwa [e.apply_symm_apply] at hlt'
    · rintro ⟨hs,hlt⟩
      refine ⟨hs,?_⟩
      apply (active_adjacent_swap_order n i S h (e.symm z) r hs hr).mp
      change e (e.symm z) < e r
      rwa [e.apply_symm_apply]
  unfold actualRank
  change ((S.map e.toEmbedding).filter (· < e r)).card+1 = (S.filter (· < r)).card+1
  rw [← he,Finset.card_map]

theorem actualRank_valid {n : ℕ} (S : Finset (Fin (n+1))) (r : Fin (n+1)) (hr : r∈S) :
    1 ≤ actualRank S r ∧ actualRank S r ≤ S.card := by
  refine ⟨by unfold actualRank; omega,?_⟩
  have hs : S.filter (· < r) ⊆ S.erase r := by
    intro x hx
    have hm := Finset.mem_filter.mp hx
    exact Finset.mem_erase.mpr ⟨ne_of_lt hm.2,hm.1⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem hr] at hc
  have hp := Finset.card_pos.mpr ⟨r,hr⟩
  unfold actualRank
  omega

theorem actualRank_left_insert {n : ℕ} (S : Finset (Fin (n+1))) (r : Fin (n+1))
    (hr : r∈S) (h0 : (0:Fin (n+1))∉S) :
    actualRank (insert 0 S) r = actualRank S r+1 := by
  have hlt : (0:Fin (n+1)) < r := by
    have hrn : (0:Fin (n+1)) ≠ r := fun h => h0 (h ▸ hr)
    exact lt_of_le_of_ne (Fin.zero_le _) hrn
  unfold actualRank
  rw [Finset.filter_insert,if_pos hlt,Finset.card_insert_of_notMem]
  intro hh
  exact h0 (Finset.mem_filter.mp hh).1

theorem actualRank_left_erase {n : ℕ} (S : Finset (Fin (n+1))) (r : Fin (n+1))
    (hr : r∈S) (h0 : (0:Fin (n+1))∈S) (hne : r ≠ 0) :
    actualRank S r = actualRank (S.erase 0) r+1 := by
  have hlt : (0:Fin (n+1)) < r := lt_of_le_of_ne (Fin.zero_le _) hne.symm
  have hr' : r ∈ S.erase 0 := Finset.mem_erase.mpr ⟨hne,hr⟩
  have h0' : (0:Fin (n+1))∉S.erase 0 := Finset.notMem_erase _ _
  have hh := actualRank_left_insert (S.erase 0) r hr' h0'
  rwa [Finset.insert_erase h0] at hh

theorem actualRank_right_insert {n : ℕ} (S : Finset (Fin (n+1))) (r : Fin (n+1)) :
    actualRank (insert (Fin.last n) S) r = actualRank S r := by
  have hlt : ¬ Fin.last n < r := not_lt_of_ge (Fin.le_last _)
  unfold actualRank
  rw [Finset.filter_insert,if_neg hlt]

theorem actualRank_right_erase {n : ℕ} (S : Finset (Fin (n+1))) (r : Fin (n+1))
    (h : Fin.last n∈S) :
    actualRank (S.erase (Fin.last n)) r = actualRank S r := by
  have hh := actualRank_right_insert (S.erase (Fin.last n)) r
  rw [Finset.insert_erase h] at hh
  exact hh.symm

theorem actualRank_left_kill {n : ℕ} (S : Finset (Fin (n+1))) :
    actualRank S 0 = 1 := by
  unfold actualRank
  have he : S.filter (· < (0:Fin (n+1))) = ∅ := by ext x; simp
  rw [he,Finset.card_empty]

theorem actualRank_right_kill {n : ℕ} (S : Finset (Fin (n+1))) (h : Fin.last n∈S) :
    actualRank S (Fin.last n) = S.card := by
  unfold actualRank
  have he : S.filter (· < Fin.last n) = S.erase (Fin.last n) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨hx,hlt⟩
      exact ⟨ne_of_lt hlt,hx⟩
    · rintro ⟨hne,hx⟩
      exact ⟨hx,lt_of_le_of_ne (Fin.le_last _) hne⟩
  rw [he,Finset.card_erase_of_mem h]
  have hp := Finset.card_pos.mpr ⟨Fin.last n,h⟩
  omega

end RubinsteinDuke

#print axioms RubinsteinDuke.actualRank_bulk_swap
#print axioms RubinsteinDuke.actualRank_left_insert
#print axioms RubinsteinDuke.actualRank_left_erase
#print axioms RubinsteinDuke.actualRank_right_insert
#print axioms RubinsteinDuke.actualRank_right_erase
#print axioms RubinsteinDuke.actualRank_left_kill
#print axioms RubinsteinDuke.actualRank_right_kill

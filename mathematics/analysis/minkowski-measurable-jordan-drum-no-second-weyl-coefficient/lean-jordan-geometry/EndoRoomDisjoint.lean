import EndoOpenDoors
noncomputable section
namespace EndoJordan
open Set Filter Metric
open scoped Topology BigOperators
variable {D : ℝ} {q : ℕ} {A : ℕ→Bool}

theorem origin_strictMono (D : ℝ) (q : ℕ) : StrictMono (originX D q) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [origin_succ]
  have hI : 0 < interGap D q n := mul_pos (radius_pos _ _ _) (Real.exp_pos _)
  linarith [boxX_pos D q n]

theorem rooms_disjoint_blocks (h : 0<D) {n m : ℕ} (hn : n<m)
    (i : Fin (rows q n)) (j : Fin (2*rows q n))
    (i' : Fin (rows q m)) (j' : Fin (2*rows q m)) :
    Disjoint (room D q n (A n) i.val j.val) (room D q m (A m) i'.val j'.val) := by
  apply disjoint_left.mpr
  intro z a b
  have hR := roomRight_le_edge D q n (A n) j.val j.isLt
  have hL := origin_le_colX D q m (A m) j'.val
  have hO := (origin_strictMono D q).monotone (Nat.succ_le_of_lt hn)
  rw [origin_succ] at hO
  have hG : 0 < interGap D q n := mul_pos (radius_pos _ _ _) (Real.exp_pos _)
  change (colX D q n (A n) j.val ≤ z.1 ∧
    z.1≤ colX D q n (A n) j.val+roomWidth D q n (A n) j.val) ∧ _ at a
  change (colX D q m (A m) j'.val ≤ z.1 ∧ _) ∧ _ at b
  linarith [a.1.2,b.1.1]

theorem rooms_disjoint_rows (n : ℕ) {i i' : Fin (rows q n)} (hi : i < i')
    (j j' : Fin (2*rows q n)) :
    Disjoint (room D q n (A n) i.val j.val) (room D q n (A n) i'.val j'.val) := by
  apply disjoint_left.mpr
  intro z a b
  have hG := gap_pos D q n
  have hR := radius_pos D q n
  have he : (i.val : ℝ) + 1 ≤ (i'.val : ℝ) := by exact_mod_cast hi
  have H := mul_le_mul_of_nonneg_right he (add_nonneg hR.le hG.le)
  have aB := a.2.2
  have bF := b.2.1
  unfold rowY at aB bF
  nlinarith

theorem rooms_disjoint_columns (n : ℕ) (i : Fin (rows q n))
    {j j' : Fin (2*rows q n)} (hj : j < j') :
    Disjoint (room D q n (A n) i.val j.val) (room D q n (A n) i.val j'.val) := by
  apply disjoint_left.mpr
  intro z a b
  have H := colX_mono D q n (A n) (Nat.succ_le_of_lt hj)
  rw [colX_succ] at H
  linarith [gap_pos D q n,a.1.2,b.1.1]

abbrev RoomId (q : ℕ) := Σ n : ℕ, Fin (rows q n) × Fin (2*rows q n)
def closedRoomAt (D : ℝ) (q : ℕ) (A : ℕ→Bool) (i : RoomId q) : Set Plane :=
  room D q i.1 (A i.1) i.2.1.val i.2.2.val
def openRoomAt (D : ℝ) (q : ℕ) (A : ℕ→Bool) (i : RoomId q) : Set Plane :=
  interior (closedRoomAt D q A i)

theorem printed_closed_rooms_pairwise_disjoint (h : 0<D) :
    Pairwise (fun i j => Disjoint (closedRoomAt D q A i) (closedRoomAt D q A j)) := by
  rintro ⟨n,i,j⟩ ⟨m,i',j'⟩ hn
  by_cases e : n=m
  · subst m
    by_cases e' : i=i'
    · subst i'
      have H : j≠j' := by intro e; subst j'; exact hn rfl
      rcases lt_or_gt_of_ne H with hJ|hJ
      · exact rooms_disjoint_columns (D:=D) (A:=A) n i hJ
      · exact (rooms_disjoint_columns (D:=D) (A:=A) n i hJ).symm
    · rcases lt_or_gt_of_ne e' with hi|hi
      · exact rooms_disjoint_rows (D:=D) (A:=A) n hi j j'
      · exact (rooms_disjoint_rows (D:=D) (A:=A) n hi j' j).symm
  · rcases lt_or_gt_of_ne e with hN|hN
    · exact rooms_disjoint_blocks (A:=A) h hN i j i' j'
    · exact (rooms_disjoint_blocks (A:=A) h hN i' j' i j).symm

theorem openRoomAt_subdomain (i : RoomId q) : openRoomAt D q A i⊆assembledDomain D q A := by
  apply interior_mono
  intro x hx
  exact Or.inr (mem_iUnion.mpr ⟨i.1,Or.inl (Or.inl (Or.inl (mem_iUnion.mpr
    ⟨i.2.1,mem_iUnion.mpr ⟨i.2.2,hx⟩⟩)))⟩)

#print axioms printed_closed_rooms_pairwise_disjoint
end EndoJordan

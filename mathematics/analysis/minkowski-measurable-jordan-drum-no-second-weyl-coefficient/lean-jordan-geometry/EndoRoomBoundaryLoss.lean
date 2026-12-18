import EndoPhysicalSprayTube
import EndoAttachmentBoundary
import EndoInterIncidence
noncomputable section
namespace EndoJordan
open Set Filter
open scoped Topology
open Classical

def roomsExcept (D : ℝ) (q n : ℕ) (A : ℕ→Bool) (k : RoomId q) : Set Plane :=
  ⋃ (i : Fin (rows q n)) (j : Fin (2*rows q n)),
    if (⟨n,i,j⟩ : RoomId q)=k then ∅ else room D q n (A n) i.val j.val

def blockExcept (D : ℝ) (q n : ℕ) (A : ℕ→Bool) (k : RoomId q) : Set Plane :=
  roomsExcept D q n A k ∪ blockHorizontal D q n (A n) ∪ blockVertical D q n (A n) ∪
    interPassage D q n

def bodyExcept (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : RoomId q) : Set Plane :=
  {((∑' n, (boxX D q n+interGap D q n)),0)} ∪ ⋃ n, blockExcept D q n A k

theorem roomsExcept_opening (D : ℝ) (q n : ℕ) (A : ℕ→Bool) (k : RoomId q) {z : Plane} :
    z ∈ roomsExcept D q n A k ↔
      ∃ (i : Fin (rows q n)) (j : Fin (2*rows q n)),
        (⟨n,i,j⟩ : RoomId q)≠k ∧ z∈room D q n (A n) i.val j.val := by
  simp only [roomsExcept,mem_iUnion]
  constructor
  · rintro ⟨i,j,h⟩
    by_cases e : (⟨n,i,j⟩ : RoomId q)=k
    · simp [e] at h
    · exact ⟨i,j,e,by simpa [e] using h⟩
  · rintro ⟨i,j,e,h⟩
    exact ⟨i,j,by simpa [e] using h⟩

theorem blockExcept_sub (D : ℝ) (q n : ℕ) (A : ℕ→Bool) (k : RoomId q) :
    blockExcept D q n A k ⊆ assembledBlock D q n (A n) := by
  apply union_subset_union_left
  apply union_subset_union_left
  apply union_subset_union_left
  intro z h
  obtain ⟨i,j,_,hz⟩ := (roomsExcept_opening D q n A k).mp h
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hz⟩⟩

theorem blockExcept_isClosed (D : ℝ) (q n : ℕ) (A : ℕ→Bool) (k : RoomId q) :
    IsClosed (blockExcept D q n A k) := by
  unfold blockExcept roomsExcept blockHorizontal blockVertical
  apply IsClosed.union _ (isClosed_rect _ _ _ _)
  apply IsClosed.union _ (isClosed_iUnion_of_finite fun i => isClosed_rect _ _ _ _)
  apply IsClosed.union _ (isClosed_iUnion_of_finite fun i =>
    isClosed_iUnion_of_finite fun j => isClosed_rect _ _ _ _)
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_iUnion_of_finite
  intro j
  split_ifs
  · exact isClosed_empty
  · exact isClosed_rect _ _ _ _

theorem bodyExcept_isClosed {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) (k : RoomId q) :
    IsClosed (bodyExcept D q A k) := by
  apply closed_union_with_tail _ _ (fun n => blockExcept_isClosed D q n A k)
  intro ε he
  exact (assembled_tails_in_ball hD hD₂ q hq A ε he).mono
    (fun n hn => (blockExcept_sub D q n A k).trans hn)

theorem allTiles_decompose (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : RoomId q) :
    assembledClosed D q A = closedRoomAt D q A k ∪ bodyExcept D q A k := by
  ext z
  constructor
  · rintro (hp|hu)
    · exact Or.inr (Or.inl hp)
    · obtain ⟨n,((hR|hH)|hV)|hI⟩ := mem_iUnion.mp hu
      · obtain ⟨i,h⟩ := mem_iUnion.mp hR
        obtain ⟨j,h⟩ := mem_iUnion.mp h
        by_cases hK : (⟨n,i,j⟩ : RoomId q)=k
        · left
          rw [← hK]
          exact h
        · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨n,Or.inl (Or.inl (Or.inl
            ((roomsExcept_opening D q n A k).mpr ⟨i,j,hK,h⟩)))⟩))
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨n,Or.inl (Or.inl (Or.inr hH))⟩))
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨n,Or.inl (Or.inr hV)⟩))
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨n,Or.inr hI⟩))
  · rintro (h|hp|hu)
    · exact Or.inr (mem_iUnion.mpr ⟨k.1,Or.inl (Or.inl (Or.inl (mem_iUnion.mpr
        ⟨k.2.1,mem_iUnion.mpr ⟨k.2.2,h⟩⟩)))⟩)
    · exact Or.inl hp
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hu
      exact Or.inr (mem_iUnion.mpr ⟨n,blockExcept_sub D q n A k hn⟩)

theorem joined_room_boundary_on_a_passage {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) (k : RoomId q) {z : Plane}
    (hz : z∈closedRoomAt D q A k) (hi : z∉openRoomAt D q A k)
    (hU : z∈assembledDomain D q A) :
    z∈⋃ n,blockHorizontal D q n (A n) ∪ blockVertical D q n (A n) ∪ interPassage D q n := by
  have hQ : z∈bodyExcept D q A k := by
    by_contra h
    apply hi
    apply interior_union_outside_other (bodyExcept_isClosed hD hD₂ q hq A k) h
    rw [← allTiles_decompose]
    exact hU
  rcases hQ with ht|hs
  · have hzR := hz.1.2
    have hb := roomRight_le_edge D q k.1 (A k.1) k.2.2.val k.2.2.isLt
    have hsum := origin_bound_summable hD hD₂ q hq
    let f : ℕ→ℝ := fun n => boxX D q n+interGap D q n
    have hle : originX D q (k.1+1)≤∑' n, f n := by
      change ∑ n ∈ Finset.range (k.1+1), f n ≤ ∑' n, f n
      apply Summable.sum_le_tsum _ _ hsum
      intro n _
      exact add_nonneg (boxX_pos D q n).le (mul_pos (radius_pos _ _ _) (Real.exp_pos _)).le
    rw [origin_succ] at hle
    have ht' : z.1=∑' n, f n := congrArg Prod.fst ht
    change z.1≤colX D q k.1 (A k.1) k.2.2.val+roomWidth D q k.1 (A k.1) k.2.2.val at hzR
    have hg : 0 < interGap D q k.1 := mul_pos (radius_pos _ _ _) (Real.exp_pos _)
    exfalso
    linarith
  · obtain ⟨n,((hR|hH)|hV)|hI⟩ := mem_iUnion.mp hs
    · obtain ⟨i,j,hne,hz'⟩ := (roomsExcept_opening D q n A k).mp hR
      exact (disjoint_left.mp ((printed_closed_rooms_pairwise_disjoint (A:=A) (by linarith : 0<D))
        hne) hz' hz).elim
    · exact mem_iUnion.mpr ⟨n,Or.inl (Or.inl hH)⟩
    · exact mem_iUnion.mpr ⟨n,Or.inl (Or.inr hV)⟩
    · exact mem_iUnion.mpr ⟨n,Or.inr hI⟩

#print axioms joined_room_boundary_on_a_passage
end EndoJordan

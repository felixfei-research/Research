import EndoRoomBoundaryLoss
noncomputable section
namespace EndoJordan
open Set

theorem horizontal_strict_block_x (D : ℝ) (q n : ℕ) (A : Bool)
    (i : Fin (rows q n)) (j : Fin (2*rows q n-1)) {z : Plane}
    (hp : z∈horizontalPassage D q n A i.val j.val) :
    originX D q n<z.1 ∧ z.1<originX D q n+boxX D q n := by
  have hL := origin_le_colX D q n A j.val
  have hR := roomRight_le_edge D q n A (j.val+1) (by have := j.isLt; omega)
  rw [colX_succ] at hR
  have w0 := roomWidth_pos D q n A j.val
  have w1 := roomWidth_pos D q n A (j.val+1)
  change (colX D q n A j.val+roomWidth D q n A j.val≤z.1 ∧
    z.1≤colX D q n A j.val+roomWidth D q n A j.val+gap D q n) ∧ _ at hp
  exact ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩

theorem vertical_strict_block_x (D : ℝ) (q n : ℕ) (A : Bool)
    (i : Fin (rows q n-1)) {z : Plane}
    (hp : z∈verticalPassage D q n A i.val) :
    originX D q n<z.1 ∧ z.1<originX D q n+boxX D q n := by
  have hL := roomWidth_gt_gap D q n A 0
  have H : 0<rows q n := by unfold rows; positivity
  have hR := roomRight_le_edge D q n A 0 (by omega)
  rw [show colX D q n A 0=originX D q n by simp [colX]] at hR
  change (originX D q n+(roomWidth D q n A 0-gap D q n)/2≤z.1 ∧
        z.1≤originX D q n+(roomWidth D q n A 0-gap D q n)/2+gap D q n) ∧ _ at hp
  exact ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩

theorem same_block_of_x_incidence {D : ℝ} {q n m : ℕ} {x : ℝ}
    (h : originX D q n ≤ x ∧ x≤originX D q n+boxX D q n)
    (hp : originX D q m ≤ x ∧ x≤originX D q m+boxX D q m) : m=n := by
  have H (a b : ℕ) (hn : a<b) : originX D q a+boxX D q a < originX D q b := by
    have H := (origin_strictMono D q).monotone (Nat.succ_le_of_lt hn)
    rw [origin_succ] at H
    have hI : 0 < interGap D q a := mul_pos (radius_pos _ _ _) (Real.exp_pos _)
    linarith
  rcases lt_trichotomy m n with Hm|e|Hn
  · linarith [H _ _ Hm,h.1,hp.2]
  · exact e
  · linarith [H _ _ Hn,h.2,hp.1]

theorem closedRoom_block_x (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : RoomId q) {z : Plane}
    (hz : z∈closedRoomAt D q A k) :
    originX D q k.1≤z.1 ∧ z.1≤originX D q k.1+boxX D q k.1 :=
  ⟨(origin_le_colX D q k.1 (A k.1) k.2.2.val).trans hz.1.1,
    hz.1.2.trans (roomRight_le_edge D q _ _ _ k.2.2.isLt)⟩

theorem horizontal_meeting_room_same_block (D : ℝ) (q n : ℕ) (A : ℕ→Bool)
    (k : RoomId q) (i : Fin (rows q n)) (j : Fin (2*rows q n-1)) {z : Plane}
    (hz : z∈closedRoomAt D q A k) (hp : z∈horizontalPassage D q n (A n) i.val j.val) :
    n=k.1 := by
  have hpX := horizontal_strict_block_x D q n (A n) i j hp
  exact same_block_of_x_incidence (closedRoom_block_x D q A k hz) ⟨hpX.1.le,hpX.2.le⟩

theorem vertical_meeting_room_same_block (D : ℝ) (q n : ℕ) (A : ℕ→Bool)
    (k : RoomId q) (i : Fin (rows q n-1)) {z : Plane}
    (hz : z∈closedRoomAt D q A k) (hp : z∈verticalPassage D q n (A n) i.val) :
    n=k.1 := by
  have hpX := vertical_strict_block_x D q n (A n) i hp
  exact same_block_of_x_incidence (closedRoom_block_x D q A k hz) ⟨hpX.1.le,hpX.2.le⟩

#print axioms horizontal_meeting_room_same_block
end EndoJordan

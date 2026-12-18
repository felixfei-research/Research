import EndoTailClosure
noncomputable section
namespace EndoJordan
open Set Filter Metric
open scoped BigOperators Topology

def blockRooms (D : ℝ) (q n : ℕ) (A : Bool) : Set Plane :=
   ⋃ (i : Fin (rows q n)) (j : Fin (2*rows q n)), room D q n A i.val j.val
def blockHorizontal (D : ℝ) (q n : ℕ) (A : Bool) : Set Plane :=
   ⋃ (i : Fin (rows q n)) (j : Fin (2*rows q n-1)), horizontalPassage D q n A i.val j.val
def blockVertical (D : ℝ) (q n : ℕ) (A : Bool) : Set Plane :=
   ⋃ i : Fin (rows q n-1), verticalPassage D q n A i.val
def assembledBlock (D : ℝ) (q n : ℕ) (A : Bool) : Set Plane :=
  blockRooms D q n A ∪ blockHorizontal D q n A ∪ blockVertical D q n A ∪ interPassage D q n
def assembledClosed (D : ℝ) (q : ℕ) (A : ℕ→Bool) : Set Plane :=
  {((∑' n, (boxX D q n+interGap D q n)),0)} ∪ ⋃ n,assembledBlock D q n (A n)

theorem isClosed_rect (x y w h : ℝ) : IsClosed (rect x y w h) :=
  isClosed_Icc.prod isClosed_Icc

theorem assembledBlock_isClosed (D : ℝ) (q n : ℕ) (A : Bool) :
    IsClosed (assembledBlock D q n A) := by
  unfold assembledBlock blockRooms blockHorizontal blockVertical
  exact (((isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => isClosed_rect _ _ _ _).union
    (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => isClosed_rect _ _ _ _)).union
    (isClosed_iUnion_of_finite fun i => isClosed_rect _ _ _ _)).union (isClosed_rect _ _ _ _)

theorem colX_mono (D : ℝ) (q n : ℕ) (A : Bool) : Monotone (colX D q n A) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [colX_succ]
  linarith [roomWidth_pos D q n A j,gap_pos D q n]
theorem origin_le_colX (D : ℝ) (q n : ℕ) (A : Bool) (j : ℕ) :
    originX D q n ≤ colX D q n A j := by
  simpa [show colX D q n A 0 = originX D q n by simp [colX]] using
    colX_mono D q n A (Nat.zero_le j)
theorem roomRight_le_edge (D : ℝ) (q n : ℕ) (A : Bool) (j : ℕ) (hj : j<2*rows q n) :
    colX D q n A j + roomWidth D q n A j ≤ originX D q n+boxX D q n := by
  let k := 2*rows q n-1
  have he : originX D q n+boxX D q n = colX D q n A (k+1)-gap D q n := by
    rw [colX_succ]
    have H := last_room_right_edge D q n A
    change colX D q n A k+roomWidth D q n A k = _ at H
    linarith
  rw [he]
  have H := colX_mono D q n A (show j+1≤k+1 by dsimp [k]; omega)
  rw [colX_succ D q n A j] at H
  linarith

theorem rowTop_le_edge (D : ℝ) (q n i : ℕ) (hi : i<rows q n) :
    rowY D q n i + radius D q n ≤ boxY D q n := by
  have hi' : (i:ℝ)+1≤(rows q n:ℝ) := by exact_mod_cast hi
  have H := mul_le_mul_of_nonneg_right hi'
    (add_nonneg (radius_pos D q n).le (gap_pos D q n).le)
  unfold boxY rowY
  linarith

theorem boxX_pos (D : ℝ) (q n : ℕ) : 0<boxX D q n := by
  have hR : (1:ℝ)≤ rows q n := by
    exact_mod_cast (show 1≤rows q n by unfold rows; exact one_le_pow₀ (by omega))
  unfold boxX
  exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (radius_pos _ _ _))
    (mul_nonneg (by linarith) (gap_pos _ _ _).le)
theorem boxY_pos (D : ℝ) (q n : ℕ) : 0<boxY D q n := by
  have hR : (1:ℝ)≤ rows q n := by
    exact_mod_cast (show 1≤rows q n by unfold rows; exact one_le_pow₀ (by omega))
  unfold boxY
  exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (radius_pos _ _ _))
    (mul_nonneg (by linarith) (gap_pos _ _ _).le)

theorem assembledBlock_contained (D : ℝ) (hD : 0<D) (q n : ℕ) (A : Bool) :
    assembledBlock D q n A ⊆ rect (originX D q n) 0 (boxX D q n+interGap D q n) (boxY D q n) := by
  intro z hz
  unfold assembledBlock at hz
  have hI : 0 < interGap D q n := mul_pos (radius_pos _ _ _) (Real.exp_pos _)
  have hG := gap_pos D q n
  have hR := radius_pos D q n
  have hG' := gap_lt_radius D q n
  have R0 (i : ℕ) : 0≤rowY D q n i := by
    unfold rowY; exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg hR.le hG.le)
  have x0 : colX D q n A 0=originX D q n := by simp [colX]
  have Rl : 0 < rows q n := by unfold rows; positivity
  have by0 := rowTop_le_edge D q n 0 Rl
  simp only [rowY,Nat.cast_zero,zero_mul,zero_add] at by0
  simp only [rect,mem_prod,mem_Icc,zero_add]
  rcases hz with ((hr | hh) | hV) | he
  · obtain ⟨i,hr⟩ := mem_iUnion.mp hr
    obtain ⟨j,hr⟩ := mem_iUnion.mp hr
    simp only [room,rect,mem_prod,mem_Icc] at hr
    have L := origin_le_colX D q n A j.val
    have R := roomRight_le_edge D q n A j.val j.isLt
    have Y := rowTop_le_edge D q n i.val i.isLt
    exact ⟨⟨L.trans hr.1.1,by linarith [hr.1.2]⟩,⟨(R0 i.val).trans hr.2.1,hr.2.2.trans Y⟩⟩
  · obtain ⟨i,hh⟩ := mem_iUnion.mp hh
    obtain ⟨j,hh⟩ := mem_iUnion.mp hh
    simp only [horizontalPassage,rect,mem_prod,mem_Icc] at hh
    have L := origin_le_colX D q n A j.val
    have U := roomWidth_pos D q n A j.val
    have U' := roomWidth_pos D q n A (j.val+1)
    have R := roomRight_le_edge D q n A (j.val+1) (by have := j.isLt; omega)
    rw [colX_succ] at R
    have Y := rowTop_le_edge D q n i.val i.isLt
    exact ⟨⟨by linarith [hh.1.1],by linarith [hh.1.2]⟩,
      ⟨by linarith [hh.2.1,R0 i.val],by linarith [hh.2.2]⟩⟩
  · obtain ⟨i,hV⟩ := mem_iUnion.mp hV
    simp only [verticalPassage,rect,mem_prod,mem_Icc] at hV
    have Y := rowTop_le_edge D q n (i.val+1) (by have := i.isLt; omega)
    have hy : rowY D q n (i.val+1)=rowY D q n i.val+radius D q n+gap D q n := by
      unfold rowY; push_cast; ring
    rw [hy] at Y
    have R := roomRight_le_edge D q n A 0 (by omega)
    rw [x0] at R
    have W := roomWidth_gt_gap D q n A 0
    exact ⟨⟨by linarith [hV.1.1],by linarith [hV.1.2]⟩,
      ⟨by linarith [hV.2.1,R0 i.val],by linarith [hV.2.2]⟩⟩
  · have hGnext : interGap D q n < radius D q (n+1) := by
      unfold interGap
      have df : -((n+1:ℕ):ℝ)^2<0 := neg_lt_zero.mpr (by positivity)
      simpa using mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr df) (radius_pos D q (n+1))
    have hGcur : interGap D q n < radius D q n :=
      hGnext.trans_le (radius_antitone hD q (Nat.le_succ n))
    simp only [interPassage,rect,mem_prod,mem_Icc] at he
    have hx := boxX_pos D q n
    have hM : interGap D q n < min (radius D q n) (radius D q (n+1)) := lt_min hGcur hGnext
    have hMc := min_le_left (radius D q n) (radius D q (n+1))
    exact ⟨⟨by linarith [he.1.1],by linarith [he.1.2]⟩,
      ⟨by linarith [he.2.1],by linarith [he.2.2]⟩⟩

#print axioms assembledBlock_contained
end EndoJordan

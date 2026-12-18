import EndoRoomDisjoint
noncomputable section
namespace EndoJordan
open Set

theorem horizontal_incidence_same_block (D : ℝ) (q n : ℕ) (A : Bool)
    (i : Fin (rows q n)) (j : Fin (2*rows q n))
    (i' : Fin (rows q n)) (j' : Fin (2*rows q n-1))
    {z : Plane} (hz : z∈room D q n A i.val j.val)
    (hp : z∈horizontalPassage D q n A i'.val j'.val) :
    i=i' ∧ (j.val=j'.val ∨ j.val=j'.val+1) := by
  have hR := radius_pos D q n
  have hG := gap_pos D q n
  have hGR := gap_lt_radius D q n
  change (colX D q n A j.val≤z.1 ∧ z.1≤colX D q n A j.val+roomWidth D q n A j.val)
    ∧ (rowY D q n i.val≤z.2 ∧ z.2≤rowY D q n i.val+radius D q n) at hz
  change (colX D q n A j'.val+roomWidth D q n A j'.val≤z.1 ∧
    z.1≤colX D q n A j'.val+roomWidth D q n A j'.val+gap D q n) ∧
    (rowY D q n i'.val+(radius D q n-gap D q n)/2≤z.2 ∧
     z.2≤rowY D q n i'.val+(radius D q n-gap D q n)/2+gap D q n) at hp
  refine ⟨?_,?_⟩
  · apply Fin.ext
    have H (a b : ℕ) (h : a < b) :
        rowY D q n a+radius D q n+gap D q n≤rowY D q n b := by
      have h' : (a:ℝ)+1≤(b:ℝ) := by exact_mod_cast h
      unfold rowY
      nlinarith [mul_le_mul_of_nonneg_right h' (add_nonneg hR.le hG.le)]
    rcases lt_trichotomy i.val i'.val with h|h|h
    · linarith [H _ _ h,hz.2.2,hp.2.1]
    · exact h
    · linarith [H _ _ h,hz.2.1,hp.2.2]
  · by_contra! H
    rcases lt_or_gt_of_ne H.1 with hj|hj
    · have hb := colX_mono D q n A (Nat.succ_le_of_lt hj)
      rw [colX_succ] at hb
      linarith [hz.1.2,hp.1.1,roomWidth_pos D q n A j'.val]
    · have hk : j'.val+1 < j.val := by omega
      have hb := colX_mono D q n A (Nat.succ_le_of_lt hk)
      rw [colX_succ, colX_succ] at hb
      linarith [hz.1.1,hp.1.2,roomWidth_pos D q n A (j'.val+1)]

theorem vertical_incidence_same_block (D : ℝ) (q n : ℕ) (A : Bool)
    (i : Fin (rows q n)) (j : Fin (2*rows q n)) (i' : Fin (rows q n-1))
    {z : Plane} (hz : z∈room D q n A i.val j.val)
    (hp : z∈verticalPassage D q n A i'.val) :
    j.val=0 ∧ (i.val=i'.val ∨ i.val=i'.val+1) := by
  have hR := radius_pos D q n
  have hG := gap_pos D q n
  have hWG := roomWidth_gt_gap D q n A 0
  change (colX D q n A j.val≤z.1 ∧ z.1≤colX D q n A j.val+roomWidth D q n A j.val)
    ∧ (rowY D q n i.val≤z.2 ∧ z.2≤rowY D q n i.val+radius D q n) at hz
  change (originX D q n+(roomWidth D q n A 0-gap D q n)/2≤z.1 ∧
    z.1≤originX D q n+(roomWidth D q n A 0-gap D q n)/2+gap D q n) ∧
    (rowY D q n i'.val+radius D q n≤z.2 ∧
     z.2≤rowY D q n i'.val+radius D q n+gap D q n) at hp
  refine ⟨?_,?_⟩
  · by_contra e
    have hm := colX_mono D q n A (show 1≤j.val by omega)
    rw [show (1:ℕ)=0+1 by rfl,colX_succ] at hm
    have H : colX D q n A 0 = originX D q n := by simp [colX]
    rw [H] at hm
    linarith [hz.1.1,hp.1.2]
  · have H (a b : ℕ) (h : a < b) :
        rowY D q n a+radius D q n+gap D q n≤rowY D q n b := by
      have h' : (a:ℝ)+1≤(b:ℝ) := by exact_mod_cast h
      unfold rowY
      nlinarith [mul_le_mul_of_nonneg_right h' (add_nonneg hR.le hG.le)]
    by_contra! he
    rcases lt_or_gt_of_ne he.1 with hj|hj
    · linarith [H _ _ hj,hz.2.2,hp.2.1]
    · have hk : i'.val+1 < i.val := by omega
      have ha := H _ _ hk
      have hb : rowY D q n (i'.val+1) = rowY D q n i'.val+radius D q n+gap D q n := by
        unfold rowY
        push_cast
        ring
      rw [hb] at ha
      linarith [hz.2.1,hp.2.2]

#print axioms vertical_incidence_same_block
#print axioms horizontal_incidence_same_block
end EndoJordan

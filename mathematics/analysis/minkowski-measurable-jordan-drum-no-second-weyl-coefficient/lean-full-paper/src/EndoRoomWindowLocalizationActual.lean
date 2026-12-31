import EndoNormalizedWindowGeometry
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open EndoJordan

def endoAffinePlacement (x y r : ℝ) (z : Plane) : Plane := (x+r*z.1,y+r*z.2)

theorem endo_affine_closedRect {x y r a b : ℝ} (hr : 0<r) (z : Plane) :
    endoAffinePlacement x y r z∈rect x y (r*a) (r*b) ↔ z∈Icc 0 a ×ˢ Icc 0 b := by
  change (x≤x+r*z.1 ∧ x+r*z.1≤x+r*a) ∧ (y≤y+r*z.2 ∧ y+r*z.2≤y+r*b) ↔ _
  simp only [mem_prod,mem_Icc]
  constructor <;> intro h
  · exact ⟨⟨nonneg_of_mul_nonneg_right (by linarith [h.1.1]) hr,
      le_of_mul_le_mul_left (by linarith [h.1.2] : r*z.1≤r*a) hr⟩,
      ⟨nonneg_of_mul_nonneg_right (by linarith [h.2.1]) hr,
      le_of_mul_le_mul_left (by linarith [h.2.2] : r*z.2≤r*b) hr⟩⟩
  · exact ⟨⟨by linarith [mul_nonneg hr.le h.1.1],by linarith [mul_le_mul_of_nonneg_left h.1.2 hr.le]⟩,
      ⟨by linarith [mul_nonneg hr.le h.2.1],by linarith [mul_le_mul_of_nonneg_left h.2.2 hr.le]⟩⟩

theorem endo_affine_openRect {x y r a b : ℝ} (hr : 0<r) (z : Plane) :
    endoAffinePlacement x y r z∈openRect x y (r*a) (r*b) ↔ z∈Ioo 0 a ×ˢ Ioo 0 b := by
  change (x<x+r*z.1 ∧ x+r*z.1<x+r*a) ∧ (y<y+r*z.2 ∧ y+r*z.2<y+r*b) ↔ _
  simp only [mem_prod,mem_Ioo]
  constructor <;> intro h
  · exact ⟨⟨pos_of_mul_pos_right (by linarith [h.1.1]) hr.le,
      lt_of_mul_lt_mul_left (by linarith [h.1.2] : r*z.1<r*a) hr.le⟩,
      ⟨pos_of_mul_pos_right (by linarith [h.2.1]) hr.le,
      lt_of_mul_lt_mul_left (by linarith [h.2.2] : r*z.2<r*b) hr.le⟩⟩
  · exact ⟨⟨by linarith [mul_pos hr h.1.1],by linarith [mul_lt_mul_of_pos_left h.1.2 hr]⟩,
      ⟨by linarith [mul_pos hr h.2.1],by linarith [mul_lt_mul_of_pos_left h.2.2 hr]⟩⟩

theorem endo_room_normalized_window_localization {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) (k : RoomId q) (z : Plane)
    (hz : z∈Icc 0 (EndoConnected.roomWidth (endoRoomType (A k.1) k.2.2.val)) ×ˢ Icc 0 1)
    (hi : z∉Ioo 0 (EndoConnected.roomWidth (endoRoomType (A k.1) k.2.2.val)) ×ˢ Ioo 0 1)
    (hU : endoAffinePlacement (colX D q k.1 (A k.1) k.2.2.val) (rowY D q k.1 k.2.1.val) (radius D q k.1) z∈assembledDomain D q A) :
    z∈endoNormalizedWindow D q (endoRoomType (A k.1) k.2.2.val) k.1 := by
  rcases k with ⟨n,i,j⟩
  let r:=radius D q n
  let X:=colX D q n (A n) j.val
  let Y:=rowY D q n i.val
  let s:=endoRoomType (A n) j.val
  let p:=endoAffinePlacement X Y r z
  have hr : 0<r := radius_pos _ _ _
  have hs : r*EndoConnected.roomWidth s = EndoJordan.roomWidth D q n (A n) j.val := by
    rw [endo_roomType_width]; rfl
  have hp : p∈closedRoomAt D q A ⟨n,i,j⟩ := by
    change p∈rect X Y (EndoJordan.roomWidth D q n (A n) j.val) r
    rw [←hs]
    exact (by simpa only [mul_one] using (endo_affine_closedRect (x:=X) (y:=Y) (a:=EndoConnected.roomWidth s) (b:=1) hr z).mpr hz)
  have hpi : p∉openRoomAt D q A ⟨n,i,j⟩ := by
    rw [openRoomAt_eq_openRect]
    change p∉openRect X Y (EndoJordan.roomWidth D q n (A n) j.val) r
    rw [←hs]
    exact (by simpa only [mul_one] using fun h => hi ((endo_affine_openRect (x:=X) (y:=Y) (a:=EndoConnected.roomWidth s) (b:=1) hr z).mp h))
  obtain ⟨m,hm⟩ := mem_iUnion.mp (joined_room_boundary_on_a_passage hd hD q hq A ⟨n,i,j⟩ hp hpi hU)
  change z∈endoSideWindow (EndoConnected.roomWidth s) 1 (endoWindowX s n) (endoWindowY D q n)
  rcases hm with (hH|hV)|hI
  · obtain ⟨i',hj⟩ := mem_iUnion.mp hH
    obtain ⟨j',hpp⟩ := mem_iUnion.mp hj
    have he := horizontal_meeting_room_same_block D q m A ⟨n,i,j⟩ i' j' hp hpp
    change m=n at he
    subst m
    have hrow := (horizontal_incidence_same_block D q n (A n) i j i' j' hp hpp).1
    subst i'
    have hY : Y+(r-gap D q n)/2≤p.2 ∧ p.2≤Y+(r-gap D q n)/2+gap D q n := hpp.2
    have hg := gap_lt_radius D q n
    have hg' := endo_gap_normalized_bound D q n
    change Y+(r-gap D q n)/2≤Y+r*z.2 ∧ Y+r*z.2≤Y+(r-gap D q n)/2+gap D q n at hY
    have hy : z.2∈Ioo (0:ℝ) 1 := by
      constructor
      · exact pos_of_mul_pos_right (by linarith [hY.1]) hr.le
      · apply lt_of_mul_lt_mul_left _ hr.le
        rw [mul_one];linarith [hY.2]
    left
    refine ⟨endo_room_vertical_face hz hi hy,Or.inl ?_⟩
    constructor
    · apply le_of_mul_le_mul_left _ hr
      nlinarith [hY.1,hg']
    · apply le_of_mul_le_mul_left _ hr
      nlinarith [hY.2,hg']
  · obtain ⟨i',hpp⟩ := mem_iUnion.mp hV
    have he := vertical_meeting_room_same_block D q m A ⟨n,i,j⟩ i' hp hpp
    change m=n at he
    subst m
    have hj0 := (vertical_incidence_same_block D q n (A n) i j i' hp hpp).1
    have HX : X=originX D q n := by dsimp [X];rw [hj0];simp [colX]
    have Hw : EndoJordan.roomWidth D q n (A n) 0=r*EndoConnected.roomWidth s := by rw [←hj0];exact hs.symm
    have hX : originX D q n+(EndoJordan.roomWidth D q n (A n) 0-gap D q n)/2≤p.1 ∧
        p.1≤originX D q n+(EndoJordan.roomWidth D q n (A n) 0-gap D q n)/2+gap D q n := hpp.1
    rw [Hw,←HX] at hX
    change X+(r*EndoConnected.roomWidth s-gap D q n)/2≤X+r*z.1 ∧
      X+r*z.1≤X+(r*EndoConnected.roomWidth s-gap D q n)/2+gap D q n at hX
    have hg : gap D q n<r*EndoConnected.roomWidth s := by rw [←Hw]; exact roomWidth_gt_gap D q n (A n) 0
    have hg' := endo_gap_normalized_bound D q n
    have hx : z.1∈Ioo (0:ℝ) (EndoConnected.roomWidth s) := by
      constructor
      · exact pos_of_mul_pos_right (by linarith [hX.1]) hr.le
      · exact lt_of_mul_lt_mul_left (by linarith [hX.2]) hr.le
    right
    refine ⟨endo_room_horizontal_face hz hi hx,?_⟩
    constructor
    · apply le_of_mul_le_mul_left _ hr
      nlinarith [hX.1,hg']
    · apply le_of_mul_le_mul_left _ hr
      nlinarith [hX.2,hg']
  · obtain ⟨hi0,hm'⟩ := inter_incidence (by linarith : 0<D) q m n (A n) i j hp hI
    have hY0 : Y=0 := by simp [Y,rowY,hi0]
    have hpY := interPassage_y_bounds (by linarith : 0<D) q m hI
    have hy : z.2∈Ioo (0:ℝ) 1 := by
      have H : p.2<r := by
        rcases hm' with ⟨h,_⟩|⟨h,_⟩
        · simpa [r,h] using hpY.2.2
        · simpa [r,h] using hpY.2.1
      have H0 : 0<p.2 := hpY.1
      change Y+r*z.2<r at H
      change 0<Y+r*z.2 at H0
      rw [hY0,zero_add] at H H0
      exact ⟨pos_of_mul_pos_right H0 hr.le,lt_of_mul_lt_mul_left (by simpa using H : r*z.2<r*1) hr.le⟩
    left
    refine ⟨endo_room_vertical_face hz hi hy,?_⟩
    have HH := hI.2
    change interY D q m≤p.2 ∧ p.2 ≤ interY D q m+interGap D q m at HH
    change interY D q m≤Y+r*z.2 ∧ Y+r*z.2 ≤ interY D q m+interGap D q m at HH
    rw [hY0,zero_add] at HH
    unfold interY at HH
    rw [min_eq_right ((radius_antitone (by linarith : 0<D) q) (Nat.le_succ m))] at HH
    rcases hm' with ⟨he,_⟩|⟨he,_⟩
    · subst m
      have hg := endo_inter_normalized_bound (by linarith : 0<D) q n
      right
      constructor
      · apply le_of_mul_le_mul_left _ hr
        have hc : r*(radius D q (n+1)/(2*r))=radius D q (n+1)/2 := by field_simp [hr.ne'] <;> ring
        rw [mul_sub,hc]
        nlinarith [HH.1,hg]
      · apply le_of_mul_le_mul_left _ hr
        have hc : r*(radius D q (n+1)/(2*r))=radius D q (n+1)/2 := by field_simp [hr.ne'] <;> ring
        rw [mul_add,hc]
        nlinarith [HH.2,hg]
    · have hg := endo_incoming_normalized_bound D q m
      rw [←he] at hg
      change (radius D q (m+1)-interGap D q m)/2≤r*z.2 ∧ r*z.2≤(radius D q (m+1)-interGap D q m)/2+interGap D q m at HH
      rw [←he] at HH
      left
      constructor
      · apply le_of_mul_le_mul_left _ hr
        nlinarith [HH.1,hg]
      · apply le_of_mul_le_mul_left _ hr
        nlinarith [HH.2,hg]

#print axioms endo_affine_closedRect
#print axioms endo_affine_openRect
#print axioms endo_room_normalized_window_localization
end EndoConnected

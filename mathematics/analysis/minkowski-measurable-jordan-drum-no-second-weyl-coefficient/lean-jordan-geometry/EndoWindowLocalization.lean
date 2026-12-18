import EndoPassageContainment
noncomputable section
namespace EndoJordan
open Set MeasureTheory
open scoped ENNReal

def horY (D : ℝ) (q n i : ℕ) : ℝ := rowY D q n i+(radius D q n-gap D q n)/2
def vertX (D : ℝ) (q n : ℕ) (A : Bool) : ℝ :=
  originX D q n+(roomWidth D q n A 0-gap D q n)/2
def interY (D : ℝ) (q n : ℕ) : ℝ :=
  (min (radius D q n) (radius D q (n+1))-interGap D q n)/2
def doorYRange (D : ℝ) (q n i : ℕ) : Set ℝ :=
    Icc (horY D q n i) (horY D q n i+gap D q n) ∪
    Icc (interY D q n) (interY D q n+interGap D q n) ∪
    Icc (interY D q (n-1)) (interY D q (n-1)+interGap D q (n-1))
def doorXRange (D : ℝ) (q n : ℕ) (A : Bool) : Set ℝ :=
    Icc (vertX D q n A) (vertX D q n A+gap D q n)

theorem joined_face_window_localization {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) (k : RoomId q) {z : Plane}
    (hz : z∈closedRoomAt D q A k) (hi : z∉openRoomAt D q A k)
    (hU : z∈assembledDomain D q A) :
    z.2 ∈ doorYRange D q k.1 k.2.1.val ∨ z.1 ∈ doorXRange D q k.1 (A k.1) := by
  obtain ⟨m,hm⟩ := mem_iUnion.mp (joined_room_boundary_on_a_passage hD hD₂ q hq A k hz hi hU)
  rcases k with ⟨n,i,j⟩
  rcases hm with (hH|hV)|hI
  · obtain ⟨i',hj⟩ := mem_iUnion.mp hH
    obtain ⟨j',hp⟩ := mem_iUnion.mp hj
    have H := horizontal_meeting_room_same_block D q m A ⟨n,i,j⟩ i' j' hz hp
    change m=n at H
    subst m
    have hi' := (horizontal_incidence_same_block D q n (A n) i j i' j' hz hp).1
    subst i'
    exact Or.inl (Or.inl (Or.inl hp.2))
  · obtain ⟨i',hp⟩ := mem_iUnion.mp hV
    have H := vertical_meeting_room_same_block D q m A ⟨n,i,j⟩ i' hz hp
    change m=n at H
    subst m
    exact Or.inr hp.1
  · have H := (inter_incidence (by linarith : 0<D) q m n (A n) i j hz hI).2
    rcases H with ⟨rfl,_⟩|⟨he,_⟩
    · exact Or.inl (Or.inl (Or.inr hI.2))
    · left; right
      change z.2∈Icc (interY D q (n-1)) (interY D q (n-1)+interGap D q (n-1))
      rw [he,Nat.add_sub_cancel]
      exact hI.2

theorem room_face_not_crossed_by_vertical {D : ℝ} (q n : ℕ) (A : Bool)
    (j : Fin (2*rows q n)) {x : ℝ}
    (hx : x=colX D q n A j.val ∨ x=colX D q n A j.val+roomWidth D q n A j.val) :
    x∉doorXRange D q n A := by
  intro h
  have hg := roomWidth_gt_gap D q n A 0
  have hG := gap_pos D q n
  have hW := roomWidth_pos D q n A j.val
  have h0 : colX D q n A 0 = originX D q n := by simp [colX]
  change originX D q n+(roomWidth D q n A 0-gap D q n)/2≤x ∧
    x≤originX D q n+(roomWidth D q n A 0-gap D q n)/2+gap D q n at h
  by_cases e : j.val=0
  · rw [e,h0] at hx
    rcases hx with H|H <;> linarith [h.1,h.2]
  · have H := colX_mono D q n A (Nat.one_le_iff_ne_zero.mpr e)
    have H0 := colX_succ D q n A 0
    rw [h0] at H0
    simp only [zero_add] at H0
    rw [H0] at H
    rcases hx with h'|h' <;> linarith [h.2]

/-- A room's true joined interior loses tube area only in narrow wall strips
at its own possible passages. The horizontal face ranges intentionally include
both inter-block windows as a harmless overcount. -/
theorem actual_room_loss_measurable_bound {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) (k : RoomId q) (ε : ℝ) :
    volume (innerTube (openRoomAt D q A k) ε \ innerTube (assembledDomain D q A) ε)
      ≤ ENNReal.ofReal ε * (2*volume (doorYRange D q k.1 k.2.1.val) +
        2*volume (doorXRange D q k.1 (A k.1))) := by
  rcases k with ⟨n,i,j⟩
  let x := colX D q n (A n) j.val
  let y := rowY D q n i.val
  let w := roomWidth D q n (A n) j.val
  let h := radius D q n
  let Y := doorYRange D q n i.val
  let X := doorXRange D q n (A n)
  have hO : openRect x y w h⊆assembledDomain D q A := by
    rw [← openRoomAt_eq_openRect D q A ⟨n,i,j⟩]
    exact openRoomAt_subdomain ⟨n,i,j⟩
  have hV (t : ℝ) (ht : t∈Ioo y (y+h)) (xx : ℝ) (hxx : xx=x ∨ xx=x+w)
      (hU : (xx,t)∈assembledDomain D q A) : t∈Y := by
    have hz : (xx,t)∈closedRoomAt D q A ⟨n,i,j⟩ := by
      change (x≤xx ∧ xx≤x+w) ∧ (y≤t ∧ t≤y+h)
      have hw := roomWidth_pos D q n (A n) j.val
      change 0<w at hw
      refine ⟨?_,ht.1.le,ht.2.le⟩
      rcases hxx with rfl|rfl <;> exact ⟨by linarith,by linarith⟩
    have hi : (xx,t)∉openRoomAt D q A ⟨n,i,j⟩ := by
      rw [openRoomAt_eq_openRect]
      intro hp
      change (x<xx ∧ xx<x+w) ∧ _ at hp
      rcases hxx with rfl|rfl
      · exact (lt_irrefl _) hp.1.1
      · exact (lt_irrefl _) hp.1.2
    exact (joined_face_window_localization hD hD₂ q hq A ⟨n,i,j⟩ hz hi hU).resolve_right
      (room_face_not_crossed_by_vertical q n (A n) j hxx)
  have hH (t : ℝ) (ht : t∈Ioo x (x+w)) (yy : ℝ) (hyy : yy=y ∨ yy=y+h)
      (hU : (t,yy)∈assembledDomain D q A) : t∈X := by
    have hz : (t,yy)∈closedRoomAt D q A ⟨n,i,j⟩ := by
      change (x≤t ∧ t≤x+w) ∧ (y≤yy ∧ yy≤y+h)
      have hh := radius_pos D q n
      change 0<h at hh
      refine ⟨⟨ht.1.le,ht.2.le⟩,?_⟩
      rcases hyy with rfl|rfl <;> exact ⟨by linarith,by linarith⟩
    have hi : (t,yy)∉openRoomAt D q A ⟨n,i,j⟩ := by
      rw [openRoomAt_eq_openRect]
      intro hp
      change _ ∧ (y<yy ∧ yy<y+h) at hp
      rcases hyy with rfl|rfl
      · exact (lt_irrefl _) hp.2.1
      · exact (lt_irrefl _) hp.2.2
    obtain ⟨m,hm⟩ := mem_iUnion.mp (joined_room_boundary_on_a_passage hD hD₂ q hq A ⟨n,i,j⟩ hz hi hU)
    rcases hm with (hH|hV)|hI
    · obtain ⟨i',hv⟩ := mem_iUnion.mp hH
      obtain ⟨j',hp⟩ := mem_iUnion.mp hv
      have H := horizontal_meeting_room_same_block D q m A ⟨n,i,j⟩ i' j' hz hp
      change m=n at H
      subst m
      have he := (horizontal_incidence_same_block D q n (A n) i j i' j' hz hp).1
      subst i'
      have hpY := hp.2
      change y+(h-gap D q n)/2≤yy ∧ yy≤y+(h-gap D q n)/2+gap D q n at hpY
      have hGap := gap_lt_radius D q n
      change gap D q n<h at hGap
      rcases hyy with rfl|rfl <;> linarith [hpY.1,hpY.2]
    · obtain ⟨i',hp⟩ := mem_iUnion.mp hV
      have H := vertical_meeting_room_same_block D q m A ⟨n,i,j⟩ i' hz hp
      change m=n at H
      subst m
      exact hp.1
    · obtain ⟨hi0,_⟩ := inter_incidence (by linarith : 0<D) q m n (A n) i j hz hI
      have hI' := interPassage_y_bounds (by linarith : 0<D) q m hI
      have H : yy<h := by
        rcases (inter_incidence (by linarith : 0<D) q m n (A n) i j hz hI).2 with
          ⟨rfl,_⟩|⟨he,_⟩
        · exact hI'.2.2
        · simpa [h,he] using hI'.2.1
      have ey : y=0 := by simp [y,rowY,hi0]
      have hp : 0<yy := hI'.1
      rcases hyy with rfl|rfl <;> linarith
  have hYm : MeasurableSet Y := (measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc
  have hXm : MeasurableSet X := measurableSet_Icc
  rw [openRoomAt_eq_openRect]
  refine (measure_mono (lost_room_tube_subset_window_strips x y w h ε _ hO Y Y X X
    (fun t ht => hV t ht x (Or.inl rfl)) (fun t ht => hV t ht (x+w) (Or.inr rfl))
    (fun t ht => hH t ht y (Or.inl rfl)) (fun t ht => hH t ht (y+h) (Or.inr rfl)))).trans ?_
  apply (inward_strips_area_bound x y w h ε Y Y X X hYm hYm hXm hXm).trans
  change ENNReal.ofReal ε*(volume Y+volume Y+volume X+volume X)≤
    ENNReal.ofReal ε*(2*volume Y+2*volume X)
  ring_nf
  exact le_rfl

#print axioms actual_room_loss_measurable_bound
end EndoJordan

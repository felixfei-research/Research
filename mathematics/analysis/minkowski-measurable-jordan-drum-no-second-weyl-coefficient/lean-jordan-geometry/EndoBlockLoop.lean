import EndoPhysicalStack
import EndoInterIncidence
noncomputable section
namespace EndoJordan
open Set

theorem fin_iUnion_succ {X : Type*} (F : ℕ→Set X) (k : ℕ) :
    (⋃ i : Fin (k+1), F i.val) = (⋃ i : Fin k, F i.val)∪F k := by
  ext z
  simp only [mem_iUnion,mem_union]
  constructor
  · rintro ⟨i,hi⟩
    by_cases H : i.val=k
    · exact Or.inr (H ▸ hi)
    · have H' : i.val<k := by have := i.isLt; omega
      exact Or.inl ⟨⟨_,H'⟩,hi⟩
  · rintro (⟨i,hi⟩|hi)
    · exact ⟨⟨_,i.isLt.trans (Nat.lt_succ_self _)⟩,hi⟩
    · exact ⟨⟨k,Nat.lt_succ_self _⟩,hi⟩

theorem rowStack_exact_union (D : ℝ) (q n : ℕ) (A : Bool) (k : ℕ) :
    rowStack D q n A k =
      (⋃ i : Fin (k+1), rowBody D q n A i.val) ∪
      (⋃ i : Fin k, verticalPassage D q n A i.val) := by
  induction k with
  | zero =>
    rw [fin_iUnion_succ]
    simp [rowStack]
  | succ k ih =>
    rw [rowStack,ih,fin_iUnion_succ (rowBody D q n A) (k+1),
      fin_iUnion_succ (verticalPassage D q n A) k]
    ac_rfl

theorem stack_block_exact (D : ℝ) (q n : ℕ) (A : Bool) :
    assembledBlock D q n A = rowStack D q n A (rows q n-1) ∪ interPassage D q n := by
  rw [rowStack_exact_union]
  have H : 0<rows q n := by unfold rows; positivity
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr H.ne')]
  simp only [assembledBlock,rowBody,iUnion_union_distrib,blockRooms,blockHorizontal,blockVertical]

theorem rowBody_x_right (D : ℝ) (q n : ℕ) (A : Bool) (i : ℕ) :
    rowBody D q n A i⊆Iic (originX D q n+boxX D q n)×ˢ (univ:Set ℝ) := by
  rintro z (hR|hH)
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hR
    exact ⟨hj.1.2.trans (roomRight_le_edge D q n A _ j.isLt),mem_univ _⟩
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hH
    have hJ : j.val+1<2*rows q n := by have := j.isLt; omega
    have hU := roomRight_le_edge D q n A (j.val+1) hJ
    rw [colX_succ] at hU
    have hp := hj.1.2
    change z.1≤colX D q n A j.val+roomWidth D q n A j.val+gap D q n at hp
    exact ⟨show z.1≤_ by linarith [roomWidth_pos D q n A (j.val+1)],mem_univ _⟩

theorem rowStack_x_right (D : ℝ) (q n : ℕ) (A : Bool) (k : ℕ) :
    rowStack D q n A k⊆Iic (originX D q n+boxX D q n)×ˢ (univ:Set ℝ) := by
  induction k with
  | zero => exact rowBody_x_right D q n A 0
  | succ k ih =>
    rintro z ((hK|hV)|hR)
    · exact ih hK
    · have H : 0<rows q n := by unfold rows; positivity
      have hU := roomRight_le_edge D q n A 0 (by omega)
      rw [show colX D q n A 0=originX D q n by simp [colX]] at hU
      have hp := hV.1.2
      change z.1≤originX D q n+(roomWidth D q n A 0-gap D q n)/2+gap D q n at hp
      exact ⟨show z.1≤_ by linarith [roomWidth_gt_gap D q n A 0],mem_univ _⟩
    · exact rowBody_x_right D q n A (k+1) hR

theorem rowStack_bottom_row (D : ℝ) (q n : ℕ) (A : Bool) (k : ℕ) :
    rowBody D q n A 0⊆rowStack D q n A k := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact ih.trans (subset_union_left.trans subset_union_left)

theorem physical_block_simple_loop {D : ℝ} (hD : 0<D) (q n : ℕ) (A : Bool) :
    ∃ F : ℝ→Plane, simpleLoop F ∧ F '' Icc 0 1=frontier (assembledBlock D q n A) ∧
      F 0=(originX D q n,0) := by
  let k := rows q n-1
  let K := rowStack D q n A k
  let P := interPassage D q n
  let x := originX D q n+boxX D q n
  let g := interGap D q n
  let r := radius D q n
  let y := (min (radius D q n) (radius D q (n+1)) - g)/2
  have hp : 0<g := mul_pos (radius_pos _ _ _) (Real.exp_pos _)
  have hM := radius_antitone hD q (Nat.le_succ n)
  have hg := interGap_lt_next D q n
  have hy : 0<y ∧ y+g<r := by
    dsimp [y,g,r]
    rw [min_eq_right hM]
    exact ⟨by linarith,by linarith⟩
  have hK := rowStack_closed D q n A k
  have hKx := rowStack_x_right D q n A k
  change K⊆Iic x×ˢ (univ : Set ℝ) at hKx
  have hP : P = rightTile x g y (y+g) := rfl
  have hPr : P = rect x y g g := rfl
  have hM' : 0<rows q n := by unfold rows; positivity
  let j := 2*rows q n-1
  have hj : j<2*rows q n := by dsimp [j]; omega
  let w := roomWidth D q n A j
  have hw : 0<w := roomWidth_pos _ _ _ _ _
  have hxj : colX D q n A j + w=x := last_room_right_edge _ _ _ _
  have hR : rect (x-w) 0 w r⊆K := by
    apply subset_trans _ (rowStack_bottom_row D q n A k)
    intro z hz
    refine Or.inl (mem_iUnion.mpr ⟨⟨j,hj⟩,?_⟩)
    change z∈rect (colX D q n A j) (rowY D q n 0) w r
    rw [show rowY D q n 0=0 by simp [rowY],show colX D q n A j=x-w by linarith]
    exact hz
  have hR' : Icc (x-w) x ×ˢ Icc y (y+g)⊆K := by
    have H : rect (x-w) 0 w r=Icc (x-w) x ×ˢ Icc 0 r := by
      unfold rect
      rw [sub_add_cancel,zero_add]
    rw [H] at hR
    exact (prod_mono Subset.rfl (Icc_subset_Icc hy.1.le hy.2.le)).trans hR
  have hMeet : K∩P=doorSpan x y (y+g) := by
    rw [hP]
    ext z
    constructor
    · rintro ⟨hk,hp'⟩
      exact ⟨le_antisymm (hKx hk).1 hp'.1.1,hp'.2⟩
    · rintro ⟨hx,hy'⟩
      change z.1=x at hx
      exact ⟨hR' ⟨⟨by linarith, hx.le⟩,hy'⟩,
        ⟨⟨hx.ge,by linarith⟩,hy'⟩⟩
  have hFace := open_door_external_vertical hK hKx
    (fun z hz => ((hMeet.symm ▸ hz) : z∈K∩P).1)
  have hEnds : doorEnds x y (y+g)⊆(interior (K∪P))ᶜ := by
    rw [hP]
    exact right_band_limit_points x g y (y+g) hKx
  have hOp : door x y (y+g)⊆interior (K∪P) := by
    rw [hP]
    exact (horizontal_open_join x w g y (y+g) hw hp).trans
      (interior_mono (union_subset_union hR' Subset.rfl))
  obtain ⟨f,hf,hfR,hf0⟩ := verticalStack_closed_loop D q n A k
  rw [hPr] at hMeet hEnds hOp
  obtain ⟨F,hF,hFR,hF0⟩ := attach_rect_from_left (c:=0) (d:=g) hK hf hfR hp hp
    (Or.inr ⟨rfl,rfl⟩) hp (by simpa only [add_zero] using hMeet)
    (by simpa only [add_zero] using hFace) (by simpa only [add_zero] using hOp)
    (by simpa only [add_zero] using hEnds)
    (by rw [hf0,add_zero]; intro H; have h := H.1; change originX D q n=x at h
        dsimp [x] at h; linarith [boxX_pos D q n])
  exact ⟨F,hF,by simpa only [stack_block_exact,hPr] using hFR,hF0.trans hf0⟩

#print axioms physical_block_simple_loop
end EndoJordan

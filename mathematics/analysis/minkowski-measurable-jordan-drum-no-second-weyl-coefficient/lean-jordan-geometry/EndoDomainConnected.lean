import EndoConnectedTiles
noncomputable section
namespace EndoJordan
open Set Filter

theorem rowStack_regular (D : ℝ) (q n : ℕ) (A : Bool) (k : ℕ) :
    closure (interior (rowStack D q n A k))=rowStack D q n A k := by
  induction k with
  | zero => exact rowBody_regular _ _ _ _ _
  | succ k ih =>
    have hr : closure (interior (verticalPassage D q n A k))=verticalPassage D q n A k :=
      rect_regular (gap_pos D q n) (gap_pos D q n)
    have H := regular_union (rowStack_closed D q n A k)
      (isClosed_rect _ _ _ _) ih hr
    exact regular_union ((rowStack_closed D q n A k).union (isClosed_rect _ _ _ _))
      (rowBody_isClosed _ _ _ _ _) H (rowBody_regular _ _ _ _ _)

theorem rowStack_connected (D : ℝ) (q n : ℕ) (A : Bool) (k : ℕ) :
    IsPreconnected (interior (rowStack D q n A k)) := by
  induction k with
  | zero => exact rowBody_inner_connected _ _ _ _ _
  | succ k ih =>
    let K := rowStack D q n A k
    let P := verticalPassage D q n A k
    let R := rowBody D q n A (k+1)
    let x := originX D q n
    let w := roomWidth D q n A 0
    let r := radius D q n
    let g := gap D q n
    let l := x+(w-g)/2
    let u := l+g
    let y := rowY D q n k+r
    have hRW : rowY D q n (k+1)=y+g := rowY_succ_exact D q n k
    have hRpos : 0<r := radius_pos _ _ _
    have hGpos : 0<g := gap_pos _ _ _
    have hW : g<w := roomWidth_gt_gap _ _ _ _ _
    have hxu : x<l ∧ u<x+w := by dsimp [l,u]; constructor <;> linarith
    have hg : l<u := by dsimp [u]; linarith
    have hPdef : P=Icc l u ×ˢ Icc y (y+g) := rfl
    have hL : Icc l u×ˢ Icc (y-r) y⊆K := by
      rw [show y-r=rowY D q n k by dsimp [y]; ring]
      apply subset_trans _ ((first_room_in_row D q n A k).trans (rowStack_last D q n A k))
      exact prod_mono (Icc_subset_Icc hxu.1.le hxu.2.le) Subset.rfl
    have hR' : Icc l u×ˢ Icc (y+g) (y+g+r)⊆R := by
      rw [← hRW]
      apply subset_trans _ (first_room_in_row D q n A (k+1))
      exact prod_mono (Icc_subset_Icc hxu.1.le hxu.2.le) Subset.rfl
    have hKPo : horizontalDoor y l u⊆interior (K∪P) := by
      refine (horizontal_door_open_join y l u r g hRpos hGpos).trans (interior_mono ?_)
      rw [hPdef]
      exact union_subset_union hL Subset.rfl
    have hPRo : horizontalDoor (y+g) l u⊆interior (K∪P∪R) := by
      refine (horizontal_door_open_join (y+g) l u g r hGpos hRpos).trans (interior_mono ?_)
      rw [show y+g-g=y by ring,← hPdef]
      exact union_subset_union subset_union_right hR'
    let z₀ := ((l+u)/2,y)
    let z₁ := ((l+u)/2,y+g)
    have ha : l<(l+u)/2 ∧ (l+u)/2<u := ⟨by linarith,by linarith⟩
    have hz0K : z₀∈K := hL ⟨⟨ha.1.le,ha.2.le⟩,sub_le_self _ hRpos.le,le_rfl⟩
    have hz0P : z₀∈P := by rw [hPdef]; exact ⟨⟨ha.1.le,ha.2.le⟩,le_rfl,by linarith⟩
    have hz1P : z₁∈P := by rw [hPdef]; exact ⟨⟨ha.1.le,ha.2.le⟩,by linarith,le_rfl⟩
    have hz1R : z₁∈R := hR' ⟨⟨ha.1.le,ha.2.le⟩,le_rfl,by linarith⟩
    have hRegK := rowStack_regular D q n A k
    have hRegP : closure (interior P)=P := rect_regular hGpos hGpos
    have hCon : IsPreconnected (interior (K∪P)) :=
      regular_preconnected_union hRegK hRegP ih (rect_open_preconnected _ _ _ _)
        hz0K hz0P (hKPo ⟨ha,rfl⟩)
    exact regular_preconnected_union (regular_union (rowStack_closed _ _ _ _ _)
      (isClosed_rect _ _ _ _) hRegK hRegP) (rowBody_regular _ _ _ _ _) hCon
      (rowBody_inner_connected _ _ _ _ _) (Or.inr hz1P) hz1R (hPRo ⟨ha,rfl⟩)

theorem block_inner_connected {D : ℝ} (hD : 0<D) (q n : ℕ) (A : Bool) :
    IsPreconnected (interior (assembledBlock D q n A)) := by
  rw [stack_block_exact]
  let k := rows q n-1
  let K := rowStack D q n A k
  let P := interPassage D q n
  let x := originX D q n+boxX D q n
  let g := interGap D q n
  let y := portalY D q n
  have hg : 0 < g := mul_pos (radius_pos _ _ _) (Real.exp_pos _)
  have hRpos := radius_pos D q n
  have hY := port_bounds_y hD q n
  have hM := radius_antitone hD q (Nat.le_succ n)
  have hYu : y+g<radius D q n := hY.2.trans_le hM
  let j := 2*rows q n-1
  have hn : 0<rows q n := by unfold rows; positivity
  have hj : j<2*rows q n := by dsimp [j]; omega
  let w := roomWidth D q n A j
  have hw : 0<w := roomWidth_pos _ _ _ _ _
  have hxj : colX D q n A j + w=x := last_room_right_edge _ _ _ _
  have hR : Icc (x-w) x ×ˢ Icc y (y+g)⊆K := by
    apply subset_trans _ (rowStack_bottom_row D q n A k)
    intro z hz
    apply Or.inl
    apply mem_iUnion.mpr
    refine ⟨⟨j,hj⟩,?_⟩
    change z∈rect (colX D q n A j) (rowY D q n 0) w (radius D q n)
    rw [show rowY D q n 0=0 by simp [rowY],show colX D q n A j=x-w by linarith]
    unfold rect
    rw [sub_add_cancel,zero_add]
    exact prod_mono Subset.rfl (Icc_subset_Icc hY.1.le hYu.le) hz
  have hP : P=Icc x (x+g)×ˢ Icc y (y+g) := rfl
  let z := (x,y+g/2)
  have hZ : z.2∈Ioo y (y+g) := ⟨show y<y+g/2 by linarith,show y+g/2<y+g by linarith⟩
  have hZK : z∈K := hR ⟨⟨sub_le_self _ hw.le,le_rfl⟩,hZ.1.le,hZ.2.le⟩
  have hZP : z∈P := by rw [hP]; exact ⟨⟨le_rfl,le_add_of_nonneg_right hg.le⟩,hZ.1.le,hZ.2.le⟩
  have hZI : z∈interior (K∪P) :=
    interior_mono (union_subset_union hR (hP.symm ▸ Subset.rfl))
      (horizontal_open_join x w g y (y+g) hw hg ⟨rfl,hZ⟩)
  exact regular_preconnected_union (rowStack_regular _ _ _ _ _) (rect_regular hg hg)
    (rowStack_connected _ _ _ _ _) (rect_open_preconnected _ _ _ _) hZK hZP hZI

def finiteOpenCore (D : ℝ) (q : ℕ) (A : ℕ→Bool) (n : ℕ) := interior (finiteBody D q A (n+1))

theorem finiteBody_regular (D : ℝ) (q : ℕ) (A : ℕ→Bool) (n : ℕ) :
    closure (interior (finiteBody D q A n))=finiteBody D q A n := by
  induction n with
  | zero => simp [finiteBody]
  | succ n ih =>
    unfold finiteBody
    rw [fin_iUnion_succ (fun i => assembledBlock D q i (A i))]
    exact regular_union (isClosed_iUnion_of_finite fun _ => assembledBlock_isClosed _ _ _ _)
      (assembledBlock_isClosed _ _ _ _) ih (block_regular D q n (A n))

theorem finiteOpenCore_preconnected {D : ℝ} (hD : 0<D) (q : ℕ) (A : ℕ→Bool) (n : ℕ) :
    IsPreconnected (finiteOpenCore D q A n) := by
  induction n with
  | zero =>
    unfold finiteOpenCore finiteBody
    rw [fin_iUnion_succ (fun i => assembledBlock D q i (A i))]
    simpa using block_inner_connected hD q 0 (A 0)
  | succ n ih =>
    unfold finiteOpenCore finiteBody
    rw [fin_iUnion_succ (fun i => assembledBlock D q i (A i))]
    let K := finiteBody D q A (n+1)
    let L := assembledBlock D q (n+1) (A (n+1))
    let y := portalY D q n
    let g := interGap D q n
    let p := (portalX D q n,y+g/2)
    have hg : 0<g := mul_pos (radius_pos _ _ _) (Real.exp_pos _)
    have hP : p∈openPort D q n := ⟨rfl,show y<y+g/2 by linarith,show y+g/2<y+g by linarith⟩
    have hpC : p∈closedPort D q n := ⟨hP.1,hP.2.1.le,hP.2.2.le⟩
    have H := block_contact hD q n (A n) (A (n+1))
    have hps : p∈assembledBlock D q n (A n)∩L := H.symm ▸ hpC
    have hBs : assembledBlock D q n (A n)⊆K :=
      fun p hp => mem_iUnion.mpr ⟨⟨n,Nat.lt_succ_self _⟩,hp⟩
    exact regular_preconnected_union (finiteBody_regular _ _ _ _) (block_regular _ _ _ _)
      ih (block_inner_connected hD q (n+1) (A (n+1))) (hBs hps.1) hps.2
      (interior_mono (union_subset_union hBs Subset.rfl) (block_open_port hD q n (A n) (A (n+1)) hP))

theorem actual_assembled_connected {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) : IsConnected (assembledDomain D q A) := by
  let C := finiteOpenCore D q A
  let U := ⋃ n, C n
  have M : Monotone C := by
    intro n m h
    apply interior_mono
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨⟨i.val,i.isLt.trans_le (Nat.succ_le_succ h)⟩,hi⟩
  let z := (originX D q 0+roomWidth D q 0 (A 0) 0/2,radius D q 0/2)
  have hZ : z∈interior (rect (originX D q 0) 0 (roomWidth D q 0 (A 0) 0) (radius D q 0)) := by
    rw [closed_rect_inner_eq]
    change (originX D q 0<originX D q 0+roomWidth D q 0 (A 0) 0/2 ∧
      originX D q 0+roomWidth D q 0 (A 0) 0/2<originX D q 0+roomWidth D q 0 (A 0) 0) ∧
      ((0:ℝ)<radius D q 0/2 ∧ radius D q 0/2<0+radius D q 0)
    have w := roomWidth_pos D q 0 (A 0) 0
    have r := radius_pos D q 0
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hZ' : z∈C 0 := by
    refine interior_mono ?_ hZ
    intro p hp
    have : p∈rowBody D q 0 (A 0) 0 := first_room_in_row D q 0 (A 0) 0 (by simpa [rowY] using hp)
    exact mem_iUnion.mpr ⟨0,stack_block_exact D q 0 (A 0) ▸ Or.inl (rowStack_bottom_row _ _ _ _ _ this)⟩
  have hU : IsPreconnected U := isPreconnected_iUnion
    ⟨z,mem_iInter.mpr fun n => M (Nat.zero_le n) hZ'⟩
    (finiteOpenCore_preconnected (by linarith : 0<D) q A)
  have hUd : U⊆assembledDomain D q A := by
    intro p hp
    obtain ⟨n,hn⟩ := mem_iUnion.mp hp
    have Hp : finiteBody D q A (n+1)⊆assembledClosed D q A := by
      intro z hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact Or.inr (mem_iUnion.mpr ⟨i.val,hi⟩)
    exact interior_mono Hp hn
  have hBlocks : (⋃ n, assembledBlock D q n (A n))⊆closure U := by
    intro p hp
    obtain ⟨n,hn⟩ := mem_iUnion.mp hp
    have H : assembledBlock D q n (A n)⊆finiteBody D q A (n+1) :=
      fun p hp => mem_iUnion.mpr ⟨⟨n,Nat.lt_succ_self _⟩,hp⟩
    have hp' := H hn
    have h := closure_mono (subset_iUnion C n)
    change closure (interior (finiteBody D q A (n+1))) ⊆ closure U at h
    rw [finiteBody_regular D q A (n+1)] at h
    exact h hp'
  have hTip : terminalPoint D q∈closure (⋃ n, assembledBlock D q n (A n)) := by
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (assembled_tails_in_ball hD hD₂ q hq A ε he)
    obtain ⟨p,hp⟩ := assembledBlock_nonempty D q N (A N)
    exact ⟨p,mem_iUnion.mpr ⟨N,hp⟩,by rw [dist_comm]; exact hN N le_rfl hp⟩
  have hcl : assembledClosed D q A⊆closure U := by
    rintro p (hp|hp)
    · change p=terminalPoint D q at hp
      subst p
      have H := closure_mono hBlocks hTip
      rwa [closure_closure] at H
    · exact hBlocks hp
  exact ⟨⟨z,hUd (mem_iUnion.mpr ⟨0,hZ'⟩)⟩,
    hU.subset_closure hUd (interior_subset.trans hcl)⟩

#print axioms actual_assembled_connected
end EndoJordan

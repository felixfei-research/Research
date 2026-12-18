import EndoRowBody
import EndoVerticalExclusion
noncomputable section
namespace EndoJordan
open Set

def rowStack (D : ℝ) (q n : ℕ) (A : Bool) : ℕ→Set Plane
  | 0 => rowBody D q n A 0
  | k+1 => rowStack D q n A k ∪ verticalPassage D q n A k ∪ rowBody D q n A (k+1)

theorem rowStack_closed (D : ℝ) (q n : ℕ) (A : Bool) (k : ℕ) :
    IsClosed (rowStack D q n A k) := by
  induction k with
  | zero => exact rowBody_isClosed _ _ _ _ _
  | succ k ih => exact (ih.union (isClosed_rect _ _ _ _)).union (rowBody_isClosed _ _ _ _ _)

theorem rowStack_last (D : ℝ) (q n : ℕ) (A : Bool) (k : ℕ) :
    rowBody D q n A k⊆rowStack D q n A k := by
  cases k
  · exact Subset.rfl
  · exact subset_union_right

theorem rowY_succ_exact (D : ℝ) (q n k : ℕ) :
    rowY D q n (k+1)=rowY D q n k+radius D q n+gap D q n := by
  unfold rowY
  push_cast
  ring

theorem rowStack_upper (D : ℝ) (q n : ℕ) (A : Bool) (k : ℕ) :
    rowStack D q n A k⊆(univ:Set ℝ)×ˢ Iic (rowY D q n k+radius D q n) := by
  induction k with
  | zero => exact (rowBody_band _ _ _ _ _).trans (prod_mono Subset.rfl Icc_subset_Iic_self)
  | succ k ih =>
    rintro z ((hK|hP)|hR)
    · have H := (ih hK).2
      change z.2≤rowY D q n k+radius D q n at H
      refine ⟨mem_univ _,?_⟩
      change z.2≤rowY D q n (k+1)+radius D q n
      rw [rowY_succ_exact]
      linarith [gap_pos D q n,radius_pos D q n]
    · have H := hP.2.2
      change z.2≤rowY D q n k+radius D q n+gap D q n at H
      refine ⟨mem_univ _,?_⟩
      change z.2≤rowY D q n (k+1)+radius D q n
      rw [rowY_succ_exact]
      linarith [radius_pos D q n]
    · exact ⟨mem_univ _,(rowBody_band _ _ _ _ _ hR).2.2⟩

theorem rowY_nonneg_any (D : ℝ) (q n i : ℕ) : 0≤rowY D q n i :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (radius_pos _ _ _).le (gap_pos _ _ _).le)

theorem verticalStack_closed_loop (D : ℝ) (q n : ℕ) (A : Bool) (k : ℕ) :
    ∃ f : ℝ→Plane, simpleLoop f ∧ f '' Icc 0 1=frontier (rowStack D q n A k) ∧ f 0=(originX D q n,0) := by
  induction k with
  | zero =>
    obtain ⟨f,hf,hR,h0⟩ := actual_row_closed_loop D q n A 0
    exact ⟨f,hf,hR,by simpa [rowY] using h0⟩
  | succ k ih =>
    obtain ⟨f,hf,hfR,hf0⟩ := ih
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
    have hlu : l<u := by dsimp [u]; linarith
    have hY₀ : 0<y := add_pos_of_nonneg_of_pos (rowY_nonneg_any _ _ _ _) hRpos
    have hKc : IsClosed K := rowStack_closed D q n A k
    have hPc : IsClosed P := isClosed_rect _ _ _ _
    have hRc : IsClosed R := rowBody_isClosed D q n A (k+1)
    have hK1 : K⊆(univ:Set ℝ)×ˢ Iic y := rowStack_upper D q n A k
    have hR1 : R⊆(univ:Set ℝ)×ˢ Ici (y+g) := by
      rw [← hRW]
      exact (rowBody_band D q n A (k+1)).trans (prod_mono Subset.rfl Icc_subset_Ici_self)
    have hPdef : P=Icc l u ×ˢ Icc y (y+g) := rfl
    have hP₀ : P⊆(univ:Set ℝ)×ˢ Ici y := by
      rw [hPdef]
      exact prod_mono (subset_univ _) Icc_subset_Ici_self
    have hP₁ : K∪P⊆(univ:Set ℝ)×ˢ Iic (y+g) := by
      apply union_subset _ _
      · exact hK1.trans (prod_mono Subset.rfl (Iic_subset_Iic.mpr (by linarith)))
      · rw [hPdef]
        exact prod_mono (subset_univ _) Icc_subset_Iic_self
    have hL : Icc l u×ˢ Icc (y-r) y⊆K := by
      rw [show y-r=rowY D q n k by dsimp [y]; ring]
      apply subset_trans _ ((first_room_in_row D q n A k).trans (rowStack_last D q n A k))
      exact prod_mono (Icc_subset_Icc hxu.1.le hxu.2.le) Subset.rfl
    have hR' : Icc l u×ˢ Icc (y+g) (y+g+r)⊆R := by
      rw [← hRW]
      apply subset_trans _ (first_room_in_row D q n A (k+1))
      exact prod_mono (Icc_subset_Icc hxu.1.le hxu.2.le) Subset.rfl
    have hKP : K∩P=horizontalSpan y l u := by
      ext z
      constructor
      · rintro ⟨hk,hp⟩
        rw [hPdef] at hp
        exact ⟨hp.1,le_antisymm (hK1 hk).2 hp.2.1⟩
      · rintro ⟨hX,hY⟩
        change z.2=y at hY
        refine ⟨hL ⟨hX,⟨by linarith, hY.le⟩⟩,?_⟩
        rw [hPdef]
        exact ⟨hX,⟨hY.ge,by linarith⟩⟩
    have hPR : (K∪P)∩R=horizontalSpan (y+g) l u := by
      ext z
      constructor
      · rintro ⟨(hk|hp),hr'⟩
        · have H := (hK1 hk).2
          have E := (hR1 hr').2
          change z.2≤y at H
          change y+g≤z.2 at E
          linarith
        · rw [hPdef] at hp
          exact ⟨hp.1,le_antisymm hp.2.2 (hR1 hr').2⟩
      · rintro ⟨hX,hY⟩
        change z.2=y+g at hY
        refine ⟨Or.inr ?_, hR' ⟨hX,⟨hY.ge,by linarith⟩⟩⟩
        rw [hPdef]
        exact ⟨hX,⟨by linarith,hY.le⟩⟩
    have hKPo : horizontalDoor y l u⊆interior (K∪P) := by
      refine (horizontal_door_open_join y l u r g hRpos hGpos).trans (interior_mono ?_)
      rw [hPdef]
      exact union_subset_union hL Subset.rfl
    have hPRo : horizontalDoor (y+g) l u⊆interior (K∪P∪R) := by
      refine (horizontal_door_open_join (y+g) l u g r hGpos hRpos).trans (interior_mono ?_)
      rw [show y+g-g=y by ring,← hPdef]
      exact union_subset_union subset_union_right hR'
    have hKPe : horizontalEnds y l u⊆(interior (K∪P))ᶜ := by
      rw [hPdef]
      exact endpoints_above_connector y g l u hK1
    have hPRe : horizontalEnds (y+g) l u⊆(interior (K∪P∪R))ᶜ := by
      rw [hPdef]
      have H : y+g-g=y := by ring
      have hh : K⊆(univ:Set ℝ)×ˢ Iic (y+g-g) := by simpa only [H] using hK1
      simpa only [H] using endpoints_below_connector (y+g) g l u hGpos (E:=K) (L:=R) hh hR1
    have href : P=rect l y g g := rfl
    obtain ⟨p,hp,hpR,hp0⟩ := rectangle_loop_at (x:=l) (y:=y) (w:=g) (h:=g) hGpos hGpos
    rw [← href] at hpR
    have hPtop : (l,y+g)∈frontier P := by
      rw [hPc.frontier_eq,hPdef,interior_prod_eq,interior_Icc,interior_Icc]
      exact ⟨⟨⟨le_rfl,hlu.le⟩,by linarith,le_rfl⟩,fun h => (lt_irrefl _) h.1.1⟩
    obtain ⟨p',hp',hpR',hp0'⟩ := loop_reanchor hp (hpR.symm ▸ hPtop)
    obtain ⟨F,hF,hFR,hF0⟩ := glue_vertical_jordan hKc hPc hlu hKP
      (horizontal_frontier_of_bound hKc (fun z hz => ((hKP.symm ▸ hz) : z∈K∩P).1) (Or.inl hK1))
      (horizontal_frontier_of_bound hPc (fun z hz => ((hKP.symm ▸ hz) : z∈K∩P).2) (Or.inr hP₀))
      hKPo hKPe hf hp' hfR (hpR'.trans hpR)
      (by rw [hf0]; intro H; have h := H.2; change (0:ℝ)=y at h; linarith)
      (by rw [hp0']; intro H; have h := H.2; change y+g=y at h; linarith)
    obtain ⟨G,hG,hGR,hG0⟩ := actual_row_closed_loop D q n A (k+1)
    have hKC := hKc.union hPc
    obtain ⟨B,hB,hBR,hB0⟩ := glue_vertical_jordan hKC hRc hlu hPR
      (horizontal_frontier_of_bound hKC (fun z hz => ((hPR.symm ▸ hz) : z∈(K∪P)∩R).1) (Or.inl hP₁))
      (horizontal_frontier_of_bound hRc (fun z hz => ((hPR.symm ▸ hz) : z∈(K∪P)∩R).2) (Or.inr hR1))
      hPRo hPRe hF hG hFR hGR
      (by rw [hF0,hf0]; intro H; have h := H.2; change (0:ℝ)=y+g at h; linarith)
      (by rw [hG0]; intro H; have h := H.1.1; change l≤x at h; linarith [hxu.1])
    exact ⟨B,hB,hBR,hB0.trans (hF0.trans hf0)⟩

#print axioms verticalStack_closed_loop
end EndoJordan

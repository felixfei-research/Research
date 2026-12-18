import EndoActualRow
noncomputable section
namespace EndoJordan
open Set

def rowBody (D : ℝ) (q n : ℕ) (A : Bool) (i : ℕ) : Set Plane :=
  (⋃ j : Fin (2*rows q n), room D q n A i j.val) ∪
    (⋃ j : Fin (2*rows q n-1), horizontalPassage D q n A i j.val)

theorem rowBody_exact_chain (D : ℝ) (q n : ℕ) (A : Bool) (i : ℕ) :
    rowBody D q n A i =
      chainPrefix (rowStripX D q n A) (rowStripBottom D q n i)
        (rowStripTop D q n i) (4*rows q n-1) := by
  have Hrows : 0<rows q n := by unfold rows; positivity
  ext z
  constructor
  · rintro (hz|hz)
    · obtain ⟨j,h⟩ := mem_iUnion.mp hz
      have H : 2*j.val<4*rows q n-1 := by have := j.isLt; omega
      exact mem_iUnion.mpr ⟨⟨_,H⟩,by rw [physical_row_tile_room]; exact h⟩
    · obtain ⟨j,h⟩ := mem_iUnion.mp hz
      have H : 2*j.val+1<4*rows q n-1 := by have := j.isLt; omega
      exact mem_iUnion.mpr ⟨⟨_,H⟩,by rw [physical_row_tile_horizontal]; exact h⟩
  · intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    by_cases H : k.val%2=0
    · have K : k.val=2*(k.val/2) := by omega
      have Hk : k.val/2<2*rows q n := by have := k.isLt; omega
      exact Or.inl (mem_iUnion.mpr ⟨⟨_,Hk⟩,by
        simpa only [← physical_row_tile_room D q n i (k.val/2) A,←K] using hk⟩)
    · have K : k.val=2*(k.val/2)+1 := by omega
      have Hk : k.val/2<2*rows q n-1 := by have := k.isLt; omega
      exact Or.inr (mem_iUnion.mpr ⟨⟨_,Hk⟩,by
        simpa only [← physical_row_tile_horizontal D q n i (k.val/2) A,←K] using hk⟩)

theorem actual_row_closed_loop (D : ℝ) (q n : ℕ) (A : Bool) (i : ℕ) :
    ∃ f : ℝ→Plane, simpleLoop f ∧ f '' Icc 0 1=frontier (rowBody D q n A i) ∧
      f 0=(originX D q n,rowY D q n i) := by
  rw [rowBody_exact_chain]
  have Hrows : 0<rows q n := by unfold rows; positivity
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show 4*rows q n-1≠0 by omega)
  rw [hm]
  exact physical_row_closed_loop D q n i m A

theorem rowBody_isClosed (D : ℝ) (q n : ℕ) (A : Bool) (i : ℕ) :
    IsClosed (rowBody D q n A i) := by
  rw [rowBody_exact_chain]
  exact chainPrefix_closed _ _ _ _

theorem rowBody_band (D : ℝ) (q n : ℕ) (A : Bool) (i : ℕ) :
    rowBody D q n A i⊆(univ:Set ℝ)×ˢ Icc (rowY D q n i) (rowY D q n i+radius D q n) := by
  rintro z (hR|hH)
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hR
    exact ⟨mem_univ _,hj.2⟩
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hH
    have hjY := hj.2
    change rowY D q n i+(radius D q n-gap D q n)/2≤z.2 ∧
      z.2≤rowY D q n i+(radius D q n-gap D q n)/2+gap D q n at hjY
    exact ⟨mem_univ _,by linarith [hjY.1,gap_lt_radius D q n],
      by linarith [hjY.2,gap_lt_radius D q n]⟩

theorem first_room_in_row (D : ℝ) (q n : ℕ) (A : Bool) (i : ℕ) :
    rect (originX D q n) (rowY D q n i) (roomWidth D q n A 0) (radius D q n) ⊆ rowBody D q n A i := by
  have H : 0<rows q n := by unfold rows; positivity
  intro z hz
  refine Or.inl (mem_iUnion.mpr ⟨⟨0,by omega⟩,?_⟩)
  simpa [room,colX] using hz

#print axioms actual_row_closed_loop
end EndoJordan

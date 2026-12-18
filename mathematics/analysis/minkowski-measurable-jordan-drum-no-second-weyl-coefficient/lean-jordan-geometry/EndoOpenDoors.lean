import EndoJordanBoundarySet
noncomputable section
namespace EndoJordan
open Set

theorem horizontal_open_join (x left right ylo yhi : ℝ) (hl : 0<left) (hr : 0<right) :
    {x} ×ˢ Ioo ylo yhi ⊆ interior ((Icc (x-left) x ×ˢ Icc ylo yhi) ∪
      (Icc x (x+right) ×ˢ Icc ylo yhi)) := by
  let U : Set Plane := Ioo (x-left) (x+right) ×ˢ Ioo ylo yhi
  apply subset_trans _ (interior_maximal (t:=U) _ (isOpen_Ioo.prod isOpen_Ioo))
  · rintro p ⟨hp,hy⟩
    have hp' : p.1=x := hp
    have hl' : x-left<p.1 := by rw [hp']; linarith
    have hr' : p.1<x+right := by rw [hp']; linarith
    exact ⟨⟨hl',hr'⟩,hy⟩
  · rintro p ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    by_cases hx : p.1≤x
    · exact Or.inl ⟨⟨h₁.le,hx⟩,⟨h₃.le,h₄.le⟩⟩
    · exact Or.inr ⟨⟨le_of_not_ge hx,h₂.le⟩,⟨h₃.le,h₄.le⟩⟩

theorem horizontal_left_open_actual (D : ℝ) (q n : ℕ) (A : ℕ→Bool)
    (i : Fin (rows q n)) (j : Fin (2*rows q n-1)) :
    let g := gap D q n
    let x := colX D q n (A n) j.val+roomWidth D q n (A n) j.val
    let y := rowY D q n i.val+(radius D q n-g)/2
    {x} ×ˢ Ioo y (y+g) ⊆ assembledDomain D q A := by
  dsimp
  let g := gap D q n
  let w := roomWidth D q n (A n) j.val
  let x := colX D q n (A n) j.val+w
  let y := rowY D q n i.val+(radius D q n-g)/2
  have gP : 0<g := gap_pos _ _ _
  have wP : 0<w := roomWidth_pos _ _ _ _ _
  have hG := gap_lt_radius D q n
  refine (horizontal_open_join x w g y (y+g) wP gP).trans (interior_mono ?_)
  rintro z (⟨hX,hY⟩|h)
  · have k : j.val<2*rows q n := by have := j.isLt; omega
    let jj : Fin (2*rows q n) := ⟨j.val,k⟩
    apply Or.inr
    apply mem_iUnion.mpr
    refine ⟨n,Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨jj,?_⟩⟩)))⟩
    simp only [room,rect,mem_prod,mem_Icc]
    change (colX D q n (A n) j.val≤z.1 ∧ z.1≤x) ∧
      (rowY D q n i.val≤z.2 ∧ z.2≤rowY D q n i.val+radius D q n)
    exact ⟨⟨by have := hX.1; dsimp [x] at this; linarith,hX.2⟩,
      ⟨by have := hY.1; dsimp [y,g] at this; linarith,
       by have := hY.2; dsimp [y,g] at this; linarith⟩⟩
  · exact Or.inr (mem_iUnion.mpr ⟨n,Or.inl (Or.inl (Or.inr
      (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,h⟩⟩)))⟩)

#print axioms horizontal_left_open_actual
end EndoJordan

import EndoJordanPlacement
noncomputable section
namespace EndoJordan
open Set
open scoped BigOperators

theorem roomWidth_pos (D : ℝ) (q n : ℕ) (A : Bool) (j : ℕ) :
    0<roomWidth D q n A j :=
  mul_pos (radius_pos _ _ _) (zero_lt_one.trans_le (generatorWidth_ge A j))

theorem roomWidth_ge_radius (D : ℝ) (q n : ℕ) (A : Bool) (j : ℕ) :
    radius D q n≤roomWidth D q n A j := by
  unfold roomWidth
  simpa using mul_le_mul_of_nonneg_left (generatorWidth_ge A j) (radius_pos D q n).le

theorem roomWidth_gt_gap (D : ℝ) (q n : ℕ) (A : Bool) (j : ℕ) :
    gap D q n<roomWidth D q n A j :=
  (gap_lt_radius _ _ _).trans_le (roomWidth_ge_radius _ _ _ _ _)

theorem centered_window_internal (h w : ℝ) (hw : 0<w) (hlt : w<h) :
    (0:ℝ)<(h-w)/2 ∧ (h-w)/2+w<h := by constructor <;> linarith

theorem horizontal_contacts (D : ℝ) (q n : ℕ) (A : Bool) (i j : ℕ) :
    let r := radius D q n
    let g := gap D q n
    let x := colX D q n A j+roomWidth D q n A j
    let y := rowY D q n i+(r-g)/2
    room D q n A i j ∩ horizontalPassage D q n A i j = {x} ×ˢ Icc y (y+g) ∧
    horizontalPassage D q n A i j ∩ room D q n A i (j+1) = {x+g} ×ˢ Icc y (y+g) := by
  dsimp
  have w := roomWidth_pos D q n A j
  have w' := roomWidth_pos D q n A (j+1)
  have h := gap_pos D q n
  have hg := gap_lt_radius D q n
  constructor
  · ext p
    rcases p with ⟨a,b⟩
    simp only [room,horizontalPassage,rect,mem_inter_iff,mem_prod,mem_Icc,mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,⟨⟨h5,h6⟩,⟨h7,h8⟩⟩⟩
      exact ⟨le_antisymm h2 h5,h7,h8⟩
    · rintro ⟨rfl,h7,h8⟩
      exact ⟨⟨⟨by linarith,le_rfl⟩,⟨by linarith,by linarith⟩⟩,
        ⟨⟨le_rfl,by linarith⟩,⟨h7,h8⟩⟩⟩
  · ext p
    rcases p with ⟨a,b⟩
    simp only [room,horizontalPassage,rect,colX_succ,mem_inter_iff,mem_prod,mem_Icc,mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,⟨⟨h5,h6⟩,⟨h7,h8⟩⟩⟩
      exact ⟨le_antisymm h2 h5,h3,h4⟩
    · rintro ⟨rfl,h7,h8⟩
      exact ⟨⟨⟨by linarith,le_rfl⟩,⟨h7,h8⟩⟩,
        ⟨⟨le_rfl,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩

theorem vertical_contacts (D : ℝ) (q n : ℕ) (A : Bool) (i : ℕ) :
    let r := radius D q n
    let g := gap D q n
    let x := originX D q n+(roomWidth D q n A 0-g)/2
    let y := rowY D q n i+r
    room D q n A i 0 ∩ verticalPassage D q n A i = Icc x (x+g) ×ˢ {y} ∧
    verticalPassage D q n A i ∩ room D q n A (i+1) 0 = Icc x (x+g) ×ˢ {y+g} := by
  have h := gap_pos D q n
  have hr := radius_pos D q n
  have hg := roomWidth_gt_gap D q n A 0
  have e₁ : colX D q n A 0=originX D q n := by simp [colX]
  have ey : rowY D q n (i+1)=rowY D q n i+radius D q n+gap D q n := by
    unfold rowY
    push_cast
    ring
  dsimp
  constructor
  · ext p
    rcases p with ⟨a,b⟩
    simp only [room,verticalPassage,rect,e₁,mem_inter_iff,mem_prod,mem_Icc,mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,⟨⟨h5,h6⟩,⟨h7,h8⟩⟩⟩
      exact ⟨⟨h5,h6⟩,le_antisymm h4 h7⟩
    · rintro ⟨⟨h5,h6⟩,rfl⟩
      exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,le_rfl⟩⟩,
        ⟨⟨h5,h6⟩,⟨le_rfl,by linarith⟩⟩⟩
  · ext p
    rcases p with ⟨a,b⟩
    simp only [room,verticalPassage,rect,e₁,ey,mem_inter_iff,mem_prod,mem_Icc,mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,⟨⟨h5,h6⟩,⟨h7,h8⟩⟩⟩
      exact ⟨⟨h1,h2⟩,le_antisymm h4 h7⟩
    · rintro ⟨⟨h5,h6⟩,rfl⟩
      exact ⟨⟨⟨h5,h6⟩,⟨by linarith,le_rfl⟩⟩,
        ⟨⟨by linarith,by linarith⟩,⟨le_rfl,by linarith⟩⟩⟩

#print axioms horizontal_contacts
#print axioms vertical_contacts
end EndoJordan

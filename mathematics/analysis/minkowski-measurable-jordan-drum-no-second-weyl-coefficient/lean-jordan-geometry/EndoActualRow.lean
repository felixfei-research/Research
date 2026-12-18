import EndoLinearTileChain
import EndoWindowLocalization
noncomputable section
namespace EndoJordan
open Set

def rowStripX (D : ℝ) (q n : ℕ) (A : Bool) (k : ℕ) : ℝ :=
   colX D q n A (k/2)+(if k%2=0 then 0 else roomWidth D q n A (k/2))
def rowStripBottom (D : ℝ) (q n i k : ℕ) : ℝ :=
   if k%2=0 then rowY D q n i else horY D q n i
def rowStripTop (D : ℝ) (q n i k : ℕ) : ℝ :=
   if k%2=0 then rowY D q n i+radius D q n else horY D q n i+gap D q n

theorem rowStripX_even (D : ℝ) (q n : ℕ) (A : Bool) (j : ℕ) :
    rowStripX D q n A (2*j)=colX D q n A j := by
  unfold rowStripX
  rw [show (2*j)/2=j by omega,show (2*j)%2=0 by omega,if_pos rfl,add_zero]
theorem rowStripX_odd (D : ℝ) (q n : ℕ) (A : Bool) (j : ℕ) :
    rowStripX D q n A (2*j+1)=colX D q n A j+roomWidth D q n A j := by
  unfold rowStripX
  rw [show (2*j+1)/2=j by omega,show (2*j+1)%2=1 by omega,if_neg (by decide : (1:ℕ)≠0)]
theorem rowStripX_strictMono (D : ℝ) (q n : ℕ) (A : Bool) :
    StrictMono (rowStripX D q n A) := by
  apply strictMono_nat_of_lt_succ
  intro k
  by_cases e : k%2=0
  · have H : k=2*(k/2) := by omega
    conv_lhs => rw [H,rowStripX_even]
    conv_rhs => rw [H,rowStripX_odd]
    linarith [roomWidth_pos D q n A (k/2)]
  · have H : k=2*(k/2)+1 := by omega
    conv_lhs => rw [H,rowStripX_odd]
    conv_rhs => rw [H,show 2*(k/2)+1+1=2*(k/2+1) by omega,rowStripX_even,colX_succ]
    linarith [gap_pos D q n]

theorem rowStrip_nesting (D : ℝ) (q n i : ℕ) :
    ∀ k, rowStripBottom D q n i k≤rowStripBottom D q n i (k+1) ∧
      rowStripTop D q n i (k+1)≤rowStripTop D q n i k ∨
      rowStripBottom D q n i (k+1)<rowStripBottom D q n i k ∧
      rowStripTop D q n i k<rowStripTop D q n i (k+1) := by
  intro k
  unfold rowStripBottom rowStripTop horY
  have hg := gap_lt_radius D q n
  by_cases e : k%2=0
  · rw [if_pos e, if_neg (show (k+1)%2≠0 by omega),if_pos e,if_neg (show (k+1)%2≠0 by omega)]
    exact Or.inl ⟨by linarith,by linarith⟩
  · rw [if_neg e, if_pos (show (k+1)%2=0 by omega),if_neg e,if_pos (show (k+1)%2=0 by omega)]
    exact Or.inr ⟨by linarith,by linarith⟩

theorem physical_row_closed_loop (D : ℝ) (q n i m : ℕ) (A : Bool) :
    ∃ f : ℝ→Plane, simpleLoop f ∧
      f '' Icc 0 1=frontier (chainPrefix (rowStripX D q n A) (rowStripBottom D q n i)
        (rowStripTop D q n i) (m+1)) ∧ f 0=(originX D q n,rowY D q n i) := by
  have hY : ∀ k, rowStripBottom D q n i k<rowStripTop D q n i k := by
    intro k
    unfold rowStripBottom rowStripTop
    split_ifs <;> linarith [radius_pos D q n,gap_pos D q n]
  obtain ⟨f,hf,hfR,hf0⟩ := chainPrefix_simple_loop _ _ _ (rowStripX_strictMono D q n A)
    hY (rowStrip_nesting D q n i) m
  refine ⟨f,hf,hfR,?_⟩
  simpa [rowStripX,colX,rowStripBottom] using hf0

theorem physical_row_tile_room (D : ℝ) (q n i j : ℕ) (A : Bool) :
    chainTile (rowStripX D q n A) (rowStripBottom D q n i) (rowStripTop D q n i) (2*j) =
      room D q n A i j := by
  unfold chainTile rowStripBottom rowStripTop room rect
  rw [rowStripX_even,rowStripX_odd,if_pos (show (2*j)%2=0 by omega),
      if_pos (show (2*j)%2=0 by omega)]

theorem physical_row_tile_horizontal (D : ℝ) (q n i j : ℕ) (A : Bool) :
    chainTile (rowStripX D q n A) (rowStripBottom D q n i) (rowStripTop D q n i) (2*j+1) =
      horizontalPassage D q n A i j := by
  unfold chainTile rowStripBottom rowStripTop horizontalPassage rect
  rw [rowStripX_odd,show 2*j+1+1=2*(j+1) by omega,rowStripX_even,colX_succ,
      if_neg (show (2*j+1)%2≠0 by omega),if_neg (show (2*j+1)%2≠0 by omega)]
  rfl

#print axioms physical_row_closed_loop
end EndoJordan

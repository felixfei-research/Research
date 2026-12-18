import EndoPrintedScale
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
noncomputable section
namespace EndoJordan
open Set Filter MeasureTheory
open scoped Topology BigOperators
abbrev Plane := ℝ × ℝ

/-- Block index n represents printed n+1. Exact generator dimensions are those
used by the published room-spray theorem. The two type choices may be supplied
as the already defined printed epoch types: geometry is independent of them. -/
def rows (q n : ℕ) : ℕ := (n+1)^q
def radius (D : ℝ) (q n : ℕ) : ℝ := (EndoSpray.blockEdge (2*q) (n+1) : ℝ)^(-1/D)
def gap (D : ℝ) (q n : ℕ) : ℝ := radius D q n * Real.exp (-((n+1:ℕ):ℝ)^2)
def interGap (D : ℝ) (q n : ℕ) : ℝ := radius D q (n+1) * Real.exp (-((n+1:ℕ):ℝ)^2)
def boxX (D : ℝ) (q n : ℕ) : ℝ :=
  (rows q n:ℝ)*(5/2)*radius D q n + (2*(rows q n:ℝ)-1)*gap D q n
def boxY (D : ℝ) (q n : ℕ) : ℝ :=
  (rows q n:ℝ)*radius D q n+((rows q n:ℝ)-1)*gap D q n
def originX (D : ℝ) (q n : ℕ) : ℝ :=
   ∑ k ∈ Finset.range n, (boxX D q k+interGap D q k)
def rect (x y w h : ℝ) : Set Plane := Icc x (x+w) ×ˢ Icc y (y+h)
def openRect (x y w h : ℝ) : Set Plane := Ioo x (x+w) ×ˢ Ioo y (y+h)
def generatorWidth (A : Bool) (j : ℕ) : ℝ :=
   if A then if Even j then 1 else 3/2 else 5/4
def roomWidth (D : ℝ) (q n : ℕ) (A : Bool) (j : ℕ) : ℝ :=
   radius D q n*generatorWidth A j
def colX (D : ℝ) (q n : ℕ) (A : Bool) (j : ℕ) : ℝ :=
   originX D q n+(∑ k ∈ Finset.range j, roomWidth D q n A k)+j*gap D q n
def rowY (D : ℝ) (q n i : ℕ) : ℝ :=
   i*(radius D q n+gap D q n)
def room (D : ℝ) (q n : ℕ) (A : Bool) (i j : ℕ) : Set Plane :=
   rect (colX D q n A j) (rowY D q n i) (roomWidth D q n A j) (radius D q n)
def horizontalPassage (D : ℝ) (q n : ℕ) (A : Bool) (i j : ℕ) : Set Plane :=
   rect (colX D q n A j+roomWidth D q n A j)
     (rowY D q n i+(radius D q n-gap D q n)/2) (gap D q n) (gap D q n)
def verticalPassage (D : ℝ) (q n : ℕ) (A : Bool) (i : ℕ) : Set Plane :=
   rect (originX D q n+(roomWidth D q n A 0-gap D q n)/2)
     (rowY D q n i+radius D q n) (gap D q n) (gap D q n)
def interPassage (D : ℝ) (q n : ℕ) : Set Plane :=
   rect (originX D q n+boxX D q n)
     ((min (radius D q n) (radius D q (n+1))-interGap D q n)/2)
     (interGap D q n) (interGap D q n)

theorem radius_pos (D : ℝ) (q n : ℕ) : 0<radius D q n := by
  unfold radius
  exact Real.rpow_pos_of_pos (by exact_mod_cast (Nat.succ_pos n).trans_le (EndoSpray.blockEdge_self_le _ _)) _
theorem gap_pos (D : ℝ) (q n : ℕ) : 0<gap D q n :=
  mul_pos (radius_pos D q n) (Real.exp_pos _)
theorem gap_lt_radius (D : ℝ) (q n : ℕ) : gap D q n < radius D q n := by
  have hh : -((n+1:ℕ):ℝ)^2 < 0 := neg_lt_zero.mpr (by positivity)
  calc
    gap D q n < radius D q n * 1 := mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr hh) (radius_pos _ _ _)
    _ = _ := mul_one _
theorem generatorWidth_ge (A : Bool) (j : ℕ) : 1≤generatorWidth A j := by
  unfold generatorWidth
  split_ifs <;> norm_num

theorem generatorWidth_pair (A : Bool) (j : ℕ) :
    generatorWidth A (2*j)+generatorWidth A (2*j+1)=5/2 := by
  have e : Even (2*j) := ⟨j,by omega⟩
  have o : ¬Even (2*j+1) := by rintro ⟨k,h⟩; omega
  cases A <;> simp [generatorWidth,e,o] <;> norm_num

theorem row_width_sum (D:ℝ) (q n : ℕ) (A : Bool) (m : ℕ) :
    ∑ j∈Finset.range (2*m),roomWidth D q n A j =
      (m:ℝ)*(5/2)*radius D q n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)=(2*m+1)+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    unfold roomWidth
    rw [add_assoc,← mul_add,generatorWidth_pair]
    push_cast
    ring

theorem colX_succ (D : ℝ) (q n : ℕ) (A : Bool) (j : ℕ) :
    colX D q n A (j+1) = colX D q n A j+roomWidth D q n A j+gap D q n := by
  unfold colX
  rw [Finset.sum_range_succ]
  push_cast
  ring

theorem last_room_right_edge (D : ℝ) (q n : ℕ) (A : Bool) :
    colX D q n A (2*rows q n-1)+roomWidth D q n A (2*rows q n-1)
      = originX D q n+boxX D q n := by
  have h : 0<rows q n := by unfold rows; positivity
  have hx : 2*rows q n-1+1=2*rows q n := by omega
  have hsum := row_width_sum D q n A (rows q n)
  rw [← hx,Finset.sum_range_succ] at hsum
  unfold colX boxX
  rw [Nat.cast_sub (by omega : 1≤2*rows q n)]
  push_cast
  linarith

#print axioms last_room_right_edge
end EndoJordan

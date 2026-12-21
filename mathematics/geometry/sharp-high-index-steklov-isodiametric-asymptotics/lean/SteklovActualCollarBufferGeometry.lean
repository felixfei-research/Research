import SteklovActualRotatedGraph

/-!
Actual original-coordinate bounds for a normal shift below the physical
roof. These are what separate closed support buffers for adjacent
diameter windows and for the real opposite sides of the body.
-/
noncomputable section
open Set
namespace SharpSteklov

theorem actual_inward_roof_shift_horizontal
    (s x z : ℝ) (hz : 0 ≤ z) :
    let R := Real.sqrt (1+s^2)
    |(x+s*z/R)-x| ≤ z := by
  let R := Real.sqrt (1+s^2)
  change |(x+s*z/R)-x| ≤ z
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hBound : |s| ≤ R := by
    change |s| ≤ Real.sqrt (1+s^2)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have e : (x+s*z/R)-x=s*z/R := by ring
  rw [e,abs_div,abs_mul,abs_of_nonneg hz,abs_of_pos hR]
  exact (div_le_iff₀ hR).2 ((mul_le_mul_of_nonneg_right hBound hz).trans_eq (mul_comm R z))

theorem actual_inward_roof_shift_depth
    (K : DiameterAlignedBody) {l r s η x z : ℝ}
    (hx : x ∈ Icc l r) (hz : 0 ≤ z) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hS : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x<y → |collarSecant K.roof x y-s| ≤ η) :
    let R := Real.sqrt (1+s^2)
    let x1 := x+s*z/R
    let y1 := K.roof x-z/R
    x1 ∈ Icc l r →
    K.roof x1-y1 ≤ (3/2)*R*z := by
  let R := Real.sqrt (1+s^2)
  let x1 := x+s*z/R
  let y1 := K.roof x-z/R
  change x1 ∈ Icc l r → K.roof x1-y1 ≤ (3/2)*R*z
  intro hx1
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR2 : R^2=1+s^2 := Real.sq_sqrt (by positivity)
  have hdx : x1-x=s*z/R := by dsimp [x1]; ring
  have hSec : |K.roof x1-K.roof x-s*(x1-x)| ≤ η * |x1-x| := by
    by_cases h : x=x1
    · simp [h]
    · rcases lt_or_gt_of_ne h with h|h
      · have H := hS x hx x1 hx1 h
        have hY : 0<x1-x := sub_pos.mpr h
        have hEq : collarSecant K.roof x x1-s = (K.roof x1-K.roof x-s*(x1-x))/(x1-x) := by
          unfold collarSecant
          field_simp [hY.ne'] <;> ring
        rw [hEq,abs_div,abs_of_pos hY] at H
        rw [abs_of_pos hY]
        exact (div_le_iff₀ hY).mp H
      · have H := hS x1 hx1 x hx h
        have hY : 0<x-x1 := sub_pos.mpr h
        have hEq : collarSecant K.roof x1 x-s = (K.roof x-K.roof x1-s*(x-x1))/(x-x1) := by
          unfold collarSecant
          field_simp [hY.ne'] <;> ring
        rw [hEq,abs_div,abs_of_pos hY] at H
        have hNum : K.roof x1-K.roof x-s*(x1-x)=-(K.roof x-K.roof x1-s*(x-x1)) := by ring
        rw [hNum,abs_neg,abs_sub_comm x1 x,abs_of_pos hY]
        exact (div_le_iff₀ hY).mp H
  have hE : K.roof x1-K.roof x-s*(x1-x) ≤ |s| * η*z/R := by
    have he : |x1-x| = |s| * z/R := by rw [hdx,abs_div,abs_mul,abs_of_nonneg hz,abs_of_pos hR]
    rw [he] at hSec
    exact (le_abs_self _).trans (hSec.trans_eq (by ring))
  have hS' : |s| ≤ (1+s^2)/2 := by nlinarith only [sq_nonneg (|s|-1),sq_abs s]
  have hC : (1+s^2)+|s| * η ≤ (3/2)*(1+s^2) := by
    have H := mul_le_mul_of_nonneg_left hη' (abs_nonneg s)
    nlinarith only [H,hS']
  calc
    _ = (1+s^2)*z/R+(K.roof x1-K.roof x-s*(x1-x)) := by rw [hdx]; dsimp only [y1]; ring
    _ ≤ (1+s^2)*z/R+(|s| * η*z/R) := add_le_add_left hE _
    _ = ((1+s^2)+|s| * η)*z/R := by ring
    _ ≤ ((3/2)*(1+s^2))*z/R :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hz) hR.le
    _ = _ := by rw [← hR2]; field_simp [hR.ne'] <;> ring

#print axioms actual_inward_roof_shift_horizontal
#print axioms actual_inward_roof_shift_depth
end SharpSteklov

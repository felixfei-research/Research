import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
open Finset
namespace CHKClock

abbrev ConeNode (d : ℕ) := Fin d → ℕ

def height {d : ℕ} (v : ConeNode d) : ℕ := ∑ i,v i

noncomputable def displacementSq {d : ℕ} (v w : ConeNode d) : ℝ :=
  (((height v : ℝ)-(height w : ℝ))^2+∑ i,(v i-w i : ℝ)^2)/2

def cellNode {d : ℕ} (l : ℕ) (v : ConeNode d) : Prop := height v≤l
instance {d : ℕ} (l : ℕ) (v : ConeNode d) : Decidable (cellNode l v) := inferInstanceAs (Decidable (height v≤l))

noncomputable def radialSq {d : ℕ} (v : ConeNode d) : ℝ := displacementSq v 0

theorem radial_formula {d : ℕ} (v : ConeNode d) :
    radialSq v = ((height v:ℝ)^2+∑ i,(v i:ℝ)^2)/2 := by
  simp [radialSq,displacementSq,height]

theorem height_sq_le_radius {d : ℕ} (v : ConeNode d) :
    (height v:ℝ)^2≤2*radialSq v := by
  rw [radial_formula]
  have h : 0≤∑ i : Fin d,(v i:ℝ)^2 := Finset.sum_nonneg (by intros; positivity)
  linarith

theorem collar_inside_cell {d : ℕ} (v : ConeNode d) {l : ℕ} {R : ℝ}
    (hR : 0≤R) (hl : Real.sqrt 2 * R≤l) (hv : radialSq v ≤ R^2) :
    cellNode l v := by
  unfold cellNode
  have h₂ : (height v:ℝ)^2≤(Real.sqrt 2 * R)^2 := by
    calc
      _ ≤ 2*radialSq v := height_sq_le_radius v
      _ ≤ 2*R^2 := by linarith
      _ = _ := by rw [mul_pow,Real.sq_sqrt (by norm_num)]
  have h₀ : 0≤Real.sqrt 2*R := by positivity
  have h₁ : 0≤(height v:ℝ) := by positivity
  exact_mod_cast (le_of_sq_le_sq h₂ h₀).trans hl

theorem unit_edge_height_difference {d : ℕ} (v w : ConeNode d)
    (h : displacementSq v w=1) : (height w : ℝ) ≤ (height v:ℝ)+1 := by
  unfold displacementSq at h
  have hs : 0≤∑ i:Fin d,(v i-w i : ℝ)^2 := Finset.sum_nonneg (by intros; positivity)
  have hi : ((height w:ℤ)-(height v:ℤ)≤1) := by
    by_contra ha
    have hh : (2:ℤ)≤(height w:ℤ)-(height v:ℤ) := by omega
    have hr : (2:ℝ)≤(height w:ℝ)-(height v:ℝ) := by exact_mod_cast hh
    nlinarith [mul_nonneg (show 0≤(height w:ℝ)-(height v:ℝ) - 2 by linarith)
      (show 0≤(height w:ℝ)-(height v:ℝ) + 2 by linarith)]
  exact_mod_cast (by simpa only [add_comm] using sub_le_iff_le_add.mp hi : (height w:ℤ)≤(height v:ℤ)+1)

end CHKClock

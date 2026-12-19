import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

open Finset
namespace MakWindow
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def stepNumerator (c : V → V → ℝ) (D : ℝ) (x y : V) : ℝ :=
  c x y + if x=y then D - ∑ z, c x z else 0

theorem step_rows (c : V → V → ℝ) (D : ℝ) (x : V) :
    ∑ y, stepNumerator c D x y = D := by
  classical
  simp [stepNumerator, sum_add_distrib]

theorem step_symm (c : V → V → ℝ) (D : ℝ) (hs : ∀ x y, c x y = c y x) (x y : V) :
    stepNumerator c D x y = stepNumerator c D y x := by
  by_cases h : x=y
  · subst y
    rfl
  · simp [stepNumerator,h,Ne.symm h,hs x y]

theorem weighted_schur_sq (w : V → V → ℝ) (D : ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j = D)
    (hc : ∀ j, ∑ i, w i j = D) (f : V → ℝ) :
    ∑ i, (∑ j, w i j * f j)^2 ≤ D^2 * ∑ j, (f j)^2 := by
  calc
    _ ≤ ∑ i, D * (∑ j, w i j * (f j)^2) := by
      apply sum_le_sum
      intro i _
      rw [← hr i]
      apply sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (r := fun j => w i j * f j) (f := w i) (g := fun j => w i j * (f j)^2)
      · exact fun j _ => hw i j
      · exact fun j _ => mul_nonneg (hw i j) (sq_nonneg _)
      · intro j _
        ring
    _ = _ := by
      simp_rw [← mul_sum]
      rw [sum_comm]
      simp_rw [← sum_mul, hc, ← mul_sum]
      ring

/-- Physical polynomial iteration for the Laplacian of symmetric conductances:
a single step is ( (DI-L)/(D+\varepsilon) ), hence operator contraction
factor ( D/(D+\varepsilon) ), not a coefficientwise bound. -/
theorem conductance_step_squared (c : V → V → ℝ) (D ε : ℝ)
    (hε : 0 < D+ε) (hn : ∀ x y, 0 ≤ c x y)
    (hD : ∀ x, (∑ z, c x z) ≤ D) (hs : ∀ x y, c x y = c y x)
    (f : V → ℝ) :
    ∑ i, (∑ j, stepNumerator c D i j / (D+ε) * f j)^2 ≤
      (D/(D+ε))^2 * ∑ j, (f j)^2 := by
  apply weighted_schur_sq
  · intro i j
    apply div_nonneg _ hε.le
    apply add_nonneg (hn i j)
    split_ifs
    · exact sub_nonneg.mpr (hD i)
    · exact le_rfl
  · intro i
    rw [← sum_div, step_rows]
  · intro j
    simp_rw [step_symm c D hs _ j]
    rw [← sum_div, step_rows]
end MakWindow

import XYCoshCost
import Mathlib.Algebra.Order.Chebyshev
open Finset
noncomputable section
namespace MarginalXY

theorem separated_pair_cosh_bound (ε : ℝ) (hε : 0 ≤ ε) (m j d : ℕ) (g : ℕ → ℝ)
    (hg0 : ∀ i, 0 ≤ g i) (hg1 : ∀ i, g i ≤ 1) (r s : ℝ)
    (hr : (2:ℝ)^j ≤ r) (hr' : r ≤ (2:ℝ)^(j+1))
    (hs : (2:ℝ)^(j+d) ≤ s) (hs' : s ≤ (2:ℝ)^(j+d+1)) :
    Real.cosh (radialShift ε m g r-radialShift ε m g s)-1 ≤
      ε^2 * Real.exp (ε*((d:ℝ)+1)) * ((d:ℝ)+1) *
        ∑ i ∈ Icc j (j+d), XYShell.profile m g i := by
  classical
  let U := (range m).filter (fun i => j ≤ i ∧ i ≤ j+d)
  let z := radialShift ε m g r-radialShift ε m g s
  have hsub : U ⊆ Icc j (j+d) := fun i hi => mem_Icc.mpr (mem_filter.mp hi).2
  have hcard : (U.card:ℝ) ≤ (d:ℝ)+1 := by
    have hh := card_le_card hsub
    rw [Nat.card_Icc,show j+d+1-j=d+1 by omega] at hh
    exact_mod_cast hh
  have hh := radial_shift_band ε hε m j (j+d) g hg0 r s hr hr' hs hs' (by omega)
  change |z| ≤ ε * ∑ i ∈ U, _ at hh
  have hlin : |z| ≤ ε*(∑ i ∈ U, g i) := hh.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => mul_le_of_le_one_right (hg0 i) (min_le_left _ _)) hε)
  have hcap : |z| ≤ ε*((d:ℝ)+1) := hlin.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum (fun i _ => hg1 i)).trans (by simpa using hcard)) hε)
  have hq : |z|^2 ≤ ε^2 * ((d:ℝ)+1) * ∑ i ∈ Icc j (j+d), XYShell.profile m g i := by
    have hsq : (∑ i ∈ U, g i)^2 ≤ (U.card:ℝ)*∑ i ∈ U, (g i)^2 := sq_sum_le_card_mul_sum_sq
    have hp : ∀ i ∈ U, (g i)^2 = XYShell.profile m g i := by
      intro i hi
      rw [XYShell.profile, if_pos (mem_range.mp (mem_filter.mp hi).1)]
    have hsums : ∑ i ∈ U, (g i)^2 ≤ ∑ i ∈ Icc j (j+d), XYShell.profile m g i := by
      rw [sum_congr rfl hp]
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro i _ _
      unfold XYShell.profile
      split <;> positivity
    calc
      _ ≤ (ε*(∑ i ∈ U, g i))^2 := pow_le_pow_left₀ (abs_nonneg _) hlin _
      _ = ε^2 * (∑ i ∈ U,g i)^2 := by ring
      _ ≤ ε^2 * ((U.card:ℝ)*∑ i ∈ U,(g i)^2) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hcard hsums (by positivity) (by positivity)) (sq_nonneg _)
  change Real.cosh z-1 ≤ _
  calc
    _ ≤ z^2 * Real.exp |z| := cosh_excess_quadratic z
    _ ≤ (ε^2 * ((d:ℝ)+1) * ∑ i ∈ Icc j (j+d), XYShell.profile m g i) *
        Real.exp (ε*((d:ℝ)+1)) := by
      exact mul_le_mul (by simpa only [sq_abs] using hq) (Real.exp_le_exp.mpr hcap)
        (Real.exp_pos _).le (by
          apply mul_nonneg (by positivity)
          apply sum_nonneg
          intro i _
          unfold XYShell.profile
          split <;> positivity)
    _ = _ := by ring

#print axioms separated_pair_cosh_bound
end MarginalXY

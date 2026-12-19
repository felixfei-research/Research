import HardyBallOverlap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Set MeasureTheory
namespace HardyShortTime

/-- The three exact radial integrals for an r⁻⁴ tail in dimension d. -/
theorem radial_tail_integral_three {R : ℝ} (hR : 2 ≤ R) :
    (∫ r : ℝ in (1:ℝ)..(2*R), r ^ (-2:ℝ)) ≤ 1 := by
  have hb : 0 < 2*R := by linarith
  have hu : (0:ℝ) ∉ uIcc (1:ℝ) (2*R) := by rw [uIcc_of_le (by linarith : (1:ℝ) ≤ 2*R)]; simp
  rw [integral_rpow (Or.inr ⟨by norm_num, hu⟩)]
  norm_num [Real.rpow_neg hb.le, Real.rpow_one]
  have h : 0 ≤ R⁻¹ * (1/2 : ℝ) := by positivity
  linarith

theorem radial_tail_integral_four {R : ℝ} (hR : 2 ≤ R) :
    (∫ r : ℝ in (1:ℝ)..(2*R), r ^ (-1:ℝ)) ≤ 2*Real.log R := by
  have hr : 0 < R := by linarith
  have hr2 : 0 < 2*R := by positivity
  simp_rw [Real.rpow_neg_one]
  rw [integral_inv_of_pos (by norm_num) hr2,div_one,Real.log_mul (by norm_num) hr.ne']
  linarith [Real.log_le_log (by norm_num : 0 < (2:ℝ)) hR]

theorem radial_tail_integral_higher {R : ℝ} (hR : 2 ≤ R) {d : ℕ} (hd : 5 ≤ d) :
    (∫ r : ℝ in (1:ℝ)..(2*R), r ^ ((d:ℝ)-5)) ≤ (2*R)^((d:ℝ)-4) := by
  have hd' : (5:ℝ) ≤ d := by exact_mod_cast hd
  have hr : 0 < 2*R := by linarith
  have hp : 1 ≤ (d:ℝ)-4 := by linarith
  rw [integral_rpow (Or.inl (by linarith : -1 < (d:ℝ)-5))]
  rw [show (d:ℝ)-5+1 = (d:ℝ)-4 by ring,Real.one_rpow]
  have hn : 0 ≤ (2*R)^((d:ℝ)-4) := Real.rpow_nonneg hr.le _
  exact (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by linarith)).trans
    (div_le_self hn hp)
end HardyShortTime

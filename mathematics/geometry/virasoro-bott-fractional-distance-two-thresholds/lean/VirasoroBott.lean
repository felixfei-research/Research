import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open MeasureTheory
open scoped Interval
namespace VirasoroBott
noncomputable def density (δ z : ℝ) := (δ*Real.cos z/(1-δ*Real.sin z))^2
theorem denom_bounds (δ z : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) :
    0 < 1-δ*Real.sin z ∧ 1-δ*Real.sin z ≤ 3/2 := by
  constructor
  · linarith [mul_le_mul_of_nonneg_left (Real.sin_le_one z) hδ]
  · linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_sin z) hδ]
theorem density_cont (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) :
    Continuous (density δ) := by
  unfold density
  apply Continuous.pow (Continuous.div (by fun_prop) (by fun_prop) _)
  exact fun z => (denom_bounds δ z hδ hδ').1.ne'
theorem loop_increment_lower (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) :
    Real.pi^2/27*(n:ℝ)*δ^2 ≤
      ‖-Real.pi*(n:ℝ)*(∫ z in (0:ℝ)..2*Real.pi, density δ z)‖ := by
  have hp := Real.pi_pos
  have hp0 : 0 ≤ Real.pi/3 := by positivity
  have hp1 : Real.pi/3 ≤ 2*Real.pi := by linarith
  have hcont := density_cont δ hδ hδ'
  have hlow : ∀ z ∈ Set.Icc (0:ℝ) (Real.pi/3), (δ/3)^2 ≤ density δ z := by
    intro z hz
    have hc : 1/2 ≤ Real.cos z := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hz.1 (by linarith) hz.2
    have ⟨hd,hd'⟩ := denom_bounds δ z hδ hδ'
    have hh : δ/3 ≤ δ*Real.cos z/(1-δ*Real.sin z) := by
      apply (le_div_iff₀ hd).2
      calc
        _ ≤ δ/3*(3/2) := mul_le_mul_of_nonneg_left hd' (by positivity)
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hc hδ]
    exact pow_le_pow_left₀ (by positivity) hh 2
  have hI := intervalIntegral.integral_mono_on (μ := volume) hp0
    (continuous_const.intervalIntegrable 0 _) (hcont.intervalIntegrable 0 _) hlow
  have htail : 0 ≤ ∫ z in Real.pi/3..2*Real.pi, density δ z :=
    intervalIntegral.integral_nonneg hp1 (fun z _ => sq_nonneg _)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (Real.pi/3))
    (hcont.intervalIntegrable (μ := volume) (Real.pi/3) (2*Real.pi))
  have hI' : Real.pi/3*(δ/3)^2 ≤ ∫ z in (0:ℝ)..2*Real.pi, density δ z := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hI
    linarith
  rw [Real.norm_eq_abs, neg_mul, neg_mul, abs_neg, abs_of_nonneg (by
    exact mul_nonneg (by positivity) (le_trans (by positivity) hI'))]
  calc
    _ = Real.pi*(n:ℝ)*(Real.pi/3*(δ/3)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hI' (by positivity)
end VirasoroBott
#print axioms VirasoroBott.loop_increment_lower

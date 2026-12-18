import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic
open Set MeasureTheory
open scoped ENNReal NNReal
namespace ZwartStationary
variable {Ω : Type*} [MeasurableSpace Ω]

theorem real_exp_markov (μ : Measure Ω) (D S : Ω → ℝ)
    (hS : Measurable S) {s m A : ℝ} (hs : 0 < s)
    (hD : ∀ x, m < D x → m < S x)
    (hA : (∫⁻ x, ENNReal.ofReal (Real.exp (s * S x)) ∂μ) ≤ ENNReal.ofReal A) :
    μ {x | m < D x} ≤ ENNReal.ofReal (A / Real.exp (s * m)) := by
  have hsM : Measurable (fun x => ENNReal.ofReal (Real.exp (s*S x))) :=
    (Real.continuous_exp.measurable.comp (hS.const_mul s)).ennreal_ofReal
  have hcut : {x | m < D x} ⊆ {x | ENNReal.ofReal (Real.exp (s*m)) ≤
      ENNReal.ofReal (Real.exp (s*S x))} := by
    intro x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hD x hx).le hs.le))
  have hM := mul_meas_ge_le_lintegral₀ (μ := μ) hsM.aemeasurable
    (ENNReal.ofReal (Real.exp (s*m)))
  rw [mul_comm] at hM
  have hmon : μ {x | m < D x} * ENNReal.ofReal (Real.exp (s*m)) ≤ ENNReal.ofReal A :=
    (mul_le_mul_right' (measure_mono hcut) _).trans (hM.trans hA)
  exact ((ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
    (Or.inl ENNReal.ofReal_ne_top)).2 hmon).trans
    (by rw [ENNReal.ofReal_div_of_pos (Real.exp_pos _)])
end ZwartStationary

namespace ZwartStationary
variable {Ω : Type*} [MeasurableSpace Ω]
open Set MeasureTheory
open scoped ENNReal NNReal

theorem log_threeHalves_lower : (1:ℝ)/3 ≤ Real.log (3/2) := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2/3 by norm_num)
  have he : (2/3:ℝ) = (3/2)⁻¹ := by norm_num
  rw [he, Real.log_inv] at h
  linarith

theorem binomial_mgf_bound (M : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (1+p/2)^M ≤ Real.exp ((M:ℝ)*p/2) := by
  calc
    _ ≤ Real.exp (p/2)^M := pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (p/2)) M
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem stationary_capped_count_chernoff (ν : Measure Ω) (C : Ω → ℝ)
    (hC : Measurable C) (M : ℕ) {p z : ℝ} (hp : 0 ≤ p)
    (hmgf : (∫⁻ x, ENNReal.ofReal (Real.exp (Real.log (3/2) * C x)) ∂ν) ≤
      ENNReal.ofReal ((1+p/2)^M)) :
    ν {x | 2*(M:ℝ)*p+z < C x} ≤ ENNReal.ofReal (Real.exp (-(Real.log (3/2))*z)) := by
  let s : ℝ := Real.log (3/2)
  have hs : 0 < s := by dsimp [s]; linarith [log_threeHalves_lower]
  have hS : 1/2 ≤ 2*s := by dsimp [s]; linarith [log_threeHalves_lower]
  have hpM : 0 ≤ (M:ℝ)*p := by positivity
  have hn : (M:ℝ)*p/2 ≤ 2*s*((M:ℝ)*p) := by
    nlinarith only [mul_le_mul_of_nonneg_right hS hpM]
  refine (real_exp_markov ν C C hC hs (fun _ h => h) hmgf).trans
    (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ Real.exp ((M:ℝ)*p/2)/Real.exp (s*(2*(M:ℝ)*p+z)) :=
      div_le_div_of_nonneg_right (binomial_mgf_bound M hp) (Real.exp_pos _).le
    _ = Real.exp ((M:ℝ)*p/2 - s*(2*(M:ℝ)*p+z)) := (Real.exp_sub _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hn])
end ZwartStationary

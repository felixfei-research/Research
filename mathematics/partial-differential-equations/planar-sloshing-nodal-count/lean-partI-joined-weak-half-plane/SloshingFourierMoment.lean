import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

open MeasureTheory
open scoped ComplexConjugate
namespace SloshingNeumann

noncomputable def phase (ξ t : ℝ) : ℂ := Complex.exp ((-ξ*t : ℝ) * Complex.I)
noncomputable def transform (g : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ t, phase ξ t * g t

theorem transform_measurable (g : ℝ → ℂ) (hg : Measurable g) :
    Measurable (transform g) := by
  have hP : Continuous (fun z : ℝ × ℝ => phase z.1 z.2) := by
    unfold phase
    fun_prop
  have hm := hP.measurable.mul (hg.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem norm_phase (ξ t : ℝ) : ‖phase ξ t‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem phase_sub_one_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ t : ℝ) :
    ‖phase ξ t - 1‖ ≤ 2 * |ξ|^δ * |t|^δ := by
  have hn : ‖((-ξ*t : ℝ) : ℂ) * Complex.I‖ = |ξ*t| := by
    simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hk : 2 * |ξ*t| ^ δ = 2 * |ξ| ^ δ * |t| ^ δ := by
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    ring
  rw [← hk]
  by_cases hz : ξ*t = 0
  · have hf : -ξ*t = 0 := by rw [neg_mul, hz, neg_zero]
    simp [phase, hf]; positivity
  · have hpos : 0 < |ξ*t| := abs_pos.mpr hz
    by_cases hh : |ξ*t| ≤ 1
    · calc
        _ ≤ 2 * |ξ*t| := by
          rw [← hn]
          exact Complex.norm_exp_sub_one_le (by rwa [hn])
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hh hδ1)
          (by norm_num)
    · have hg : (1:ℝ) ≤ |ξ*t| := le_of_not_ge hh
      have hk1 : (1:ℝ) ≤ |ξ*t|^δ := by
        simpa using Real.rpow_le_rpow zero_le_one hg hδ.le
      calc
        _ ≤ ‖phase ξ t‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
        _ = 2 := by simp [norm_phase]; norm_num
        _ ≤ _ := by linarith

theorem transform_zero_mean_moment_bound (g : ℝ → ℂ) (hg : Integrable g)
    (h0 : (∫ t, g t) = 0) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : Integrable (fun t => |t|^δ * ‖g t‖)) (ξ : ℝ) :
    ‖transform g ξ‖ ≤ (2 * ∫ t, |t|^δ * ‖g t‖) * |ξ|^δ := by
  have hphase : Continuous (phase ξ) := by unfold phase; fun_prop
  have hp : Integrable (fun t => phase ξ t * g t) := by
    apply hg.norm.mono' (hphase.measurable.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun t => by simp [norm_mul, norm_phase]
  have hf := hp.sub hg
  let F := fun t => (phase ξ t - 1) * g t
  have hF : Integrable F := hf.congr (Filter.Eventually.of_forall fun t => by simp [F,sub_mul])
  have he : (∫ t, F t) = transform g ξ := by
    simp only [F, sub_mul, one_mul, integral_sub hp hg, h0, sub_zero, transform]
  rw [← he]
  calc
    _ ≤ ∫ t, ‖F t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (2*|ξ|^δ)*(|t|^δ*‖g t‖) := by
      apply integral_mono hF.norm (hm.const_mul _)
      intro t
      dsimp only

      rw [show ‖F t‖ = ‖phase ξ t - 1‖ * ‖g t‖ by simp [F,norm_mul], ←mul_assoc]
      exact mul_le_mul_of_nonneg_right (phase_sub_one_le hδ hδ1 _ _) (norm_nonneg _)
    _ = _ := by rw [integral_const_mul]; ring

end SloshingNeumann

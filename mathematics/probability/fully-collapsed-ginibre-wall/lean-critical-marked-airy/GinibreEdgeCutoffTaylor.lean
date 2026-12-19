import GinibreEdgeCriticalPosition
import Mathlib.Analysis.Calculus.MeanValue

open NormedSpace MeasureTheory Filter Set
open scoped ENNReal Topology Real SchwartzMap ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1700000

/-- Real compact negative-band cutoffs with explicit finite bounds. The slope
estimate is a usual smooth-cutoff input, not an estimate on oscillator states. -/
structure EdgeSmoothCutoff where
  funF : ℝ → ℝ
  slope : ℝ → ℝ
  valueBound : ℝ
  slopeBound : ℝ
  lipBound : ℝ
  energyBound : ℝ
  valueBound_pos : 0 < valueBound
  slopeBound_pos : 0 < slopeBound
  lipBound_pos : 0 < lipBound
  energyBound_pos : 0 < energyBound
  value_nonnegative_zero : ∀ x, 0 ≤ x → funF x = 0
  slope_nonnegative_zero : ∀ x, 0 ≤ x → slope x = 0
  value_bound : ∀ x, |funF x| ≤ valueBound
  slope_bound : ∀ x, |slope x| ≤ slopeBound
  energy_bound : ∀ x, |x * funF x| ≤ energyBound
  differentiates : ∀ x, HasDerivAt funF (slope x) x
  slope_lipschitz : ∀ x y, |slope y-slope x| ≤ lipBound*|y-x|

lemma EdgeSmoothCutoff.quadratic_remainder (F : EdgeSmoothCutoff) (x y : ℝ) :
    |F.funF y-F.funF x - F.slope x*(y-x)| ≤ F.lipBound*|y-x|^2 := by
  let G := fun t : ℝ => F.funF t - F.slope x * (t-x)
  have hD (t : ℝ) : HasDerivAt G (F.slope t-F.slope x) t := by
    unfold G
    convert (F.differentiates t).sub (((hasDerivAt_id t).sub_const x).const_mul (F.slope x)) using 1 <;> simp
  have hdist (t : ℝ) (ht : t ∈ Set.uIcc x y) : |t-x| ≤ |y-x| := by
    by_cases hxy : x ≤ y
    · rw [Set.uIcc_of_le hxy] at ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1),abs_of_nonneg (sub_nonneg.mpr hxy)]
      linarith [ht.2]
    · have hyx := le_of_not_ge hxy
      rw [Set.uIcc_of_ge hyx] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2),abs_of_nonpos (sub_nonpos.mpr hyx)]
      linarith [ht.1]
  have hM (t : ℝ) (ht : t ∈ Set.uIcc x y) : ‖F.slope t-F.slope x‖ ≤ F.lipBound*|y-x| := by
    rw [Real.norm_eq_abs]
    exact (F.slope_lipschitz x t).trans (mul_le_mul_of_nonneg_left (hdist t ht) F.lipBound_pos.le)
  have h := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hD t).hasDerivWithinAt) hM Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  unfold G at h
  simp only [sub_self,mul_zero,sub_zero] at h
  convert h using 1 <;> ring_nf

#print axioms EdgeSmoothCutoff.quadratic_remainder
end
end GinibreWall

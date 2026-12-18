import GinibreBulkFourierPairing
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Finset
open scoped FourierTransform Topology Real

namespace GinibreWall

theorem bulk_fourier_vanish_of_moments (h : ℝ → ℂ)
    (hi : ∀ k : ℕ, Integrable (fun x : ℝ => h x * (x : ℂ)^k))
    (hm : ∀ k : ℕ, ∫ x : ℝ, h x * (x : ℂ)^k = 0)
    (he : ∀ r ≥ (0 : ℝ), Integrable (fun x : ℝ => ‖h x‖ * Real.exp (r * |x|))) :
    𝓕 h = 0 := by
  funext p
  rw [Pi.zero_apply, Real.fourierIntegral_real_eq_integral_exp_smul]
  let z : ℂ := (↑(-2 * π * p : ℝ)) * Complex.I
  let F : ℕ → ℝ → ℂ := fun n x =>
    ∑ k ∈ range n, (z^k / (k.factorial : ℂ)) * (h x * (x : ℂ)^k)
  have hFi (k : ℕ) : Integrable (fun x : ℝ =>
      (z^k / (k.factorial : ℂ)) * (h x * (x : ℂ)^k)) := (hi k).const_mul _
  have hf0 (n : ℕ) : ∫ x, F n x = 0 := by
    unfold F
    rw [integral_finset_sum _ (fun k _ => hFi k)]
    simp_rw [integral_const_mul, hm, mul_zero, sum_const_zero]
  have hD : Tendsto (fun n => ∫ x, F n x) atTop
      (𝓝 (∫ x : ℝ, Complex.exp (↑(-2 * π * x * p) * Complex.I) • h x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖h x‖ * Real.exp (‖z‖ * |x|))
    · intro n
      exact (integrable_finset_sum _ (fun k _ => hFi k)).aestronglyMeasurable
    · exact he ‖z‖ (norm_nonneg _)
    · intro n
      filter_upwards [] with x
      have h1 : F n x = h x * ∑ k ∈ range n, ((z * (x : ℂ)) ^ k) / (k.factorial : ℂ) := by
        unfold F
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        rw [mul_pow]
        ring
      rw [h1, norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_div, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      have hh := NormedSpace.expSeries_div_hasSum_exp ℝ (‖z‖ * |x|)
      rw [Real.exp_eq_exp_ℝ] 
      rw [← hh.tsum_eq]
      exact hh.summable.sum_le_tsum _ (fun k _ => by positivity)
    · filter_upwards [] with x
      have hl := (NormedSpace.expSeries_div_hasSum_exp ℂ (z * (x : ℂ))).tendsto_sum_nat
      have hz : z * (x : ℂ) = ↑(-2 * π * x * p) * Complex.I := by
        dsimp [z]
        push_cast
        ring
      rw [← hz, Complex.exp_eq_exp_ℂ]
      have hc : Tendsto (fun _ : ℕ => h x) atTop (𝓝 (h x)) := tendsto_const_nhds
      convert hc.mul hl using 1
      · funext n
        unfold F
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        rw [mul_pow]
        ring
      · rw [smul_eq_mul, mul_comm]
  simp_rw [hf0] at hD
  exact tendsto_nhds_unique hD tendsto_const_nhds

#print axioms bulk_fourier_vanish_of_moments

end GinibreWall

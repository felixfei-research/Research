import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
Final exponent identification interface for the original ordinary fBM
unit-wall probability, with Molchan's original logarithmic limit as
the named external analytic input. It does not supply a spectral
prefactor or treat an unknown proof as a coverage result.
-/

noncomputable section
set_option maxHeartbeats 750000
open Filter Set
open scoped Topology

namespace PositiveHurstFBM

theorem original_logSlope_of_positive_power_limit {p : ℝ → ℝ} {θ c : ℝ}
    (hc : 0 < c)
    (hScale : Tendsto (fun t : ℝ ↦ p t * t^θ) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ ↦ Real.log (p t) / Real.log t) atTop (𝓝 (-θ)) := by
  have hLog : Tendsto (fun t : ℝ ↦ Real.log (p t * t^θ)) atTop (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hScale
  have hRatio : Tendsto (fun t : ℝ ↦ Real.log (p t*t^θ) / Real.log t) atTop (𝓝 (0 : ℝ)) :=
    hLog.div_atTop Real.tendsto_log_atTop
  have hTheta : Tendsto (fun _ : ℝ ↦ θ) atTop (𝓝 θ) := tendsto_const_nhds
  have hAlt : Tendsto (fun t : ℝ ↦ Real.log (p t*t^θ) / Real.log t - θ) atTop (𝓝 (-θ)) := by
    simpa only [zero_sub] using hRatio.sub hTheta
  have hPos : ∀ᶠ t : ℝ in atTop, 0 < p t*t^θ := hScale.eventually (lt_mem_nhds hc)
  have hEq : (fun t : ℝ ↦ Real.log (p t)/Real.log t) =ᶠ[atTop]
      (fun t : ℝ ↦ Real.log (p t*t^θ)/Real.log t-θ) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),hPos] with t ht hPt
    have ht₀ : 0 < t := zero_lt_one.trans ht
    have hPow : 0 < t^θ := Real.rpow_pos_of_pos ht₀ _
    have hp : 0 < p t := pos_of_mul_pos_left hPt hPow.le
    have htLog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
    rw [Real.log_mul hp.ne' hPow.ne', Real.log_rpow ht₀]
    field_simp [htLog] <;> ring
  exact (tendsto_congr' hEq).2 hAlt

theorem originalSharp_exponent_identification {p : ℝ → ℝ} {H θ c : ℝ}
    (hc : 0 < c)
    (hScale : Tendsto (fun t : ℝ ↦ p t * t^θ) atTop (𝓝 c))
    (molchan : Tendsto (fun t : ℝ ↦ Real.log (p t)/Real.log t) atTop (𝓝 (-(1-H)))) :
    θ = 1-H := by
  have h := tendsto_nhds_unique (original_logSlope_of_positive_power_limit hc hScale) molchan
  linarith

theorem original_early_mass_pos_of_negative_log_slope {p : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hNonneg : ∀ t ≥ 1, 0 ≤ p t)
    (hMonotone : ∀ t ≥ 1, p t ≤ p 1)
    (molchan : Tendsto (fun t : ℝ ↦ Real.log (p t)/Real.log t) atTop (𝓝 (-a))) :
    0 < p 1 := by
  have hNeg : ∀ᶠ t : ℝ in atTop, Real.log (p t)/Real.log t < 0 :=
    molchan.eventually (gt_mem_nhds (neg_lt_zero.mpr ha))
  obtain ⟨t,ht,hNt⟩ := ((eventually_ge_atTop (1 : ℝ)).and hNeg).exists
  have hp : 0 < p t := by
    apply lt_of_le_of_ne (hNonneg t ht)
    intro he
    rw [← he,Real.log_zero,zero_div] at hNt
    exact lt_irrefl _ hNt
  exact hp.trans_le (hMonotone t ht)

#print axioms originalSharp_exponent_identification
#print axioms original_early_mass_pos_of_negative_log_slope

end PositiveHurstFBM

import MuellerTrial
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace MuellerPair

theorem mollifier_truncated_source_dominance {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (ν : Measure E) (V : E→ℝ≥0∞) (W ϕ : E→ℝ) (x : E) (δ L : ℝ)
    (hδ : 0≤δ) (hL : 0≤L) (hW : ∀ z,0≤W z) (hWv : ∀ z,ENNReal.ofReal (W z)≤V z)
    (hLip : ∀ z, |W x-W z|≤L*‖x-z‖) (hϕ : ∀ z,0≤ϕ z)
    (hSupp : ∀ z, δ<‖z‖→ϕ z=0) :
    ENNReal.ofReal (W x-L*δ)*(∫⁻ z, ENNReal.ofReal (ϕ (x-z)) ∂ν) ≤
      ∫⁻ z, ENNReal.ofReal (ϕ (x-z))*V z ∂ν := by
  rw [←lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro z
  change ENNReal.ofReal (W x-L*δ)*ENNReal.ofReal (ϕ (x-z)) ≤ ENNReal.ofReal (ϕ (x-z))*V z
  rw [mul_comm (ENNReal.ofReal (W x-L*δ))]
  by_cases hz : δ<‖x-z‖
  · simp [hSupp _ hz]
  · have hs : ‖x-z‖≤δ := le_of_not_gt hz
    have hh : W x - W z ≤ L*δ :=
      (le_abs_self _).trans ((hLip z).trans (mul_le_mul_of_nonneg_left hs hL))
    exact mul_le_mul_left' ((ENNReal.ofReal_le_ofReal (by linarith)).trans (hWv z)) _

end MuellerPair

import GinibreBulkProjection

open MeasureTheory Filter Set
open scoped Real ENNReal Topology InnerProductSpace

namespace GinibreWall

noncomputable def bulkBandThreshold (e : ℝ) : ℝ := (1+e)⁻¹

lemma bulk_inv_threshold_iff (e a : ℝ) (he : 0 < e) (ha : 0 ≤ a) :
    bulkBandThreshold e < (1+a)⁻¹ ↔ a < e := by
  unfold bulkBandThreshold
  rw [inv_lt_inv₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

theorem bulk_actual_first_n_projection (n : ℕ) (y₀ : ℝ) (f : BulkL2) (j : ℕ) :
    bulkBN n y₀ (bulkPN n y₀ (bulkBandThreshold 2) f) j =
      if j < n+1 then bulkBN n y₀ f j else 0 := by
  change (bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀).repr
    (bulkDefFiniteCutoff (bulkN n) (bulkN_pos n) y₀ (bulkBandThreshold 2) f) j = _
  rw [bulkDefFiniteCutoff_coeff, bulkThresholdFn]
  have hn : 0 < bulkN n := bulkN_pos n
  have hLam : 0 ≤ bulkOscEigen (bulkN n) j := by unfold bulkOscEigen; positivity
  have hiff : bulkBandThreshold 2 < bulkFinR (bulkN n) j ↔ j < n + 1 := by
    rw [bulkFinR, bulk_inv_threshold_iff _ _ (by norm_num) hLam]
    unfold bulkOscEigen
    rw [div_lt_iff₀ hn]
    unfold bulkN
    constructor
    · intro h
      by_contra ha
      have hh : (n:ℝ)+1 ≤ j := by exact_mod_cast not_lt.mp ha
      linarith
    · intro h
      have hh : (j:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ h
      linarith
  by_cases hj : j < n+1
  · simp [hj,hiff.mpr hj,bulkBN]
  · simp [hj,mt hiff.mp hj,bulkBN]

theorem bulk_actual_fourier_band (y₀ e : ℝ) (he : 0 < e) (hy : y₀^2 < e) (f : BulkL2) :
    bulkFourierL2Unitary (bulkDefLimitCutoff y₀ (bulkBandThreshold e) f) =ᵐ[volume]
      fun p => (Ioo (-(Real.sqrt (e-y₀^2) / (2*π))) (Real.sqrt (e-y₀^2) / (2*π))).indicator
        (fun p => bulkFourierL2Unitary f p) p := by
  filter_upwards [bulkDefLimitCutoff_ae y₀ (bulkBandThreshold e) f] with p hp
  rw [hp, bulkThresholdFn]
  have ha : 0 ≤ bulkEnergy y₀ p := by unfold bulkEnergy; positivity
  have hiff : bulkBandThreshold e < bulkLimR y₀ p ↔
      p ∈ Ioo (-(Real.sqrt (e-y₀^2) / (2*π))) (Real.sqrt (e-y₀^2) / (2*π)) := by
    rw [bulkLimR, bulk_inv_threshold_iff _ _ he ha]
    let b := Real.sqrt (e-y₀^2)
    have hb : 0 < b := Real.sqrt_pos.2 (by linarith)
    have hb2 : b^2 = e-y₀^2 := Real.sq_sqrt (by linarith)
    have hπ : 0 < 2*π := by positivity
    have hh : (2*π*p)^2 < b^2 ↔ -b < 2*π*p ∧ 2*π*p < b := by
      rw [sq_lt_sq, abs_of_nonneg hb.le, abs_lt]
    change ((2*π*p)^2 + y₀^2 < e) ↔ - (b / (2*π)) < p ∧ p < b / (2*π)
    rw [← neg_div, div_lt_iff₀ hπ, lt_div_iff₀ hπ, mul_comm p]
    rw [← hh, hb2]
    constructor <;> intro h <;> linarith
  by_cases h : bulkBandThreshold e < bulkLimR y₀ p
  · simp [h,hiff.1 h]
  · have hh : p ∉ Ioo (-(Real.sqrt (e-y₀^2) / (2*π))) (Real.sqrt (e-y₀^2) / (2*π)) :=
      (mt hiff.2) h
    simp [h,hh]

theorem bulk_actual_physical_band_projection_limit (y₀ e : ℝ) (he : 0 < e) (f : BulkL2) :
    Tendsto (fun n => bulkPN n y₀ (bulkBandThreshold e) f) atTop
      (𝓝 (bulkDefLimitCutoff y₀ (bulkBandThreshold e) f)) := by
  apply bulk_actual_strong_projection_limit
  · unfold bulkBandThreshold
    positivity
  · unfold bulkBandThreshold
    apply inv_lt_one_of_one_lt₀
    linarith

#print axioms bulk_actual_first_n_projection
#print axioms bulk_actual_fourier_band
#print axioms bulk_actual_physical_band_projection_limit

end GinibreWall

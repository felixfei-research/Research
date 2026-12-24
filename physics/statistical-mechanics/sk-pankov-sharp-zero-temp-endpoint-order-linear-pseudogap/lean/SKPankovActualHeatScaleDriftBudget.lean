import SKPankovActualCavityLawTerminalEndpoint
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Integrate the sharp preterminal gamma bound over the actual heat-scale
strip. With s=1-h², its drift budget is at most 2 C h, exactly the
constant used for the inverse-flow wedge. -/

open Set Filter MeasureTheory
open scoped Interval Topology

namespace SKPankov
noncomputable section

theorem actual_inverse_heat_scale_drift_integral
    (γ : ℝ → ℝ) (s t C : ℝ) (hst : s≤t) (ht : t<1) (hC : 0≤C)
    (hγ : IntervalIntegrable γ volume s t)
    (hRate : ∀ r∈Icc s t, γ r≤C/Real.sqrt (1-r)) :
    (∫ r in s..t,γ r) ≤ 2*C*Real.sqrt (1-s) := by
  let F (r : ℝ) := -2*C*Real.sqrt (1-r)
  let D (r : ℝ) := C/Real.sqrt (1-r)
  have hDC : ContinuousOn D (Icc s t) := by
    apply continuous_const.continuousOn.div
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn
    intro r hr
    exact (Real.sqrt_pos.mpr (sub_pos.mpr (hr.2.trans_lt ht))).ne'
  have hD : ∀ r∈uIcc s t,HasDerivAt F (D r) r := by
    intro r hr
    rw [uIcc_of_le hst] at hr
    have hpos : 0<1-r := sub_pos.mpr (hr.2.trans_lt ht)
    have h := ((hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id r)).rpow_const
      (p:=(1/2:ℝ)) (Or.inl hpos.ne')
    have hF := h.const_mul (-2*C)
    convert hF using 1
    · funext q
      simp [F,Real.sqrt_eq_rpow]
    · dsimp [D]
      norm_num
      rw [Real.rpow_neg hpos.le,←Real.sqrt_eq_rpow]
      ring
  have hint := hDC.intervalIntegrable_of_Icc (μ:=volume) hst
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hint
  calc
    _ ≤ ∫ r in s..t,D r := intervalIntegral.integral_mono_on hst hγ hint hRate
    _ = F t-F s := hI
    _ ≤ _ := by
      dsimp [F]
      have hN := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hC) (Real.sqrt_nonneg (1-t))
      linarith only [hN]

theorem actual_inverse_heat_scale_drift_budget
    (γ : ℝ → ℝ) (h t C : ℝ) (hh : 0≤h) (hst : 1-h^2≤t) (ht : t<1) (hC : 0≤C)
    (hγ : IntervalIntegrable γ volume (1-h^2) t)
    (hRate : ∀ r∈Icc (1-h^2) t, γ r≤C/Real.sqrt (1-r)) :
    (∫ r in (1-h^2)..t,γ r)≤2*C*h := by
  have hB := actual_inverse_heat_scale_drift_integral γ (1-h^2) t C hst ht hC hγ hRate
  rw [show (1:ℝ)-(1-h^2)=h^2 by ring,Real.sqrt_sq hh] at hB
  exact hB

#print axioms actual_inverse_heat_scale_drift_integral
#print axioms actual_inverse_heat_scale_drift_budget

end
end SKPankov

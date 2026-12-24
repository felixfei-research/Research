import SKPankovActualTerminalDiffusion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! In one dimension the inverse additive-noise flow with monotone drift
is a contraction under the same noise realization. This gives the
terminal-time comparison in the original proof without requiring a
uniform derivative bound at the singular terminal time. -/

open Set Filter MeasureTheory
open scoped Interval Topology

namespace SKPankov
noncomputable section

/-- Exact backward contraction for the two original inverse integral
trajectories. The difference cancels the common noise; its squared
distance has nonnegative forward derivative. -/
theorem actual_inverse_flow_contracts
    (b : ℝ → ℝ → ℝ) (W Y Z : ℝ → ℝ) (s t x y : ℝ) (hst : s≤t)
    (hY : ContinuousOn Y (Icc s t)) (hZ : ContinuousOn Z (Icc s t))
    (hBY : ContinuousOn (fun r => b r (Y r)) (Icc s t))
    (hBZ : ContinuousOn (fun r => b r (Z r)) (Icc s t))
    (hmY : Measurable (fun r => b r (Y r))) (hmZ : Measurable (fun r => b r (Z r)))
    (hMono : ∀ r ∈ Icc s t, Monotone (b r))
    (hEqY : ∀ r ∈ Icc s t, Y r=x-(W t-W r)-∫ v in r..t, b v (Y v))
    (hEqZ : ∀ r ∈ Icc s t, Z r=y-(W t-W r)-∫ v in r..t, b v (Z v)) :
    ∀ r ∈ Icc s t, |Y r-Z r|≤|x-y| := by
  let d (r : ℝ) := Y r-Z r
  let f (r : ℝ) := b r (Y r)-b r (Z r)
  have hf : ContinuousOn f (Icc s t) := hBY.sub hBZ
  have hfm : Measurable f := hmY.sub hmZ
  have hD (r : ℝ) (hr : r∈Icc s t) : d r = x-y-∫ v in r..t, f v := by
    have hSY : ContinuousOn (fun v => b v (Y v)) (Icc r t) := hBY.mono (Icc_subset_Icc_left hr.1)
    have hSZ : ContinuousOn (fun v => b v (Z v)) (Icc r t) := hBZ.mono (Icc_subset_Icc_left hr.1)
    dsimp only [d,f]
    rw [intervalIntegral.integral_sub (hSY.intervalIntegrable_of_Icc hr.2)
      (hSZ.intervalIntegrable_of_Icc hr.2),hEqY r hr,hEqZ r hr]
    ring
  have hcont : ContinuousOn d (Icc s t) := hY.sub hZ
  have hd (r : ℝ) (hr : r∈Ioo s t) : HasDerivAt d (f r) r := by
    have hr' : r∈Icc s t := ⟨hr.1.le,hr.2.le⟩
    have hfc : ContinuousAt f r := hf.continuousAt (Icc_mem_nhds hr.1 hr.2)
    have hint : IntervalIntegrable f volume r t :=
      (hf.mono (Icc_subset_Icc_left hr.1.le)).intervalIntegrable_of_Icc hr.2.le
    have hInt := intervalIntegral.integral_hasDerivAt_left hint
      hfm.stronglyMeasurable.stronglyMeasurableAtFilter hfc
    have hDer := (hasDerivAt_const r (x-y)).sub hInt
    have heq : (fun r => x-y-∫ v in r..t, f v) =ᶠ[𝓝 r] d := by
      filter_upwards [Icc_mem_nhds hr.1 hr.2] with q hq
      exact (hD q hq).symm
    simpa only [zero_sub,neg_neg] using hDer.congr_of_eventuallyEq heq.symm
  have hsqMono : MonotoneOn (fun r => d r^2) (Icc s t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (hcont.pow 2)
      (f':=fun r=> 2*d r*f r)
    · intro r hr
      rw [interior_Icc] at hr
      have h := (hd r hr).pow 2
      convert h.hasDerivWithinAt using 1
      push_cast
      ring
    · intro r hr
      rw [interior_Icc] at hr
      have hm := hMono r ⟨hr.1.le,hr.2.le⟩
      by_cases h : Z r≤Y r
      · have hd₀ : 0≤d r := sub_nonneg.mpr h
        have hf₀ : 0≤f r := sub_nonneg.mpr (hm h)
        positivity
      · have h' : Y r≤Z r := (lt_of_not_ge h).le
        have hd₀ : d r≤0 := sub_nonpos.mpr h'
        have hf₀ : f r≤0 := sub_nonpos.mpr (hm h')
        have hm' : 0≤d r*f r := mul_nonneg_of_nonpos_of_nonpos hd₀ hf₀
        nlinarith only [hm']
  have hT : d t=x-y := by
    rw [hD t ⟨hst,le_rfl⟩,intervalIntegral.integral_same,sub_zero]
  intro r hr
  have h := hsqMono hr (show t∈Icc s t from ⟨hst,le_rfl⟩) hr.2
  change (d r)^2≤(d t)^2 at h
  rw [hT] at h
  exact sq_le_sq.mp h

#print axioms actual_inverse_flow_contracts

end
end SKPankov

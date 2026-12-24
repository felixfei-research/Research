import CriticalRange.ActualDiameterOpenCoverContent

/-! The Hausdorff diameter measure depends only on the gauge near zero.
Thus the literal total Lean logarithmic extension has exactly the same
measure as any nonnegative manuscript gauge agreeing at small diameters. -/

open Set MeasureTheory
open scoped ENNReal

namespace CriticalRange

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem actual_unrestricted_cutoff_congr_of_small_gauges
    (g h : ℝ≥0∞ → ℝ≥0∞) (K : Set X) (δ : ℝ≥0∞)
    (heq : ∀ r, r ≤ δ → g r = h r) :
    actualUnrestrictedDiameterCutoff g K δ = actualUnrestrictedDiameterCutoff h K δ := by
  unfold actualUnrestrictedDiameterCutoff
  congr 1
  funext U
  congr 1
  funext hU
  congr 1
  funext hD
  unfold actualDiameterSequenceCost actualDiameterCoverCharge
  congr 1
  funext n
  rw [heq _ (hD n)]

/-- Equality of generalized Hausdorff measures if their charges agree
below any one positive cutoff. No global monotonicity is used. -/
theorem actual_diameter_measures_eq_of_small_gauges
    (g h : ℝ≥0∞ → ℝ≥0∞) (R : ℝ≥0∞) (hR : 0<R)
    (heq : ∀ r, r≤R → g r = h r) : (Measure.mkMetric g : Measure X) = Measure.mkMetric h := by
  have hle (g h : ℝ≥0∞ → ℝ≥0∞) (hh : ∀ r, r≤R → g r = h r) :
      (Measure.mkMetric g : Measure X) ≤ Measure.mkMetric h := by
    apply Measure.le_iff'.2
    intro K
    have hs (w : ℝ≥0∞ → ℝ≥0∞) :
        Measure.mkMetric w K = ⨆ δ : ℝ≥0∞, ⨆ _ : 0<δ,
          actualUnrestrictedDiameterCutoff w K δ := by
      simpa only [actualUnrestrictedDiameterCutoff,actualDiameterSequenceCost,
        actualDiameterCoverCharge] using (Measure.mkMetric_apply w K)
    rw [hs g,hs h]
    refine iSup₂_le fun δ hδ => ?_
    let ρ := min δ R
    have hρ : 0<ρ := lt_min hδ hR
    have hsame := actual_unrestricted_cutoff_congr_of_small_gauges g h K ρ
      (fun r hr => hh r (hr.trans (min_le_right _ _)))
    calc
      _ ≤ actualUnrestrictedDiameterCutoff g K ρ :=
        actual_unrestricted_diameter_cutoff_antitone g K (min_le_left _ _)
      _ = actualUnrestrictedDiameterCutoff h K ρ := hsame
      _ ≤ _ := le_iSup₂_of_le ρ hρ le_rfl
  exact le_antisymm (hle g h heq) (hle h g fun r hr => (heq r hr).symm)

theorem critical_diameter_measure_eq_of_any_small_gauge_extension
    (d : ℕ) (h : ℝ≥0∞ → ℝ≥0∞) (R : ℝ≥0∞) (hR : 0<R)
    (h0 : h 0 = 0)
    (heq : ∀ r, 0<r → r≤R → h r = criticalDiameterGauge d r) :
    (Measure.mkMetric h : Measure X) = criticalDiameterMeasure d := by
  apply actual_diameter_measures_eq_of_small_gauges h (criticalDiameterGauge d) R hR
  intro r hr
  by_cases hz : r = 0
  · subst r
    simpa only [criticalDiameterGauge_zero] using h0
  · exact heq r (pos_iff_ne_zero.mpr hz) hr

#print axioms actual_diameter_measures_eq_of_small_gauges
#print axioms critical_diameter_measure_eq_of_any_small_gauge_extension

end CriticalRange

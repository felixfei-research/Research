import EHZSharpScalarAntiperiodicWirtinger
open MeasureTheory Set Filter
open scoped NNReal
namespace EHZQuarterTurn

/-- The nonsmooth angular comparison and its exact equality harmonics
without postulating a separate Wirtinger inequality. -/
theorem actual_nonsmooth_angular_santalo
    (h dh : ℝ → ℝ) (L : ℝ≥0) (m M D : ℝ) (hm : 0 < m) (hD : 0 ≤ D)
    (hlower : ∀ t, m ≤ h t) (hupper : ∀ t, h t ≤ M)
    (hLip : LipschitzWith L h) (hPer : Function.Periodic h Real.pi)
    (hdm : Measurable dh) (hdb : ∀ t, |dh t| ≤ D)
    (hd : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt h (dh t) t) :
    let G := ∫ t in (0 : ℝ)..Real.pi, h t ^ 2 - dh t ^ 2
    let I := ∫ t in (0 : ℝ)..Real.pi, 1 / h t ^ 2
    G * I ≤ Real.pi ^ 2 ∧
    (G * I = Real.pi ^ 2 → ∃ a b c d : ℝ, ∀ t,
      h t ^ 2 = (a * Real.cos t + b * Real.sin t) ^ 2 +
        (c * Real.cos t + d * Real.sin t) ^ 2) :=
  planar_santalo_antiperiodic_phase sharp_scalar_antiperiodic_wirtinger h dh L m M D hm hD
      hlower hupper hLip hPer hdm hdb hd

#print axioms EHZQuarterTurn.actual_nonsmooth_angular_santalo
end EHZQuarterTurn

import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Measure Set
namespace GarrigueFull
variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
variable (μ : Measure E) [IsAddHaarMeasure μ]

theorem sobolev_critical_smooth_slice (hd : 2 < Module.finrank ℝ E)
    {u : E → H} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    eLpNorm u (ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) /
      ((Module.finrank ℝ E : ℝ)-2))) μ ≤ eLpNormLESNormFDerivOfEqInnerConst μ 2 * eLpNorm (fderiv ℝ u) 2 μ := by
  let n : ℝ := Module.finrank ℝ E
  have hn : 2 < n := by dsimp [n]; exact_mod_cast hd
  let p' : ℝ≥0 := ⟨2*n/(n-2),div_nonneg (by positivity) (sub_nonneg.mpr hn.le)⟩
  have hp' : (p' : ℝ)⁻¹ = ((2:ℝ≥0):ℝ)⁻¹ - n⁻¹ := by
    change (2*n/(n-2))⁻¹ = (2:ℝ)⁻¹ - n⁻¹
    field_simp
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner μ hu hc
    (p:=(2:ℝ≥0)) (p':=p') (by norm_num) (by omega) hp'
  have hco : (p':ℝ≥0∞) = ENNReal.ofReal (2*n/(n-2)) := by
    exact (ENNReal.ofReal_coe_nnreal (p:=p')).symm
  rw [hco] at h
  exact h

theorem smooth_slice_lintegral_holder_square {p q : ℝ} (hpq : p.HolderConjugate q)
    {w : E → ℝ≥0∞} {u : E → H} (hw : AEMeasurable w μ)
    (hu : AEStronglyMeasurable u μ) :
    (∫⁻ x, w x * ‖u x‖ₑ ^ (2:ℝ) ∂μ)
      ≤ (∫⁻ x, w x ^ p ∂μ) ^ (1/p) *
        (∫⁻ x, ‖u x‖ₑ ^ (2*q) ∂μ) ^ (1/q) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hw
    (hu.enorm.pow_const (2:ℝ))
  simpa only [Pi.mul_apply, ← ENNReal.rpow_mul] using h

#print axioms sobolev_critical_smooth_slice
#print axioms smooth_slice_lintegral_holder_square
end GarrigueFull

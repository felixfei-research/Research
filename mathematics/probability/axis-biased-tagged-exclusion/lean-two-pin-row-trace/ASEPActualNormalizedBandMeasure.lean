import ASEPActualFourierRowSupportEstimate
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open Finset BigOperators ENNReal MeasureTheory
namespace ASEPTwoPin
noncomputable section

def normalizedBand (δ:ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/(2*Real.pi)) • (volume.restrict (Set.Icc (-δ) δ))

theorem normalizedBand_univ (δ:ℝ) (_hd:0≤δ) :
    (normalizedBand δ) Set.univ=ENNReal.ofReal (δ/Real.pi) := by
  unfold normalizedBand
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Icc,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

instance normalizedBand_finite (δ:ℝ) : IsFiniteMeasure (normalizedBand δ) := by
  constructor
  by_cases hd:0≤δ
  · rw [normalizedBand_univ δ hd];exact ENNReal.ofReal_lt_top
  · unfold normalizedBand
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Icc]
    have h : δ- -δ≤0:=by linarith
    rw [ENNReal.ofReal_eq_zero.mpr h,mul_zero]
    exact ENNReal.zero_lt_top

theorem actualNormalizedConveyorBandRowHitMass (B:Finset Site) (δ:ℝ) (hd:0≤δ)
    (a:ℝ→ℂ) (ha:MemLp a 2 (normalizedBand δ)) :
    ∑ k∈rowHitShifts B ({-1,0}:Finset ℤ),‖bandCoefficient (normalizedBand δ) a k‖^2 ≤
      2*(B.card:ℝ)*(δ/Real.pi)*(∫ t,‖a t‖^2 ∂(normalizedBand δ)) := by
  have h:=actualBandRowHitMass B ({-1,0}:Finset ℤ) (normalizedBand δ) a ha
  rw [Measure.real_def,normalizedBand_univ δ hd,ENNReal.toReal_ofReal (div_nonneg hd Real.pi_pos.le)] at h
  norm_num at h
  convert h using 1; ring

#print axioms normalizedBand_univ
#print axioms actualNormalizedConveyorBandRowHitMass
end
end ASEPTwoPin

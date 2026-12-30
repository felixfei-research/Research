import ASEP1DRankCylinderJointInitialCharacteristic
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3500000
theorem genericWeightedCharacteristicDistance {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (X Y:Ω→ℝ) (W:Ω→ℂ) (hW:AEStronglyMeasurable W μ) (hWn:∀ᵐa∂μ,‖W a‖≤1)
    (hX:AEStronglyMeasurable X μ) (hY:AEStronglyMeasurable Y μ) (hXY:Integrable (fun a=>|X a-Y a|) μ):
    ‖(∫a,W a*asepCharacteristicPhase (X a)∂μ)-(∫a,W a*asepCharacteristicPhase (Y a)∂μ)‖≤∫a,|X a-Y a|∂μ:=by
  have hI(Z:Ω→ℝ)(hZ:AEStronglyMeasurable Z μ):Integrable (fun a=>W a*asepCharacteristicPhase (Z a)) μ:=by
    apply Integrable.of_bound (hW.mul (asepCharacteristicPhaseContinuous.comp_aestronglyMeasurable hZ)) 1
    filter_upwards [hWn] with a ha
    change ‖W a*asepCharacteristicPhase (Z a)‖≤1
    rw [norm_mul,asepCharacteristicPhaseNorm,mul_one];exact ha
  rw [←integral_sub (hI X hX) (hI Y hY)]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae ((hI X hX).sub (hI Y hY)).norm hXY
  filter_upwards [hWn] with a ha
  change ‖W a*asepCharacteristicPhase (X a)-W a*asepCharacteristicPhase (Y a)‖≤_
  rw [←mul_sub,norm_mul]
  exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (by rw [one_mul];exact asepCharacteristicPhaseLipschitz _ _)
theorem genericBoundedComplexIntegral {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (W:Ω→ℂ) (hW:∀ᵐa∂μ,‖W a‖≤1):‖∫a,W a∂μ‖≤1:=by
  simpa using norm_integral_le_of_norm_le_const (μ:=μ) (f:=W) hW
#print axioms genericWeightedCharacteristicDistance
#print axioms genericBoundedComplexIntegral
end
end ASEP1D

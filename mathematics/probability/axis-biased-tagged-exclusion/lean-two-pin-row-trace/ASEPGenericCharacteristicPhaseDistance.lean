import ASEPGenericTailShiftLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepCharacteristicPhaseLipschitz (x y:ℝ):‖asepCharacteristicPhase x-asepCharacteristicPhase y‖≤|x-y|:=by
  have HD(z:ℝ):HasDerivAt asepCharacteristicPhase (asepCharacteristicPhase z*Complex.I) z:=by
    have H:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 z:=by
      convert Complex.ofRealCLM.hasFDerivAt.hasDerivAt using 1 <;> simp
    simpa [asepCharacteristicPhase] using (H.mul_const Complex.I).cexp
  have H:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=asepCharacteristicPhase) (f':=fun z=>asepCharacteristicPhase z*Complex.I) (s:=Set.univ) (x:=y) (y:=x) (C:=1)
    (fun z _=>(HD z).hasDerivWithinAt) (fun z _=>by rw [norm_mul,asepCharacteristicPhaseNorm,Complex.norm_I,mul_one])
    (convex_univ) (Set.mem_univ _) (Set.mem_univ _)
  simpa [Real.norm_eq_abs] using H

theorem asepGenericCharacteristicIntegralDistance {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (X Y:Ω→ℝ) (hX:AEStronglyMeasurable X μ) (hY:AEStronglyMeasurable Y μ) (hXY:Integrable (fun a=>|X a-Y a|) μ):
    ‖(∫a,asepCharacteristicPhase (X a) ∂μ)-(∫a,asepCharacteristicPhase (Y a) ∂μ)‖≤∫a,|X a-Y a| ∂μ:=by
  have hI(Z:Ω→ℝ) (hZ:AEStronglyMeasurable Z μ):Integrable (fun a=>asepCharacteristicPhase (Z a)) μ:=
    Integrable.of_bound (asepCharacteristicPhaseContinuous.comp_aestronglyMeasurable hZ) 1 (Eventually.of_forall fun a=>(asepCharacteristicPhaseNorm _).le)
  rw [←integral_sub (hI X hX) (hI Y hY)]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae ((hI X hX).sub (hI Y hY)).norm hXY
  exact Eventually.of_forall fun a=>asepCharacteristicPhaseLipschitz _ _

#print axioms asepCharacteristicPhaseLipschitz
#print axioms asepGenericCharacteristicIntegralDistance
end
end ASEPTwoPin

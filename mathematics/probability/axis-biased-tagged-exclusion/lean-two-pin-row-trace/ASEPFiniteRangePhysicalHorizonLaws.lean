import ASEPFiniteRangePhysicalCadlagAllHorizon
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
theorem asepFiniteRangePhysicalHorizonCadlagLawMap (D:Finset Site)(ρ:ℝ)(hρ:0<ρ)(hρ1:ρ<1)(p:Site→ℝ)(hp:∀i,0≤p i)(H:NNReal)(r:ℝ):
    (asepFiniteRangePhysicalHorizonCadlagLaw D ρ hρ hρ1 p hp H r:Measure ASEPJ1CadlagPath)=
      Measure.map (asepFiniteRangePhysicalHorizonCadlagPath D ρ p H r) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  change Measure.map (asepJ1CadlagScale _) (Measure.map (asepFiniteRangePhysicalCadlagPath D ρ p _) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp))=_
  rw [Measure.map_map (asepJ1CadlagScaleLipschitz _).continuous.measurable (asepFiniteRangePhysicalCadlagPathMeasurable _ _ _ _)]
  rfl
theorem asepBrownianCadlagScaleFromNoise (A B C d:ℝ)(z:ℕ×Fin 2→ℝ):
    asepJ1CadlagScale d (asepBrownianCadlagPath (asepBrownianVectorFromNoise A B C z))=
      asepBrownianCadlagPath (asepBrownianVectorFromNoise (d*A) (d*B) (d*C) z):=by
  have h:asepBrownianVectorFromNoise (d*A) (d*B) (d*C) z=
      (d•(asepBrownianVectorFromNoise A B C z).1,d•(asepBrownianVectorFromNoise A B C z).2):=by
    unfold asepBrownianVectorFromNoise
    by_cases hz:z∈asepBrownianBothGoodNoise
    · simp [hz,smul_add,mul_smul]
    · simp [hz];rfl
  apply Subtype.ext
  change asepJ1PathScale d (asepJ1ContinuousPath (asepBrownianVectorFromNoise A B C z))=asepJ1ContinuousPath (asepBrownianVectorFromNoise (d*A) (d*B) (d*C) z)
  rw [h]
  unfold asepJ1PathScale asepJ1ContinuousPath
  congr 1
  funext k t
  fin_cases k <;> simp [asepContinuousVectorEval,smul_eq_mul]
theorem asepBrownianHorizonCadlagLawScaling (A B C:ℝ)(H:NNReal):
    asepBrownianHorizonCadlagLaw A B C H=
      asepBrownianCadlagLaw (Real.sqrt (H:ℝ)*A) (Real.sqrt (H:ℝ)*B) (Real.sqrt (H:ℝ)*C):=by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (asepJ1CadlagScale _) (Measure.map asepBrownianCadlagPath (Measure.map (asepBrownianVectorFromNoise A B C) (asepInfiniteGaussian (ℕ×Fin 2))))=
    Measure.map asepBrownianCadlagPath (Measure.map (asepBrownianVectorFromNoise _ _ _) (asepInfiniteGaussian (ℕ×Fin 2)))
  rw [Measure.map_map asepBrownianCadlagPathLipschitz.continuous.measurable (asepBrownianVectorFromNoiseBorel A B C),
      Measure.map_map (asepJ1CadlagScaleLipschitz _).continuous.measurable (asepBrownianCadlagPathLipschitz.continuous.measurable.comp (asepBrownianVectorFromNoiseBorel A B C)),
      Measure.map_map asepBrownianCadlagPathLipschitz.continuous.measurable (asepBrownianVectorFromNoiseBorel _ _ _)]
  congr 1
  funext z
  exact asepBrownianCadlagScaleFromNoise A B C _ z
#print axioms asepFiniteRangePhysicalHorizonCadlagLawMap
#print axioms asepBrownianCadlagScaleFromNoise
#print axioms asepBrownianHorizonCadlagLawScaling
end
end ASEPTwoPin

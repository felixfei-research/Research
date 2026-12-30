import ASEPFiniteRangePhysicalGlobalFamily
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
def asepFiniteRangePhysicalGlobalFamilyLaw (D:Finset Site)(ρ:ℝ)(hρ:0<ρ)(hρ1:ρ<1)(p:Site→ℝ)(hp:∀i,0≤p i)(r:ℝ):ProbabilityMeasure ASEPJ1HorizonFamily:=
  letI:IsProbabilityMeasure (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  ⟨Measure.map (asepFiniteRangePhysicalGlobalFamily D ρ p r) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp),
   Measure.isProbabilityMeasure_map (asepFiniteRangePhysicalGlobalFamilyMeasurable D ρ p r).aemeasurable⟩
def asepBrownianGlobalFamilyLaw (A B C:ℝ):ProbabilityMeasure ASEPJ1HorizonFamily:=
  ⟨Measure.map asepBrownianGlobalFamily (asepBrownianVectorBorelLaw A B C),Measure.isProbabilityMeasure_map asepBrownianGlobalFamilyMeasurable.aemeasurable⟩
theorem asepFiniteRangePhysicalHorizonLawDirect (D:Finset Site)(ρ:ℝ)(hρ:0<ρ)(hρ1:ρ<1)(p:Site→ℝ)(hp:∀i,0≤p i)(H:NNReal)(r:ℝ):
    (asepFiniteRangePhysicalHorizonCadlagLaw D ρ hρ hρ1 p hp H r:Measure ASEPJ1CadlagPath)=
      Measure.map (asepFiniteRangePhysicalHorizonCadlagPath D ρ p H r) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  change Measure.map (asepJ1CadlagScale (Real.sqrt (H:ℝ))) (Measure.map (asepFiniteRangePhysicalCadlagPath D ρ p (r*Real.sqrt (H:ℝ))) _)=_
  rw [Measure.map_map (asepJ1CadlagScaleLipschitz _).continuous.measurable (asepFiniteRangePhysicalCadlagPathMeasurable D ρ p _)]
  rfl
theorem asepFiniteRangePhysicalGlobalFiniteLaw (D:Finset Site)(ρ:ℝ)(hρ:0<ρ)(hρ1:ρ<1)(p:Site→ℝ)(hp:∀i,0≤p i)(r:ℝ)(N:ℕ):
    (asepFiniteRangePhysicalGlobalFamilyLaw D ρ hρ hρ1 p hp r).map (asepJ1HorizonFiniteMeasurable N).aemeasurable=
      (asepFiniteRangePhysicalHorizonCadlagLaw D ρ hρ hρ1 p hp (asepJ1IntegerHorizon N) r).map (asepJ1HorizonPrefixPackMeasurable N).aemeasurable:=by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (asepJ1HorizonFinite N) (Measure.map (asepFiniteRangePhysicalGlobalFamily D ρ p r) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp))=
    Measure.map (asepJ1HorizonPrefixPack N) (asepFiniteRangePhysicalHorizonCadlagLaw D ρ hρ hρ1 p hp (asepJ1IntegerHorizon N) r:Measure ASEPJ1CadlagPath)
  rw [asepFiniteRangePhysicalHorizonLawDirect,Measure.map_map (asepJ1HorizonFiniteMeasurable N) (asepFiniteRangePhysicalGlobalFamilyMeasurable D ρ p r),
    Measure.map_map (asepJ1HorizonPrefixPackMeasurable N) (asepFiniteRangePhysicalHorizonCadlagPathMeasurable D ρ p _ r)]
  congr 1
  funext z
  exact asepJ1ConsistentFinitePack _ (asepFiniteRangePhysicalGlobalFamilyConsistent D ρ p r z) N
theorem asepBrownianGlobalFiniteLaw (A B C:ℝ)(N:ℕ):
    (asepBrownianGlobalFamilyLaw A B C).map (asepJ1HorizonFiniteMeasurable N).aemeasurable=
      (asepBrownianInfiniteHorizonLaw A B C (asepJ1IntegerHorizon N)).map (asepJ1HorizonPrefixPackMeasurable N).aemeasurable:=by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (asepJ1HorizonFinite N) (Measure.map asepBrownianGlobalFamily (asepBrownianVectorBorelLaw A B C))=
    Measure.map (asepJ1HorizonPrefixPack N) (Measure.map (asepBrownianInfiniteHorizonPath (asepJ1IntegerHorizon N)) (asepBrownianVectorBorelLaw A B C))
  rw [Measure.map_map (asepJ1HorizonFiniteMeasurable N) asepBrownianGlobalFamilyMeasurable,
    Measure.map_map (asepJ1HorizonPrefixPackMeasurable N) (asepBrownianInfiniteHorizonPathMeasurable _)]
  congr 1
  funext x
  exact asepJ1ConsistentFinitePack _ (asepBrownianGlobalFamilyConsistent x) N
theorem asepBrownianInfiniteHorizonPrefixContinuousAE (A B C:ℝ)(N:ℕ):
    ∀ᵐx∂(asepBrownianInfiniteHorizonLaw A B C (asepJ1IntegerHorizon N):Measure ASEPJ1CadlagPath),ContinuousAt (asepJ1HorizonPrefixPack N) x:=by
  apply (ae_map_iff (asepBrownianInfiniteHorizonPathMeasurable _).aemeasurable (IsGδ.setOf_continuousAt _).measurableSet).mpr
  exact Eventually.of_forall fun x=>asepJ1HorizonPrefixPackContinuousAt N _ (fun k=>asepContinuousVectorEvalTimeContinuous _ k)
theorem asepFiniteRangePhysicalGlobalWeakFromHorizon (D:Finset Site)(ρ:ℝ)(hρ:0<ρ)(hρ1:ρ<1)(p:Site→ℝ)(hp:∀i,0≤p i)(A B C:ℝ)
    (H:∀N:ℕ,Tendsto (asepFiniteRangePhysicalHorizonCadlagLaw D ρ hρ hρ1 p hp (asepJ1IntegerHorizon N)) atTop
      (𝓝 (asepBrownianInfiniteHorizonLaw A B C (asepJ1IntegerHorizon N)))):
    Tendsto (asepFiniteRangePhysicalGlobalFamilyLaw D ρ hρ hρ1 p hp) atTop (𝓝 (asepBrownianGlobalFamilyLaw A B C)):=by
  apply asepJ1HorizonWeakFromFinite
  intro N
  simp_rw [asepFiniteRangePhysicalGlobalFiniteLaw,asepBrownianGlobalFiniteLaw]
  exact asepGenericProbabilityWeakAEContinuousMap atTop _ _ (H N) _ (asepJ1HorizonPrefixPackMeasurable N) (asepBrownianInfiniteHorizonPrefixContinuousAE A B C N)
#print axioms asepFiniteRangePhysicalHorizonLawDirect
#print axioms asepFiniteRangePhysicalGlobalFiniteLaw
#print axioms asepBrownianGlobalFiniteLaw
#print axioms asepBrownianInfiniteHorizonPrefixContinuousAE
#print axioms asepFiniteRangePhysicalGlobalWeakFromHorizon
end
end ASEPTwoPin

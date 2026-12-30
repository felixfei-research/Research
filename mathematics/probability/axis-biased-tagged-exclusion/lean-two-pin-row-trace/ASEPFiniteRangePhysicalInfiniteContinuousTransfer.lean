import ASEPGenericJ1InfinitePathBijection
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
theorem asepBrownianInfiniteContinuousMapAE {E:Type*}[PseudoMetricSpace E][MeasurableSpace E][BorelSpace E]
    (A B C:ℝ)(g:ASEPJ1InfiniteCadlagPath→E)
    (H:∀x:ASEPJ1InfiniteCadlagPath,(∀k,Continuous (asepJ1InfiniteEval x k))→ContinuousAt g x):
    ∀ᵐx∂(asepBrownianInfiniteCadlagLaw A B C:Measure ASEPJ1InfiniteCadlagPath),ContinuousAt g x:=by
  apply (ae_map_iff asepBrownianInfinitePathMeasurable.aemeasurable (IsGδ.setOf_continuousAt _).measurableSet).mpr
  exact Eventually.of_forall fun x=>H _ (asepBrownianInfinitePathContinuous x)
theorem asepFiniteRangePhysicalInfiniteWeakContinuousTransfer {E:Type*}[PseudoMetricSpace E][MeasurableSpace E][BorelSpace E]
    (D:Finset Site)(ρ:ℝ)(hρ:0<ρ)(hρ1:ρ<1)(p:Site→ℝ)(hp:∀i,0≤p i)(A B C:ℝ)
    (H:Tendsto (asepFiniteRangePhysicalInfiniteLaw D ρ hρ hρ1 p hp) atTop (𝓝 (asepBrownianInfiniteCadlagLaw A B C)))
    (g:ASEPJ1InfiniteCadlagPath→E)(hg:Measurable g)
    (hC:∀x:ASEPJ1InfiniteCadlagPath,(∀k,Continuous (asepJ1InfiniteEval x k))→ContinuousAt g x):
    Tendsto (fun r=>(asepFiniteRangePhysicalInfiniteLaw D ρ hρ hρ1 p hp r).map hg.aemeasurable) atTop
      (𝓝 ((asepBrownianInfiniteCadlagLaw A B C).map hg.aemeasurable)):=
  asepGenericProbabilityWeakAEContinuousMap atTop _ _ H g hg (asepBrownianInfiniteContinuousMapAE A B C g hC)
theorem asepFiniteRangePhysicalInfiniteHorizonWeakTransfer
    (D:Finset Site)(ρ:ℝ)(hρ:0<ρ)(hρ1:ρ<1)(p:Site→ℝ)(hp:∀i,0≤p i)(A B C:ℝ)
    (H:Tendsto (asepFiniteRangePhysicalInfiniteLaw D ρ hρ hρ1 p hp) atTop (𝓝 (asepBrownianInfiniteCadlagLaw A B C)))(horizon:NNReal):
    Tendsto (fun r=>(asepFiniteRangePhysicalInfiniteLaw D ρ hρ hρ1 p hp r).map (asepJ1InfiniteHorizonRestrictMeasurable horizon).aemeasurable) atTop
      (𝓝 ((asepBrownianInfiniteCadlagLaw A B C).map (asepJ1InfiniteHorizonRestrictMeasurable horizon).aemeasurable)):=
  asepFiniteRangePhysicalInfiniteWeakContinuousTransfer D ρ hρ hρ1 p hp A B C H _ (asepJ1InfiniteHorizonRestrictMeasurable horizon)
    (asepJ1InfiniteHorizonRestrictContinuousAt horizon)
#print axioms asepBrownianInfiniteContinuousMapAE
#print axioms asepFiniteRangePhysicalInfiniteWeakContinuousTransfer
#print axioms asepFiniteRangePhysicalInfiniteHorizonWeakTransfer
end
end ASEPTwoPin

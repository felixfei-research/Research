import ASEPFiniteRangeMarkedRealTimeDecodedLaw
import ASEPFiniteRangeMarkedInitialStationary
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteRangeMarkedDecodedPath (D:Finset Site) (a:ASEPFiniteRangeMarkedRealTimePath D):NNReal→ASEPFiniteRangeMarkedState D:=
  asepFiniteRangeMarkedPathState D a

theorem asepFiniteRangeMarkedDecodedPathMeasurable (D:Finset Site):Measurable (asepFiniteRangeMarkedDecodedPath D):=
  measurable_pi_lambda _ (fun t=>asepFiniteRangeMarkedPathStateMeasurable D t)

def asepFiniteRangeMarkedDecodedProductLaw (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i):
    Measure (NNReal→ASEPFiniteRangeMarkedState D):=
  Measure.map (asepFiniteRangeMarkedDecodedPath D) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)

theorem asepFiniteRangeMarkedDecodedProductProbability (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i):
    IsProbabilityMeasure (asepFiniteRangeMarkedDecodedProductLaw D ρ hρ hρ1 p hp):=by
  haveI:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  constructor
  unfold asepFiniteRangeMarkedDecodedProductLaw
  rw [Measure.map_apply (asepFiniteRangeMarkedDecodedPathMeasurable D) MeasurableSet.univ,Set.preimage_univ,measure_univ]

theorem asepFiniteRangeMarkedDecodedProductGrid (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (S:Finset NNReal) (hS:S.Nonempty):
    Measure.map (fun a:NNReal→ASEPFiniteRangeMarkedState D=>fun i=>a (actualPalmMarkedTimeGrid S hS i))
      (asepFiniteRangeMarkedDecodedProductLaw D ρ hρ hρ1 p hp)=asepFiniteRangeMarkedTimeSetLaw D ρ hρ hρ1 p hp S hS:=by
  unfold asepFiniteRangeMarkedDecodedProductLaw
  rw [Measure.map_map (measurable_pi_lambda _ (fun i=>measurable_pi_apply _)) (asepFiniteRangeMarkedDecodedPathMeasurable D)]
  exact asepFiniteRangeMarkedRealTimeDecodedGridLaw D ρ hρ hρ1 p hp S hS

#print axioms asepFiniteRangeMarkedDecodedPathMeasurable
#print axioms asepFiniteRangeMarkedDecodedProductProbability
#print axioms asepFiniteRangeMarkedDecodedProductGrid
end
end ASEPTwoPin

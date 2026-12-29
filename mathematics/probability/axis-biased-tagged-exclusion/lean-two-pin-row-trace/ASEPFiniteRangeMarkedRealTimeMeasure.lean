import ASEPFiniteRangeMarkedRealTimeCylinderContent
import ASEPActualPalmCountableChainMeasure
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6500000

def asepFiniteRangeMarkedRealTimeOuter (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
   :OuterMeasure (ASEPFiniteRangeMarkedRealTimePath D):=
  OuterMeasure.ofFunction (asepFiniteRangeMarkedRealTimeContent D ρ hρ hρ1 p hp) (asepFiniteRangeMarkedRealTimeContentEmpty D ρ hρ hρ1 p hp)

theorem asepFiniteRangeMarkedRealTimeOuterExact (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (s:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hs:ActualBoolCylinderSet s):
    asepFiniteRangeMarkedRealTimeOuter D ρ hρ hρ1 p hp s=asepFiniteRangeMarkedRealTimeContent D ρ hρ hρ1 p hp s:=by
  apply le_antisymm (OuterMeasure.ofFunction_le s)
  rw [OuterMeasure.ofFunction_apply]
  refine le_iInf fun t=>le_iInf fun hcover=>?_
  by_cases h:∀n,ActualBoolCylinderSet (t n)
  · obtain ⟨I,hI⟩:=(actualBoolCylinderSetCompact hs).elim_finite_subcover t (fun i=>actualBoolCylinderSetOpen (h i)) hcover
    exact (asepFiniteRangeMarkedRealTimeContentCover D ρ hρ hρ1 p hp s hs t h I hI).trans (ENNReal.sum_le_tsum I)
  · push_neg at h
    obtain ⟨n,hn⟩:=h
    have H:asepFiniteRangeMarkedRealTimeContent D ρ hρ hρ1 p hp (t n)=⊤:=by unfold asepFiniteRangeMarkedRealTimeContent;rw [dif_neg hn]
    rw [ENNReal.tsum_eq_top_of_eq_top ⟨n,H⟩]
    exact le_top

theorem asepFiniteRangeMarkedRealTimeCaratheodory (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
   :
    (inferInstance:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath D))≤(asepFiniteRangeMarkedRealTimeOuter D ρ hρ hρ1 p hp).caratheodory:=by
  rw [actualBoolCylinderGenerate (NNReal×(ASEPFiniteRangeMarkedCodeIndex D))]
  apply MeasurableSpace.generateFrom_le
  intro s hs
  exact OuterMeasure.ofFunction_caratheodory (asepFiniteRangeMarkedRealTimeContentSplit D ρ hρ hρ1 p hp s · hs)

def asepFiniteRangeMarkedRealTimeMeasure (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
   :Measure (ASEPFiniteRangeMarkedRealTimePath D):=
  (asepFiniteRangeMarkedRealTimeOuter D ρ hρ hρ1 p hp).toMeasure (asepFiniteRangeMarkedRealTimeCaratheodory D ρ hρ hρ1 p hp)

theorem asepFiniteRangeMarkedRealTimeCylinder (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (s:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hs:ActualBoolCylinderSet s) (S:Finset NNReal) (hS:S.Nonempty) (hn:ASEPFiniteRangeMarkedRealTimeSupport D S s):
    asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp s=
      asepFiniteRangeMarkedTimeSetLaw D ρ hρ hρ1 p hp S hS (asepFiniteRangeMarkedRealTimeFill D S hS ⁻¹' s):=by
  unfold asepFiniteRangeMarkedRealTimeMeasure OuterMeasure.toMeasure
  rw [Measure.ofMeasurable_apply s (actualBoolCylinderSetMeasurable hs),asepFiniteRangeMarkedRealTimeOuterExact D ρ hρ hρ1 p hp s hs,
    asepFiniteRangeMarkedRealTimeContentExact D ρ hρ hρ1 p hp s hs S hS hn]

theorem asepFiniteRangeMarkedRealTimeProbability (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
   :
    IsProbabilityMeasure (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  haveI:=asepFiniteRangeMarkedTimeSetLawProbability D ρ hρ hρ1 p hp {0} (Finset.singleton_nonempty _)
  constructor
  rw [asepFiniteRangeMarkedRealTimeCylinder D ρ hρ hρ1 p hp univ ⟨∅,fun _ _ _=>Iff.rfl⟩ {0} (Finset.singleton_nonempty _) (fun _ _ _=>Iff.rfl),
    Set.preimage_univ,measure_univ]

#print axioms asepFiniteRangeMarkedRealTimeOuterExact
#print axioms asepFiniteRangeMarkedRealTimeCaratheodory
#print axioms asepFiniteRangeMarkedRealTimeCylinder
#print axioms asepFiniteRangeMarkedRealTimeProbability
end
end ASEPTwoPin

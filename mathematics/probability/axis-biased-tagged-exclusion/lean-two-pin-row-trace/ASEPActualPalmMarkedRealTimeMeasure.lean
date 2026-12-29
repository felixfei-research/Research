import ASEPActualPalmMarkedRealTimeCylinderContent
import ASEPActualPalmCountableChainMeasure
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6500000

def actualPalmMarkedRealTimeOuter (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
   :OuterMeasure ActualPalmMarkedRealTimePath:=
  OuterMeasure.ofFunction (actualPalmMarkedRealTimeContent ρ hρ hρ1 p hp) (actualPalmMarkedRealTimeContentEmpty ρ hρ hρ1 p hp)

theorem actualPalmMarkedRealTimeOuterExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s:Set ActualPalmMarkedRealTimePath) (hs:ActualBoolCylinderSet s):
    actualPalmMarkedRealTimeOuter ρ hρ hρ1 p hp s=actualPalmMarkedRealTimeContent ρ hρ hρ1 p hp s:=by
  apply le_antisymm (OuterMeasure.ofFunction_le s)
  rw [OuterMeasure.ofFunction_apply]
  refine le_iInf fun t=>le_iInf fun hcover=>?_
  by_cases h:∀n,ActualBoolCylinderSet (t n)
  · obtain ⟨I,hI⟩:=(actualBoolCylinderSetCompact hs).elim_finite_subcover t (fun i=>actualBoolCylinderSetOpen (h i)) hcover
    exact (actualPalmMarkedRealTimeContentCover ρ hρ hρ1 p hp s hs t h I hI).trans (ENNReal.sum_le_tsum I)
  · push_neg at h
    obtain ⟨n,hn⟩:=h
    have H:actualPalmMarkedRealTimeContent ρ hρ hρ1 p hp (t n)=⊤:=by unfold actualPalmMarkedRealTimeContent;rw [dif_neg hn]
    rw [ENNReal.tsum_eq_top_of_eq_top ⟨n,H⟩]
    exact le_top

theorem actualPalmMarkedRealTimeCaratheodory (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
   :
    (inferInstance:MeasurableSpace ActualPalmMarkedRealTimePath)≤(actualPalmMarkedRealTimeOuter ρ hρ hρ1 p hp).caratheodory:=by
  rw [actualBoolCylinderGenerate (NNReal×ActualPalmMarkedCodeIndex)]
  apply MeasurableSpace.generateFrom_le
  intro s hs
  exact OuterMeasure.ofFunction_caratheodory (actualPalmMarkedRealTimeContentSplit ρ hρ hρ1 p hp s · hs)

def actualPalmMarkedRealTimeMeasure (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
   :Measure ActualPalmMarkedRealTimePath:=
  (actualPalmMarkedRealTimeOuter ρ hρ hρ1 p hp).toMeasure (actualPalmMarkedRealTimeCaratheodory ρ hρ hρ1 p hp)

theorem actualPalmMarkedRealTimeCylinder (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s:Set ActualPalmMarkedRealTimePath) (hs:ActualBoolCylinderSet s) (S:Finset NNReal) (hS:S.Nonempty) (hn:ActualPalmMarkedRealTimeSupport S s):
    actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp s=
      actualPalmMarkedTimeSetLaw ρ hρ hρ1 p hp S hS (actualPalmMarkedRealTimeFill S hS ⁻¹' s):=by
  unfold actualPalmMarkedRealTimeMeasure OuterMeasure.toMeasure
  rw [Measure.ofMeasurable_apply s (actualBoolCylinderSetMeasurable hs),actualPalmMarkedRealTimeOuterExact ρ hρ hρ1 p hp s hs,
    actualPalmMarkedRealTimeContentExact ρ hρ hρ1 p hp s hs S hS hn]

theorem actualPalmMarkedRealTimeProbability (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
   :
    IsProbabilityMeasure (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=by
  haveI:=actualPalmMarkedTimeSetLawProbability ρ hρ hρ1 p hp {0} (Finset.singleton_nonempty _)
  constructor
  rw [actualPalmMarkedRealTimeCylinder ρ hρ hρ1 p hp univ ⟨∅,fun _ _ _=>Iff.rfl⟩ {0} (Finset.singleton_nonempty _) (fun _ _ _=>Iff.rfl),
    Set.preimage_univ,measure_univ]

#print axioms actualPalmMarkedRealTimeOuterExact
#print axioms actualPalmMarkedRealTimeCaratheodory
#print axioms actualPalmMarkedRealTimeCylinder
#print axioms actualPalmMarkedRealTimeProbability
end
end ASEPTwoPin

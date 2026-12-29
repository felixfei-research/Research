import ASEPActualPalmRealTimeCylinderContent
import ASEPActualPalmCountableChainMeasure
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6500000

def actualPalmRealTimeOuter (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
   :OuterMeasure ActualPalmRealTimePath:=
  OuterMeasure.ofFunction (actualPalmRealTimeContent ρ hρ hρ1 p hp) (actualPalmRealTimeContentEmpty ρ hρ hρ1 p hp)

theorem actualPalmRealTimeOuterExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s:Set ActualPalmRealTimePath) (hs:ActualBoolCylinderSet s):
    actualPalmRealTimeOuter ρ hρ hρ1 p hp s=actualPalmRealTimeContent ρ hρ hρ1 p hp s:=by
  apply le_antisymm (OuterMeasure.ofFunction_le s)
  rw [OuterMeasure.ofFunction_apply]
  refine le_iInf fun t=>le_iInf fun hcover=>?_
  by_cases h:∀n,ActualBoolCylinderSet (t n)
  · obtain ⟨I,hI⟩:=(actualBoolCylinderSetCompact hs).elim_finite_subcover t (fun i=>actualBoolCylinderSetOpen (h i)) hcover
    exact (actualPalmRealTimeContentCover ρ hρ hρ1 p hp s hs t h I hI).trans (ENNReal.sum_le_tsum I)
  · push_neg at h
    obtain ⟨n,hn⟩:=h
    have H:actualPalmRealTimeContent ρ hρ hρ1 p hp (t n)=⊤:=by unfold actualPalmRealTimeContent;rw [dif_neg hn]
    rw [ENNReal.tsum_eq_top_of_eq_top ⟨n,H⟩]
    exact le_top

theorem actualPalmRealTimeCaratheodory (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
   :
    (inferInstance:MeasurableSpace ActualPalmRealTimePath)≤(actualPalmRealTimeOuter ρ hρ hρ1 p hp).caratheodory:=by
  rw [actualBoolCylinderGenerate (ℝ×Site)]
  apply MeasurableSpace.generateFrom_le
  intro s hs
  exact OuterMeasure.ofFunction_caratheodory (actualPalmRealTimeContentSplit ρ hρ hρ1 p hp s · hs)

def actualPalmRealTimeMeasure (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
   :Measure ActualPalmRealTimePath:=
  (actualPalmRealTimeOuter ρ hρ hρ1 p hp).toMeasure (actualPalmRealTimeCaratheodory ρ hρ hρ1 p hp)

theorem actualPalmRealTimeCylinder (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s:Set ActualPalmRealTimePath) (hs:ActualBoolCylinderSet s) (S:Finset ℝ) (hS:S.Nonempty) (hn:ActualPalmRealTimeSupport S s):
    actualPalmRealTimeMeasure ρ hρ hρ1 p hp s=
      actualPalmTimeSetLaw ρ hρ hρ1 p hp S hS (actualPalmRealTimeFill S hS ⁻¹' s):=by
  unfold actualPalmRealTimeMeasure OuterMeasure.toMeasure
  rw [Measure.ofMeasurable_apply s (actualBoolCylinderSetMeasurable hs),actualPalmRealTimeOuterExact ρ hρ hρ1 p hp s hs,
    actualPalmRealTimeContentExact ρ hρ hρ1 p hp s hs S hS hn]

theorem actualPalmRealTimeProbability (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
   :
    IsProbabilityMeasure (actualPalmRealTimeMeasure ρ hρ hρ1 p hp):=by
  haveI:=actualPalmTimeSetLawProbability ρ hρ hρ1 p hp {0} (Finset.singleton_nonempty _)
  constructor
  rw [actualPalmRealTimeCylinder ρ hρ hρ1 p hp univ ⟨∅,fun _ _ _=>Iff.rfl⟩ {0} (Finset.singleton_nonempty _) (fun _ _ _=>Iff.rfl),
    Set.preimage_univ,measure_univ]

#print axioms actualPalmRealTimeOuterExact
#print axioms actualPalmRealTimeCaratheodory
#print axioms actualPalmRealTimeCylinder
#print axioms actualPalmRealTimeProbability
end
end ASEPTwoPin

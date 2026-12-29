import ASEPActualPalmRightPathModification
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmRightPathLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i):
    Measure.map actualPalmRightPath (actualPalmRealTimeMeasure ρ hρ hρ1 p hp)=actualPalmRealTimeMeasure ρ hρ hρ1 p hp:=by
  let μ:=actualPalmRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmRealTimeProbability ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure (Measure.map actualPalmRightPath μ):=⟨by rw [Measure.map_apply actualPalmRightPathMeasurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  apply actualBoolProbabilityMeasureExt
  intro A hA
  rw [Measure.map_apply actualPalmRightPathMeasurable (actualBoolCylinderSetMeasurable hA)]
  obtain ⟨V,hV⟩:=hA
  have he:∀ᵐa ∂μ,∀k:{k:ℝ×Site//k∈V},actualPalmRightPath a k.1=a k.1:=by
    rw [ae_all_iff]
    intro k
    exact actualPalmRightValueModification ρ hρ hρ1 p hp hpos k.1.1 k.1.2
  apply measure_congr
  filter_upwards [he] with a ha
  exact propext (hV (actualPalmRightPath a) a (fun k hk=>ha ⟨k,hk⟩))

theorem actualPalmCadlagModification (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i):
    ∃R:ActualPalmRealTimePath→ActualPalmRealTimePath,Measurable R∧
      Measure.map R (actualPalmRealTimeMeasure ρ hρ hρ1 p hp)=actualPalmRealTimeMeasure ρ hρ hρ1 p hp∧
      (∀t:ℝ,∀ᵐa ∂actualPalmRealTimeMeasure ρ hρ hρ1 p hp,(fun x:Site=>R a (t,x))=(fun x:Site=>a (t,x)))∧
      (∀ᵐa ∂actualPalmRealTimeMeasure ρ hρ hρ1 p hp,∀t:ℝ,
        Tendsto (fun v=>fun x:Site=>R a (v,x)) (𝓝[≥] t) (𝓝 (fun x=>R a (t,x)))∧
        ∃L:ActualPalmConfig,Tendsto (fun v=>fun x:Site=>R a (v,x)) (𝓝[<] t) (𝓝 L)):=by
  exact ⟨actualPalmRightPath,actualPalmRightPathMeasurable,actualPalmRightPathLaw ρ hρ hρ1 p hp hpos,
    actualPalmRightConfigModification ρ hρ hρ1 p hp hpos,actualPalmRightPathAERegular ρ hρ hρ1 p hp hpos⟩

#print axioms actualPalmRightPathLaw
#print axioms actualPalmCadlagModification
end
end ASEPTwoPin

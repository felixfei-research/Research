import ASEPActualPalmGridTimeReversalMeasure
import ASEPFiniteRangeGridWeightTimeReversal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 12000000

theorem asepFiniteRangeGridWeightedRectangle (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→ℝ) (hτ:Monotone τ) (S:Fin (n+1)→Set ActualPalmConfig) (hS:∀i,MeasurableSet (S i)):
    asepFiniteRangeGridWeightedIntegral D ρ hρ hρ1 p hp n τ hτ (fun i=>(S i).indicator 1)=
    asepFiniteRangeEnvFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ (actualPalmGridRectangle S):=by
  unfold asepFiniteRangeGridWeightedIntegral
  simp_rw [actualPalmGridRectangleIndicator]
  rw [lintegral_indicator (actualPalmGridRectangleMeasurable S hS)]
  simp

theorem asepFiniteRangeFiniteGridTimeReversal (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (n:ℕ) (τ:Fin (n+1)→ℝ) (hτ:Monotone τ):
    Measure.map (fun a:Fin (n+1)→ActualPalmConfig=>fun i=>a i.rev) (asepFiniteRangeEnvFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ)=
    asepFiniteRangeEnvFiniteGridLaw D ρ hρ hρ1 (fun z=>p (-z)) (fun z=>hp _) n
      (fun i=>-τ i.rev) (actualPalmReverseGridMonotone n τ hτ):=by
  let ν:=asepFiniteRangeEnvFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ
  haveI:IsProbabilityMeasure ν:=asepFiniteRangeEnvFiniteGridProbability D ρ hρ hρ1 p hp n τ hτ
  let rev:=fun a:Fin (n+1)→ActualPalmConfig=>fun (i:Fin (n+1))=>a i.rev
  have hr:Measurable rev:=measurable_pi_lambda _ fun i=>measurable_pi_apply i.rev
  haveI:IsProbabilityMeasure (Measure.map rev ν):=⟨by rw [Measure.map_apply hr MeasurableSet.univ,preimage_univ,measure_univ]⟩
  change Measure.map rev ν=_
  apply actualPalmGridRectangleMeasureExt
  intro S hS
  rw [Measure.map_apply hr (actualPalmGridRectangleMeasurable S hS)]
  have he:rev ⁻¹' actualPalmGridRectangle S=actualPalmGridRectangle (fun i=>S i.rev):=by
    ext a
    constructor
    · intro h i
      have H:=h i.rev
      simpa [rev] using H
    · intro h i
      have H:=h i.rev
      simpa [rev] using H
  rw [he]
  unfold ν
  rw [←asepFiniteRangeGridWeightedRectangle _ _ _ _ _ _ _ _ _ _ (fun i=>hS i.rev)]
  have hm:∀i:Fin (n+1),Measurable ((S i.rev).indicator (1:ActualPalmConfig→ℝ≥0∞)):=fun i=>measurable_const.indicator (hS i.rev)
  rw [asepFiniteRangeGridWeightedTimeReversal D hD hSym ρ hρ hρ1 p hp hpos _ _ _ _ hm]
  simp only [Fin.rev_rev]
  exact asepFiniteRangeGridWeightedRectangle _ _ _ _ _ _ _ _ _ _ hS

#print axioms asepFiniteRangeGridWeightedRectangle
#print axioms asepFiniteRangeFiniteGridTimeReversal
end
end ASEPTwoPin

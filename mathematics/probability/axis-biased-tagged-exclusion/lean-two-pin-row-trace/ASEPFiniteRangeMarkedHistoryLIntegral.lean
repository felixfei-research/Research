import ASEPFiniteRangeMarkedJointTimeMeasurable
import ASEPFiniteRangeMarkedHistoryCountExpectation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedHistoryLIntegral (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ) (t:NNReal) (ht:τ (Fin.last n)<t)
    (A:Set (Fin (n+1)→(ASEPFiniteRangeMarkedState D))) (hA:MeasurableSet A) (F:(ASEPFiniteRangeMarkedState D)→ℝ≥0∞) (hF:Measurable F):
    (∫⁻a in (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun j=>asepFiniteRangeMarkedPathState D a (τ j)) ⁻¹' A,
      F (asepFiniteRangeMarkedPathState D a t) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
    ∫⁻h in A,(∫⁻u,F u ∂
      asepFiniteRangeMarkedTransitionMeasure D p hp ((t:ℝ)-(τ (Fin.last n):ℝ)) (sub_nonneg.mpr (by exact_mod_cast ht.le)) (h (Fin.last n)))
      ∂asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ.monotone:=by
  let ν:=asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ.monotone
  haveI:IsProbabilityMeasure ν:=asepFiniteRangeMarkedFiniteGridProbability D ρ hρ hρ1 p hp n τ hτ.monotone
  let K:=asepFiniteRangeMarkedMarkovKernel D p hp ((t:ℝ)-(τ (Fin.last n):ℝ)) (sub_nonneg.mpr (by exact_mod_cast ht.le))
  let K':Kernel (Fin (n+1)→(ASEPFiniteRangeMarkedState D)) (ASEPFiniteRangeMarkedState D):=K.comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)
  haveI:IsMarkovKernel K':=inferInstance
  let f:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(fun j=>asepFiniteRangeMarkedPathState D a (τ j),asepFiniteRangeMarkedPathState D a t)
  have hf:Measurable f:=(measurable_pi_lambda _ fun _=>asepFiniteRangeMarkedPathStateMeasurable D _).prodMk (asepFiniteRangeMarkedPathStateMeasurable D _)
  let G:=fun q:(Fin (n+1)→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>if q.1∈A then F q.2 else 0
  have hG:Measurable G:=Measurable.ite (hA.preimage measurable_fst) (hF.comp measurable_snd) measurable_const
  have hH:MeasurableSet ((fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun j=>asepFiniteRangeMarkedPathState D a (τ j)) ⁻¹' A):=
    hA.preimage (measurable_pi_lambda _ fun _=>asepFiniteRangeMarkedPathStateMeasurable D _)
  rw [←lintegral_indicator hH]
  change (∫⁻a,G (f a) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=_
  rw [←lintegral_map hG hf,show Measure.map f (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=ν.compProd K' from asepFiniteRangeMarkedRealTimeNextJoint D ρ hρ hρ1 p hp n τ hτ t ht,Measure.lintegral_compProd hG]
  rw [←lintegral_indicator hA]
  apply lintegral_congr
  intro h
  unfold G K' K
  rw [Kernel.comap_apply]
  by_cases hh:h∈A <;> simp [hh,Set.indicator] <;> rfl

#print axioms asepFiniteRangeMarkedHistoryLIntegral
end
end ASEPTwoPin

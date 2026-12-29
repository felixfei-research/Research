import ASEPActualPalmMarkedJointTimeMeasurable
import ASEPActualPalmMarkedHistoryCountExpectation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedHistoryLIntegral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ) (t:NNReal) (ht:τ (Fin.last n)<t)
    (A:Set (Fin (n+1)→ActualPalmMarkedState)) (hA:MeasurableSet A) (F:ActualPalmMarkedState→ℝ≥0∞) (hF:Measurable F):
    (∫⁻a in (fun a:ActualPalmMarkedRealTimePath=>fun j=>actualPalmMarkedPathState a (τ j)) ⁻¹' A,
      F (actualPalmMarkedPathState a t) ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
    ∫⁻h in A,(∫⁻u,F u ∂
      actualPalmMarkedTransitionMeasure p hp ((t:ℝ)-(τ (Fin.last n):ℝ)) (sub_nonneg.mpr (by exact_mod_cast ht.le)) (h (Fin.last n)))
      ∂actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n τ hτ.monotone:=by
  let ν:=actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n τ hτ.monotone
  haveI:IsProbabilityMeasure ν:=actualPalmMarkedFiniteGridProbability ρ hρ hρ1 p hp n τ hτ.monotone
  let K:=actualPalmMarkedMarkovKernel p hp ((t:ℝ)-(τ (Fin.last n):ℝ)) (sub_nonneg.mpr (by exact_mod_cast ht.le))
  let K':Kernel (Fin (n+1)→ActualPalmMarkedState) ActualPalmMarkedState:=K.comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)
  haveI:IsMarkovKernel K':=inferInstance
  let f:=fun a:ActualPalmMarkedRealTimePath=>(fun j=>actualPalmMarkedPathState a (τ j),actualPalmMarkedPathState a t)
  have hf:Measurable f:=(measurable_pi_lambda _ fun _=>actualPalmMarkedPathStateMeasurable _).prodMk (actualPalmMarkedPathStateMeasurable _)
  let G:=fun q:(Fin (n+1)→ActualPalmMarkedState)×ActualPalmMarkedState=>if q.1∈A then F q.2 else 0
  have hG:Measurable G:=Measurable.ite (hA.preimage measurable_fst) (hF.comp measurable_snd) measurable_const
  have hH:MeasurableSet ((fun a:ActualPalmMarkedRealTimePath=>fun j=>actualPalmMarkedPathState a (τ j)) ⁻¹' A):=
    hA.preimage (measurable_pi_lambda _ fun _=>actualPalmMarkedPathStateMeasurable _)
  rw [←lintegral_indicator hH]
  change (∫⁻a,G (f a) ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=_
  rw [←lintegral_map hG hf,show Measure.map f (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=ν.compProd K' from actualPalmMarkedRealTimeNextJoint ρ hρ hρ1 p hp n τ hτ t ht,Measure.lintegral_compProd hG]
  rw [←lintegral_indicator hA]
  apply lintegral_congr
  intro h
  unfold G K' K
  rw [Kernel.comap_apply]
  by_cases hh:h∈A <;> simp [hh,Set.indicator] <;> rfl

#print axioms actualPalmMarkedHistoryLIntegral
end
end ASEPTwoPin

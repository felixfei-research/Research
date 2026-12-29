import ASEPActualPalmSupBernoulliInnerReal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedEnvRegularizedPairLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (s t:NNReal) (hst:s<t):
    Measure.map (fun a:ActualPalmMarkedRealTimePath=>(actualPalmMarkedEnvRegularization a s,actualPalmMarkedEnvRegularization a t))
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
    (actualPalmBernoulliMeasure ρ hρ hρ1).compProd (actualPalmMarkovKernel ρ hρ hρ1 p hp ((t:ℝ)-(s:ℝ)) (sub_nonneg.mpr (by exact_mod_cast hst.le))):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let ν:=actualPalmRealTimeMeasure ρ hρ hρ1 p hp
  let f:=fun a:ActualPalmNonnegPath=>(fun x:Site=>a (s,x),fun x:Site=>a (t,x))
  have hf:Measurable f:=(measurable_pi_lambda _ fun _=>measurable_pi_apply _).prodMk (measurable_pi_lambda _ fun _=>measurable_pi_apply _)
  have H:Measure.map (fun a:ActualPalmMarkedRealTimePath=>(actualPalmMarkedEnvRegularization a s,actualPalmMarkedEnvRegularization a t)) μ=
      Measure.map (f∘actualPalmMarkedEnvPath) μ:=by
    apply Measure.map_congr
    filter_upwards [actualPalmMarkedJointModification ρ hρ hρ1 p hp hpos s,actualPalmMarkedJointModification ρ hρ hρ1 p hp hpos t] with a hs ht
    change (actualPalmMarkedEnvRegularization a s,actualPalmMarkedEnvRegularization a t)=((actualPalmMarkedPathState a s).1,(actualPalmMarkedPathState a t).1)
    have h1:actualPalmMarkedEnvRegularization a s=(actualPalmMarkedPathState a s).1:=congrArg (fun u:ActualPalmMarkedState=>u.1) hs
    have h2:actualPalmMarkedEnvRegularization a t=(actualPalmMarkedPathState a t).1:=congrArg (fun u:ActualPalmMarkedState=>u.1) ht
    rw [h1,h2]
  rw [H,←Measure.map_map hf actualPalmMarkedEnvPathMeasurable,actualPalmMarkedEnvPathLaw,Measure.map_map hf actualPalmNonnegPathRestrictMeasurable]
  exact actualPalmRealTimeStrictPair ρ hρ hρ1 p hp s t (by exact_mod_cast hst)

theorem actualPalmMarkedEnvRegularizedStationary (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (s:NNReal):
    Measure.map (fun a:ActualPalmMarkedRealTimePath=>actualPalmMarkedEnvRegularization a s)
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=actualPalmBernoulliMeasure ρ hρ hρ1:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let f:=fun a:ActualPalmNonnegPath=>fun x:Site=>a (s,x)
  have hf:Measurable f:=measurable_pi_lambda _ fun _=>measurable_pi_apply _
  have H:Measure.map (fun a:ActualPalmMarkedRealTimePath=>actualPalmMarkedEnvRegularization a s) μ=
      Measure.map (f∘actualPalmMarkedEnvPath) μ:=by
    apply Measure.map_congr
    filter_upwards [actualPalmMarkedJointModification ρ hρ hρ1 p hp hpos s] with a h
    exact congrArg Prod.fst h
  rw [H,←Measure.map_map hf actualPalmMarkedEnvPathMeasurable,actualPalmMarkedEnvPathLaw,Measure.map_map hf actualPalmNonnegPathRestrictMeasurable]
  exact actualPalmRealTimeStationaryMarginal ρ hρ hρ1 p hp (s:ℝ)

#print axioms actualPalmMarkedEnvRegularizedPairLaw
#print axioms actualPalmMarkedEnvRegularizedStationary
end
end ASEPTwoPin

import ASEPActualPalmMarkedCodeDecode
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedPathState (a:ActualPalmMarkedRealTimePath) (t:NNReal):ActualPalmMarkedState:=
  actualPalmMarkedDecode (fun k=>a (t,k))

theorem actualPalmMarkedPathStateMeasurable (t:NNReal):Measurable (fun a:ActualPalmMarkedRealTimePath=>actualPalmMarkedPathState a t):=
  actualPalmMarkedDecodeMeasurable.comp (measurable_pi_lambda _ fun k=>measurable_pi_apply (t,k))

def actualPalmMarkedGridDecode (n:ℕ) (b:Fin (n+1)×ActualPalmMarkedCodeIndex→Bool)
    :Fin (n+1)→ActualPalmMarkedState:=
  fun i=>actualPalmMarkedDecode (fun k=>b (i,k))

theorem actualPalmMarkedGridDecodeMeasurable (n:ℕ):Measurable (actualPalmMarkedGridDecode n):=
  measurable_pi_lambda _ fun i=>actualPalmMarkedDecodeMeasurable.comp (measurable_pi_lambda _ fun k=>measurable_pi_apply (i,k))

theorem actualPalmMarkedGridDecodeCode (n:ℕ):
    actualPalmMarkedGridDecode n ∘ actualPalmMarkedGridCode n = id:=by
  funext a i
  exact actualPalmMarkedDecodeCode (a i)

theorem actualPalmMarkedRealTimeDecodedGridLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (S:Finset NNReal) (hS:S.Nonempty):
    Measure.map (fun a:ActualPalmMarkedRealTimePath=>fun i=>actualPalmMarkedPathState a (actualPalmMarkedTimeGrid S hS i))
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=actualPalmMarkedTimeSetLaw ρ hρ hρ1 p hp S hS:=by
  have H:=congrArg (Measure.map (actualPalmMarkedGridDecode _)) (actualPalmMarkedRealTimeCodedGridLaw ρ hρ hρ1 p hp S hS)
  rw [Measure.map_map (actualPalmMarkedGridDecodeMeasurable _) (actualPalmMarkedRealTimeRestrictMeasurable S hS),
    Measure.map_map (actualPalmMarkedGridDecodeMeasurable _) (actualPalmMarkedGridCodeMeasurable _),
    actualPalmMarkedGridDecodeCode,Measure.map_id] at H
  exact H

#print axioms actualPalmMarkedPathStateMeasurable
#print axioms actualPalmMarkedGridDecodeMeasurable
#print axioms actualPalmMarkedGridDecodeCode
#print axioms actualPalmMarkedRealTimeDecodedGridLaw
end
end ASEPTwoPin

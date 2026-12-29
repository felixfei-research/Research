import ASEPFiniteRangeMarkedCodeDecode
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedPathState (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal):(ASEPFiniteRangeMarkedState D):=
  asepFiniteRangeMarkedDecode D (fun k=>a (t,k))

theorem asepFiniteRangeMarkedPathStateMeasurable (D:Finset Site) (t:NNReal):Measurable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>asepFiniteRangeMarkedPathState D a t):=
  (asepFiniteRangeMarkedDecodeMeasurable D).comp (measurable_pi_lambda _ fun k=>measurable_pi_apply (t,k))

def asepFiniteRangeMarkedGridDecode (D:Finset Site) (n:ℕ) (b:Fin (n+1)×(ASEPFiniteRangeMarkedCodeIndex D)→Bool)
    :Fin (n+1)→(ASEPFiniteRangeMarkedState D):=
  fun i=>asepFiniteRangeMarkedDecode D (fun k=>b (i,k))

theorem asepFiniteRangeMarkedGridDecodeMeasurable (D:Finset Site) (n:ℕ):Measurable (asepFiniteRangeMarkedGridDecode D n):=
  measurable_pi_lambda _ fun i=>(asepFiniteRangeMarkedDecodeMeasurable D).comp (measurable_pi_lambda _ fun k=>measurable_pi_apply (i,k))

theorem asepFiniteRangeMarkedGridDecodeCode (D:Finset Site) (n:ℕ):
    asepFiniteRangeMarkedGridDecode D n ∘ asepFiniteRangeMarkedGridCode D n = id:=by
  funext a i
  exact asepFiniteRangeMarkedDecodeCode D (a i)

theorem asepFiniteRangeMarkedRealTimeDecodedGridLaw (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (S:Finset NNReal) (hS:S.Nonempty):
    Measure.map (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun i=>asepFiniteRangeMarkedPathState D a (actualPalmMarkedTimeGrid S hS i))
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=asepFiniteRangeMarkedTimeSetLaw D ρ hρ hρ1 p hp S hS:=by
  have H:=congrArg (Measure.map (asepFiniteRangeMarkedGridDecode D _)) (asepFiniteRangeMarkedRealTimeCodedGridLaw D ρ hρ hρ1 p hp S hS)
  rw [Measure.map_map (asepFiniteRangeMarkedGridDecodeMeasurable D _) (asepFiniteRangeMarkedRealTimeRestrictMeasurable D S hS),
    Measure.map_map (asepFiniteRangeMarkedGridDecodeMeasurable D _) (asepFiniteRangeMarkedGridCodeMeasurable D _),
    asepFiniteRangeMarkedGridDecodeCode,Measure.map_id] at H
  exact H

#print axioms asepFiniteRangeMarkedPathStateMeasurable
#print axioms asepFiniteRangeMarkedGridDecodeMeasurable
#print axioms asepFiniteRangeMarkedGridDecodeCode
#print axioms asepFiniteRangeMarkedRealTimeDecodedGridLaw
end
end ASEPTwoPin

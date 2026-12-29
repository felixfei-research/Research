import ASEPFiniteRangeMarkedRealTimeMarginals
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedDecode (D:Finset Site) (b:(ASEPFiniteRangeMarkedCodeIndex D)→Bool):(ASEPFiniteRangeMarkedState D):=
  (fun x=>b (Sum.inl x),fun i=>actualPalmCountDecode (fun k=>b (Sum.inr (i,k))))

theorem asepFiniteRangeMarkedDecodeMeasurable (D:Finset Site):Measurable (asepFiniteRangeMarkedDecode D):=by
  apply Measurable.prodMk
  · exact measurable_pi_lambda _ fun x=>measurable_pi_apply (Sum.inl x)
  · exact measurable_pi_lambda _ fun i=>actualPalmCountDecodeMeasurable.comp (measurable_pi_lambda _ fun k=>measurable_pi_apply (Sum.inr (i,k)))

theorem asepFiniteRangeMarkedDecodeCode (D:Finset Site) (z:(ASEPFiniteRangeMarkedState D)):asepFiniteRangeMarkedDecode D (asepFiniteRangeMarkedCode D z)=z:=by
  apply Prod.ext
  · rfl
  · funext i
    exact actualPalmCountDecodeUnary (z.2 i)

#print axioms asepFiniteRangeMarkedDecodeMeasurable
#print axioms asepFiniteRangeMarkedDecodeCode
end
end ASEPTwoPin

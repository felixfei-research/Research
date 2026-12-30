import ASEP1DRelativeBulkRateTransition
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
def actualRelativeBulkRateAt (S:Finset ℤ) (p:ℤ→ℝ) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=relativeBulkRate p b w (envAt S a t)
def actualRelativeBulkRateIntegral (S:Finset ℤ) (p:ℤ→ℝ) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal):ℝ:=
  ∫v in (s:ℝ)..(t:ℝ),actualRelativeBulkRateAt S p b w a v.toNNReal
theorem actualRelativeBulkRateAt_jointMeasurable (S:Finset ℤ) (p:ℤ→ℝ) (b w:ℤ):
    Measurable (fun z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×NNReal=>actualRelativeBulkRateAt S p b w z.1 z.2):=by
  exact (relativeBulkRate_measurable p b w).comp (lineConfig_measurable.comp (asepFiniteRangeMarkedEnvRegularizationJointMeasurable (embeddedSupport S)))
theorem actualRelativeBulkRateTimeShift_jointMeasurable (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (b w:ℤ) (s:NNReal):
    Measurable (fun z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>actualRelativeBulkRateAt S p b w z.1 (s+z.2.toNNReal)):=by
  have H:=asepFiniteRangeMarkedJointSupTimeEvalMeasurable (embeddedSupport S) s (relativeBulkRateObservable S p hp b w)
  simpa only [relativeBulkRateObservable_apply,Complex.ofReal_re,actualRelativeBulkRateAt,envAt,asepFiniteRangeMarkedJointRegularization] using H
#print axioms actualRelativeBulkRateAt_jointMeasurable
#print axioms actualRelativeBulkRateTimeShift_jointMeasurable
end
end ASEP1D

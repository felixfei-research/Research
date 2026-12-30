import ASEP1DRankDriftTransition
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
def actualRankDriftAt (S:Finset ℤ) (p:ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=rankDrift S p (envAt S a t)
def actualRankDriftIntegral (S:Finset ℤ) (p:ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal):ℝ:=
  ∫v in (s:ℝ)..(t:ℝ),actualRankDriftAt S p a v.toNNReal
theorem actualRankDriftAt_jointMeasurable (S:Finset ℤ) (p:ℤ→ℝ):
    Measurable (fun z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×NNReal=>actualRankDriftAt S p z.1 z.2):=by
  exact (rankDrift_measurable S p).comp (lineConfig_measurable.comp (asepFiniteRangeMarkedEnvRegularizationJointMeasurable (embeddedSupport S)))
theorem actualRankDriftTimeShift_jointMeasurable (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (s:NNReal):
    Measurable (fun z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>actualRankDriftAt S p z.1 (s+z.2.toNNReal)):=by
  have H:=asepFiniteRangeMarkedJointSupTimeEvalMeasurable (embeddedSupport S) s (rankDriftObservable S p hp)
  simpa only [rankDriftObservable_apply,Complex.ofReal_re,actualRankDriftAt,envAt,asepFiniteRangeMarkedJointRegularization] using H
#print axioms actualRankDriftAt_jointMeasurable
#print axioms actualRankDriftTimeShift_jointMeasurable
end
end ASEP1D

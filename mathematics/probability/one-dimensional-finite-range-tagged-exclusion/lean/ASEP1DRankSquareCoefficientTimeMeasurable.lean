import ASEP1DRankSquareCoefficientTransition
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
def actualRankSquareCoefficientAt (S:Finset ℤ) (p:ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=rankSquareCoefficient S p (envAt S a t)
def actualRankSquareCoefficientIntegral (S:Finset ℤ) (p:ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal):ℝ:=
  ∫v in (s:ℝ)..(t:ℝ),actualRankSquareCoefficientAt S p a v.toNNReal
theorem actualRankSquareCoefficientAt_jointMeasurable (S:Finset ℤ) (p:ℤ→ℝ):
    Measurable (fun z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×NNReal=>actualRankSquareCoefficientAt S p z.1 z.2):=by
  exact (rankSquareCoefficient_measurable S p).comp (lineConfig_measurable.comp (asepFiniteRangeMarkedEnvRegularizationJointMeasurable (embeddedSupport S)))
theorem actualRankSquareCoefficientTimeShift_jointMeasurable (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (s:NNReal):
    Measurable (fun z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>actualRankSquareCoefficientAt S p z.1 (s+z.2.toNNReal)):=by
  have H:=asepFiniteRangeMarkedJointSupTimeEvalMeasurable (embeddedSupport S) s (rankSquareCoefficientObservable S p hp)
  simpa only [rankSquareCoefficientObservable_apply,Complex.ofReal_re,actualRankSquareCoefficientAt,envAt,asepFiniteRangeMarkedJointRegularization] using H
#print axioms actualRankSquareCoefficientAt_jointMeasurable
#print axioms actualRankSquareCoefficientTimeShift_jointMeasurable
end
end ASEP1D

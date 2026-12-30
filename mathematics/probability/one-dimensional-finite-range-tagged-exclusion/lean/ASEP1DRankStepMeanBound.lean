import ASEP1DHistoryPairWeightedBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def actualRankStepAbs (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s d:NNReal):ℝ:=
  |rankStepTest S (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a s)
    (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (s+d))|
def rankStepMomentBound (S:Finset ℤ) (p:ℤ→ℝ) (d:NNReal):ℝ:=
  (d:ℝ)*rankStepRateBound S p+rankTaylorErrorConstant S p*(d:ℝ)^2
theorem actualRankStepAbs_measurable (S:Finset ℤ) (s d:NNReal):Measurable (fun a=>actualRankStepAbs S a s d):=
  continuous_abs.measurable.comp ((rankStepTest_jointMeasurable S).comp ((asepFiniteRangeMarkedJointRegularizationMeasurable _ _).prodMk (asepFiniteRangeMarkedJointRegularizationMeasurable _ _)))
theorem actualRankStepAbs_mean_bound (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s d:NNReal) (hd:0<d) (hsmall:(8*(∑z∈S,p z))*(d:ℝ)≤1/2):
    (∫a,actualRankStepAbs S a s d ∂pathLaw S ρ hρ hρ1 p hp)≤rankStepMomentBound S p d:=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have H:=rankStep_abs_history_bound S ρ hρ hρ1 p hp hpos s d hd hsmall Set.univ (asepFiniteRangeMarkedPastEventsUniv _ _)
  simpa [actualRankStepAbs,rankStepMomentBound] using H
#print axioms actualRankStepAbs_measurable
#print axioms actualRankStepAbs_mean_bound
end
end ASEP1D

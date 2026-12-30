import ASEP1DLabMixtureWeightedDynkin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
theorem labPast_mono:Monotone labPast:=by
  intro s t hst
  letI:MeasurableSpace LabTrajectory:=labPast t
  unfold labPast
  apply Measurable.comap_le
  apply measurable_pi_lambda
  intro r
  exact labPast_eval t r.1 (r.2.trans hst)
#print axioms labPast_mono
end
end ASEP1D

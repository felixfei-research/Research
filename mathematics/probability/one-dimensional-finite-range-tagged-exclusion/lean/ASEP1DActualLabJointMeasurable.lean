import ASEP1DOrderAmbientJointMeasurable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
theorem tagPositionCount_measurable (S:Finset ℤ):
    Measurable (tagPositionCount S):=by
  unfold tagPositionCount
  apply Finset.measurable_sum
  intro i hi
  exact measurable_const.mul ((measurable_of_countable (fun n:ℕ=>(n:ℤ))).comp (measurable_pi_apply i))
theorem tagPosition_jointMeasurable (S:Finset ℤ):
    Measurable (fun q:PathTime S=>tagPosition S q.1 q.2):=
  (tagPositionCount_measurable S).comp (asepFiniteRangeMarkedCountRegularizationJointMeasurable (embeddedSupport S))
theorem actualLabOccupation_jointMeasurable (S:Finset ℤ):
    Measurable (fun q:PathTime S=>actualLabOccupation S q.1 q.2):=by
  apply measurable_pi_iff.mpr
  intro x
  exact palmOccupation_variable_measurable (fun q:PathTime S=>envAt S q.1 q.2) (fun q=>x-tagPosition S q.1 q.2)
    (lineConfig_measurable.comp (asepFiniteRangeMarkedEnvRegularizationJointMeasurable (embeddedSupport S)))
    (measurable_const.sub (tagPosition_jointMeasurable S))
#print axioms tagPositionCount_measurable
#print axioms tagPosition_jointMeasurable
#print axioms actualLabOccupation_jointMeasurable
end
end ASEP1D

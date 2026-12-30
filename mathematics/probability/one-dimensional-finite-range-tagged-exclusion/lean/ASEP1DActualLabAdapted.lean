import ASEP1DActualLabJointMeasurable
import ASEP1DAmbientCoefficientAdapted
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
theorem tagPosition_adapted (S:Finset ℤ) (t:NNReal):
    @Measurable _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) _ (fun a=>tagPosition S a t):=by
  letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):=asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t
  exact (tagPositionCount_measurable S).comp (measurable_snd.comp (asepFiniteRangeMarkedNaturalPastEvaluation _ t t le_rfl))
theorem actualLabOccupation_adapted (S:Finset ℤ) (t:NNReal):
    @Measurable _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) _ (fun a=>actualLabOccupation S a t):=by
  letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):=asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t
  apply measurable_pi_iff.mpr
  intro x
  exact palmOccupation_variable_measurable (fun a=>envAt S a t) (fun a=>x-tagPosition S a t)
    (lineConfig_measurable.comp (measurable_fst.comp (asepFiniteRangeMarkedNaturalPastEvaluation _ t t le_rfl)))
    (measurable_const.sub (tagPosition_adapted S t))
theorem ordinaryJump_variable_measurable {α:Type*} [MeasurableSpace α] (η:α→ℤ→Bool) (u:α→ℤ) (w:ℤ) (hη:Measurable η) (hu:Measurable u):
    Measurable (fun a=>ordinaryJump (η a) (u a) (u a+w)):=by
  apply measurable_pi_iff.mpr;intro x
  unfold ordinaryJump
  exact Measurable.ite ((hu.add measurable_const) (measurableSet_singleton x)) measurable_const
    (Measurable.ite (hu (measurableSet_singleton x)) measurable_const ((measurable_pi_apply x).comp hη))
def labArrowCoefficient (S:Finset ℤ) (b w:ℤ) (F:(ℤ→Bool)→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=
  F (ordinaryJump (actualLabOccupation S a t) (tagPosition S a t+b) (tagPosition S a t+b+w))-F (actualLabOccupation S a t)
theorem labArrowCoefficient_adapted (S:Finset ℤ) (b w:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (t:NNReal):
    @StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) (fun a=>labArrowCoefficient S b w F a t):=by
  letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):=asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t
  exact ((hF.comp (ordinaryJump_variable_measurable _ _ w (actualLabOccupation_adapted S t) ((tagPosition_adapted S t).add measurable_const))).sub
    (hF.comp (actualLabOccupation_adapted S t))).stronglyMeasurable
theorem labArrowCoefficient_jointMeasurable (S:Finset ℤ) (b w:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    Measurable (fun q:PathTime S=>labArrowCoefficient S b w F q.1 q.2):=
  (hF.comp (ordinaryJump_variable_measurable _ _ w (actualLabOccupation_jointMeasurable S) ((tagPosition_jointMeasurable S).add measurable_const))).sub
    (hF.comp (actualLabOccupation_jointMeasurable S))
#print axioms ordinaryJump_variable_measurable
#print axioms tagPosition_adapted
#print axioms actualLabOccupation_adapted
#print axioms labArrowCoefficient_adapted
#print axioms labArrowCoefficient_jointMeasurable
end
end ASEP1D

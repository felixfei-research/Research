import ASEP1DLabTrajectoryIntegral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
def labForwardResidual (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:(ℤ→Bool)→ℝ) (s t:NNReal) (a:LabTrajectory):ℝ:=
  F (a t)-F (a s)-labTrajectoryIntegral s t (labEnvGenerator S p R L F) a
def labBackwardResidual (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:(ℤ→Bool)→ℝ) (s t:NNReal) (a:LabTrajectory):ℝ:=
  F (a s)-F (a t)-labTrajectoryIntegral s t (labEnvGenerator S (reversedLineRate p) R L F) a
theorem labForwardResidual_past (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F)
    (s t:NNReal) (hst:s≤t):
    @Measurable _ _ (labPast t) _ (labForwardResidual S p R L F s t):=by
  letI:MeasurableSpace LabTrajectory:=labPast t
  exact ((hF.comp (labPast_eval t t le_rfl)).sub (hF.comp (labPast_eval t s hst))).sub
    (labTrajectoryIntegral_past s t hst _ (labEnvGenerator_measurable S p R L F hF))
theorem labBackwardResidual_future (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F)
    (s t:NNReal) (hst:s≤t):
    @Measurable _ _ (labFuture s) _ (labBackwardResidual S p R L F s t):=by
  letI:MeasurableSpace LabTrajectory:=labFuture s
  exact ((hF.comp (labFuture_eval s s le_rfl)).sub (hF.comp (labFuture_eval s t hst))).sub
    (labTrajectoryIntegral_future s t hst _ (labEnvGenerator_measurable S (reversedLineRate p) R L F hF))
theorem labResidual_sum (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:(ℤ→Bool)→ℝ) (s t:NNReal) (a:LabTrajectory):
    labForwardResidual S p R L F s t a+labBackwardResidual S p R L F s t a=
    -(labTrajectoryIntegral s t (labEnvGenerator S p R L F) a+labTrajectoryIntegral s t (labEnvGenerator S (reversedLineRate p) R L F) a):=by
  unfold labForwardResidual labBackwardResidual
  ring
#print axioms labForwardResidual_past
#print axioms labBackwardResidual_future
#print axioms labResidual_sum
end
end ASEP1D

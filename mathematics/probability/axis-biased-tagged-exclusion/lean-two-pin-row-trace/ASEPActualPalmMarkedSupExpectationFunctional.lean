import ASEPActualPalmMarkedHistoryRegularizedExpectation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedSupFiniteMeasureIntegrable (μ:Measure ActualPalmMarkedState) [IsFiniteMeasure μ] (F:actualPalmMarkedSupClosure):
    Integrable (fun u=>F.1 u) μ:=Integrable.of_bound
  (actualPalmMarkedSupObservableMeasurable F).stronglyMeasurable.aestronglyMeasurable ‖F‖
  (Eventually.of_forall fun u=>lp.norm_apply_le_norm (by simp) F.1 u)

def actualPalmMarkedSupExpectationFunctional (μ:Measure ActualPalmMarkedState) [IsFiniteMeasure μ]:
    actualPalmMarkedSupClosure→L[ℂ]ℂ:=
  LinearMap.mkContinuous
    { toFun:=fun F=>∫u,F.1 u ∂μ
      map_add':=fun F G=>by
        change (∫u,F.1 u+G.1 u ∂μ)=_
        exact integral_add (actualPalmMarkedSupFiniteMeasureIntegrable μ F) (actualPalmMarkedSupFiniteMeasureIntegrable μ G)
      map_smul':=fun c F=>by
        change (∫u,c • F.1 u ∂μ)=c • ∫u,F.1 u ∂μ
        exact integral_smul c _ }
    (μ.real univ) (fun F=>by
      change ‖∫u,F.1 u ∂μ‖≤_
      exact (norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun u=>F.1 u) (C:=‖F‖) (Eventually.of_forall fun u=>lp.norm_apply_le_norm (by simp) F.1 u)).trans_eq (mul_comm _ _))

theorem actualPalmMarkedSupExpectationFunctionalApply (μ:Measure ActualPalmMarkedState) [IsFiniteMeasure μ]
    (F:actualPalmMarkedSupClosure):
    actualPalmMarkedSupExpectationFunctional μ F=∫u,F.1 u ∂μ:=rfl

theorem actualPalmMarkedSupExpectationFunctionalReal (μ:Measure ActualPalmMarkedState) [IsFiniteMeasure μ]
    (F:actualPalmMarkedSupClosure):
    (actualPalmMarkedSupExpectationFunctional μ F).re=∫u,(F.1 u).re ∂μ:=by
  rw [actualPalmMarkedSupExpectationFunctionalApply]
  exact (Complex.reCLM.integral_comp_comm (actualPalmMarkedSupFiniteMeasureIntegrable μ F)).symm

#print axioms actualPalmMarkedSupFiniteMeasureIntegrable
#print axioms actualPalmMarkedSupExpectationFunctional
#print axioms actualPalmMarkedSupExpectationFunctionalApply
#print axioms actualPalmMarkedSupExpectationFunctionalReal
end
end ASEPTwoPin

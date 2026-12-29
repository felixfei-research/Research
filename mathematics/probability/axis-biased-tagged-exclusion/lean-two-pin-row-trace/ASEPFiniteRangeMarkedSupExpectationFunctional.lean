import ASEPFiniteRangeMarkedHistoryRegularizedExpectation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedSupFiniteMeasureIntegrable (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedState D)) [IsFiniteMeasure μ] (F:asepFiniteRangeMarkedSupClosure D):
    Integrable (fun u=>F.1 u) μ:=Integrable.of_bound
  (asepFiniteRangeMarkedSupObservableMeasurable D F).stronglyMeasurable.aestronglyMeasurable ‖F‖
  (Eventually.of_forall fun u=>lp.norm_apply_le_norm (by simp) F.1 u)

def asepFiniteRangeMarkedSupExpectationFunctional (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedState D)) [IsFiniteMeasure μ]:
    (asepFiniteRangeMarkedSupClosure D)→L[ℂ]ℂ:=
  LinearMap.mkContinuous
    { toFun:=fun F=>∫u,F.1 u ∂μ
      map_add':=fun F G=>by
        change (∫u,F.1 u+G.1 u ∂μ)=_
        exact integral_add (asepFiniteRangeMarkedSupFiniteMeasureIntegrable D μ F) (asepFiniteRangeMarkedSupFiniteMeasureIntegrable D μ G)
      map_smul':=fun c F=>by
        change (∫u,c • F.1 u ∂μ)=c • ∫u,F.1 u ∂μ
        exact integral_smul c _ }
    (μ.real univ) (fun F=>by
      change ‖∫u,F.1 u ∂μ‖≤_
      exact (norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun u=>F.1 u) (C:=‖F‖) (Eventually.of_forall fun u=>lp.norm_apply_le_norm (by simp) F.1 u)).trans_eq (mul_comm _ _))

theorem asepFiniteRangeMarkedSupExpectationFunctionalApply (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedState D)) [IsFiniteMeasure μ]
    (F:asepFiniteRangeMarkedSupClosure D):
    asepFiniteRangeMarkedSupExpectationFunctional D μ F=∫u,F.1 u ∂μ:=rfl

theorem asepFiniteRangeMarkedSupExpectationFunctionalReal (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedState D)) [IsFiniteMeasure μ]
    (F:asepFiniteRangeMarkedSupClosure D):
    (asepFiniteRangeMarkedSupExpectationFunctional D μ F).re=∫u,(F.1 u).re ∂μ:=by
  rw [asepFiniteRangeMarkedSupExpectationFunctionalApply D]
  exact (Complex.reCLM.integral_comp_comm (asepFiniteRangeMarkedSupFiniteMeasureIntegrable D μ F)).symm

#print axioms asepFiniteRangeMarkedSupFiniteMeasureIntegrable
#print axioms asepFiniteRangeMarkedSupExpectationFunctional
#print axioms asepFiniteRangeMarkedSupExpectationFunctionalApply
#print axioms asepFiniteRangeMarkedSupExpectationFunctionalReal
end
end ASEPTwoPin

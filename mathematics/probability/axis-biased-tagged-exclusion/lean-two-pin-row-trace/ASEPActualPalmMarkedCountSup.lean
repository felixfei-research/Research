import ASEPActualPalmMarkedCountTaylor
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedCountSup (F:ActualPalmCountRegister→ℂ) (M:ℝ) (hM:∀c,‖F c‖≤M):actualPalmMarkedSupClosure:=
  ⟨actualPalmMarkedBoundedOf (fun z=>F z.2) M (fun z=>hM z.2),actualPalmMarkedSubmodule.le_topologicalClosure ⟨∅,fun _ _ _ _=>rfl⟩⟩

theorem actualPalmMarkedCountSupApply (F:ActualPalmCountRegister→ℂ) (M:ℝ) (hM:∀c,‖F c‖≤M) (u:ActualPalmMarkedState):
    (actualPalmMarkedCountSup F M hM).1 u=F u.2:=rfl


#print axioms actualPalmMarkedCountSupApply
end
end ASEPTwoPin

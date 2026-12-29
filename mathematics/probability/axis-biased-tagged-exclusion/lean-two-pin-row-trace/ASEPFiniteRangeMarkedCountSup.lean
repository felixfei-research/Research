import ASEPFiniteRangeMarkedCountGenerator
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedCountSup (D:Finset Site) (F:(ASEPFiniteRangeCountRegister D)→ℂ) (M:ℝ) (hM:∀c,‖F c‖≤M):(asepFiniteRangeMarkedSupClosure D):=
  ⟨asepFiniteRangeMarkedBoundedOf D (fun z=>F z.2) M (fun z=>hM z.2),(asepFiniteRangeMarkedSubmodule D).le_topologicalClosure ⟨∅,fun _ _ _ _=>rfl⟩⟩

theorem asepFiniteRangeMarkedCountSupApply (D:Finset Site) (F:(ASEPFiniteRangeCountRegister D)→ℂ) (M:ℝ) (hM:∀c,‖F c‖≤M) (u:(ASEPFiniteRangeMarkedState D)):
    (asepFiniteRangeMarkedCountSup D F M hM).1 u=F u.2:=rfl


#print axioms asepFiniteRangeMarkedCountSupApply
end
end ASEPTwoPin

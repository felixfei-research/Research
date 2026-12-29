import ASEPFiniteRangeNearestGraphExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 1200

def asepFiniteRangeNearestGraphInclusion (ρ:ℝ) (p:Site→ℝ):
    (actualPalmCylinderGraph ρ (fun i=>p (asepFiniteRangeDirection i))).topologicalClosure→ₗ[ℂ]
      (asepFiniteRangeCylinderGraph ρ asepFiniteRangeUnitSupport p).topologicalClosure:=
  Submodule.inclusion (by rw [asepFiniteRangeNearestCylinderGraphExact])

#print axioms asepFiniteRangeNearestGraphInclusion
end
end ASEPTwoPin

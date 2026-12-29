import ASEPFiniteRangeActualFullDualUnique
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem asepFiniteRangeNearestGeneratorLpExact (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):
    asepFiniteRangeCylinderGeneratorLp ρ asepFiniteRangeUnitSupport p V g hG=
      actualPalmCylinderGeneratorLp ρ (fun i=>p (asepFiniteRangeDirection i)) V g hG:=by
  apply lp.ext
  funext B
  exact congrFun (asepFiniteRangeGeneratorNearestExact ρ p V g) B

theorem asepFiniteRangeNearestCylinderGraphExact (ρ:ℝ) (p:Site→ℝ):
    asepFiniteRangeCylinderGraph ρ asepFiniteRangeUnitSupport p=
      actualPalmCylinderGraph ρ (fun i=>p (asepFiniteRangeDirection i)):=by
  unfold asepFiniteRangeCylinderGraph actualPalmCylinderGraph
  congr 1
  ext z
  simp only [Set.mem_setOf_eq,asepFiniteRangeNearestGeneratorLpExact]

theorem asepFiniteRangeNearestClosedGraphExact (ρ:ℝ) (p:Site→ℝ):
    asepFiniteRangeClosedGeneratorGraph ρ asepFiniteRangeUnitSupport p=
      (actualPalmCylinderGraph ρ (fun i=>p (asepFiniteRangeDirection i))).topologicalClosure:=by
  unfold asepFiniteRangeClosedGeneratorGraph
  rw [asepFiniteRangeNearestCylinderGraphExact]

#print axioms asepFiniteRangeNearestGeneratorLpExact
#print axioms asepFiniteRangeNearestCylinderGraphExact
#print axioms asepFiniteRangeNearestClosedGraphExact
end
end ASEPTwoPin

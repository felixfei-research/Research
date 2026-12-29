import ASEPActualPalmNorthPureSkewGeometry
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmFullPureSkewDecomposition (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (B:Finset Site):
    let E:=fun a b=>actualPureSkewConnector ρ a b g B
    (actualPalmCylinderGenerator ρ p V g B-actualPalmCylinderReflectedGenerator ρ p V g B)/2=
      (((p 0-p 1:ℝ):ℂ)/2)*((∑'a:Site,E a (a+(1,0)))+actualPalmRemovedConnectorAnchor ρ .horizontalForward g B)+
      (((p 2-p 3:ℝ):ℂ)/2)*((∑'a:Site,E a (a+(0,1)))+actualPalmRemovedConnectorAnchor ρ .verticalForward g B+
        (∑'j:ℕ,(actualDegreeOneStripLowerCycle E j+actualDegreeOneStripUpperCycle E j-actualDegreeOneStripPlaquette E j))-
        actualDegreeOneStripEndpoint E):=by
  intro E
  have hx:=actualPalmHorizontalCylinderSkewDecomposition ρ V g hG B
  have hy:=actualPalmVerticalCylinderSkewDecomposition ρ V g hG B
  change _=(∑'a:Site,E a (a+(0,1)))+actualPalmRemovedConnectorAnchor ρ .verticalForward g B+
    (∑'j:ℕ,(actualDegreeOneStripLowerCycle E j+actualDegreeOneStripUpperCycle E j-actualDegreeOneStripPlaquette E j))-
    actualDegreeOneStripEndpoint E at hy
  unfold actualPalmCylinderGenerator actualPalmCylinderReflectedGenerator
  rw [Fin.sum_univ_four,Fin.sum_univ_four]
  change (((p 0:ℂ)*actualPalmDirectionGenerator ρ V .horizontalForward g B+
    (p 1:ℂ)*actualPalmDirectionGenerator ρ V .horizontalReverse g B+
    (p 2:ℂ)*actualPalmDirectionGenerator ρ V .verticalForward g B+
    (p 3:ℂ)*actualPalmDirectionGenerator ρ V .verticalReverse g B)-
    ((p 0:ℂ)*actualPalmDirectionGenerator ρ V .horizontalReverse g B+
    (p 1:ℂ)*actualPalmDirectionGenerator ρ V .horizontalForward g B+
    (p 2:ℂ)*actualPalmDirectionGenerator ρ V .verticalReverse g B+
    (p 3:ℂ)*actualPalmDirectionGenerator ρ V .verticalForward g B))/2=_
  change _=(∑'a:Site,E a (a+(1,0)))+actualPalmRemovedConnectorAnchor ρ .horizontalForward g B at hx
  rw [←hx,←hy]
  push_cast
  ring

#print axioms actualPalmFullPureSkewDecomposition
end
end ASEPTwoPin

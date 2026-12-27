import ScottIonicFiberMap
import ScottCurriedCoefficientGraph

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "G" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space (k+3)))
local notation "F" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "P" => Lp (SpinSpace (n+1) s) 2 (Measure.prod (volume:Measure (Space (k+3))) (volume:Measure (Space 3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
set_option maxHeartbeats 2000000

theorem curried_ionic_tag_kinetic_graph (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(t:Fin s)(u:(A).domain):
    (curriedIonicFieldMap e idx t (u:L),curriedIonicFieldMap e idx t (componentOnFull (selectedTagIndices e) u))∈
      (actualFreeKinetic (H:=fermionicSector (s:=s) idx) (d:=3)).graph:=
  physical_curried_coefficient_graph e (spinIonicFiberMap idx t) u


end
end ScottKinetic
#print axioms ScottKinetic.curried_ionic_tag_kinetic_graph

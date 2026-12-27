import ScottCurriedIonicTagGraph

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {X Y:Type*}[NormedAddCommGroup X][NormedAddCommGroup Y]
    [NormedSpace ℂ X][NormedSpace ℂ Y]

/-- Mapping the four L² fields and using an actual graph relation
produces the single corresponding kinetic equation on its graph domain. -/
theorem map_four_field_graph_equation (U:X→L[ℂ] Y)(B:Y→ₗ.[ℂ] Y)
    (v w x y z:X)(h:w+x+y+z=0)(hg:(U v,U w)∈B.graph):
    ∃ q:B.domain,(q:Y)=U v ∧ B q+U x+U y+U z=0:=by
  have h4:U w+U x+U y+U z=0:=by
    simpa only [map_add,map_zero] using (congrArg U h)
  obtain ⟨q,hq,hK⟩:=B.mem_graph_iff.mp hg
  exact ⟨q,hq,(congrArg (fun j:Y=>j+U x+U y+U z) hK).trans h4⟩

end
end ScottKinetic
#print axioms ScottKinetic.map_four_field_graph_equation

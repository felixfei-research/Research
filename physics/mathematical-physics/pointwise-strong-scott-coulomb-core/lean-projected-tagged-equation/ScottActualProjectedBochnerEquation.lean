import ScottMapGraphEquation
import ScottActualBochnerTaggedEquation

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
set_option maxHeartbeats 1500000

/-- The actual spin-resolved curried Bochner kinetic equation, on the
true ionic fermionic Hilbert space. Spectator offset graph identification
is given by curried_ionic_offset_graph_ae. -/
theorem actual_projected_bochner_tagged_equation (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(a E:ℝ)(t:Fin s)
    (u:(scaledMolecularHamiltonian (s:=s) (tagProductIndex e idx) R Z a).domain)
    (he:scaledMolecularHamiltonian (tagProductIndex e idx) R Z a u=(E:ℂ) • (u:L)):
    let U:=curriedIonicFieldMap e idx t
    let B:=actualFreeKinetic (H:=fermionicSector (s:=s) idx) (d:=3)
    ∃ v:B.domain,(v:Lp (fermionicSector (s:=s) idx) 2 (volume:Measure (Space 3)))=U (u:L) ∧
      B v+U (taggedSpectatorOffsetField e idx R Z a E u)+U (actualTagNuclearMap e R Z a u)+
        U (actualTagRepulsionMap e idx a u)=0:=by
  intro U B
  let x:L:=taggedSpectatorOffsetField e idx R Z a E u
  let y:L:=actualTagNuclearMap e R Z a u
  let z:L:=actualTagRepulsionMap e idx a u
  let w:L:=componentOnFull (selectedTagIndices e) u
  have h:w+x+y+z=0:=actual_tagged_l2_equation e idx R Z a E u he
  have hg:(U (u:L),U w)∈B.graph:=curried_ionic_tag_kinetic_graph e idx t u
  exact map_four_field_graph_equation U B (u:L) w x y z h hg

end
end ScottKinetic
#print axioms ScottKinetic.actual_projected_bochner_tagged_equation

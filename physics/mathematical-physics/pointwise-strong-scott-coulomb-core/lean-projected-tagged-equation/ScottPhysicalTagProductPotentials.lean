import ScottIonicFiberMap

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "G" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space (k+3)))
local notation "F" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
set_option maxHeartbeats 2100000

theorem tag_nuclear_product_ae (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    (a:ℝ)(u:(A).domain):
    let J:=physicalCoordinateUnitary (H:=SpinSpace (n+1) s) e
    ∀ᵐ z ∂(volume:Measure (Space (k+3))).prod (volume:Measure (Space 3)),
      J (actualTagNuclearMap e R Z a u) z=(a*remoteNuclear R Z z.2) • J (u:L) z:=by
  intro J
  filter_upwards [physical_coordinate_unitary_ae e (u:L),physical_coordinate_unitary_ae e (actualTagNuclearMap e R Z a u),
    (physical_coordinate_split_measure e).symm.quasiMeasurePreserving.ae_eq_comp (actual_tag_nuclear_ae e R Z a u)] with z h1 h2 h3
  change J (u:L) z=(u:L) (sliceEmbed e z.1 z.2) at h1
  change J (actualTagNuclearMap e R Z a u) z=actualTagNuclearMap e R Z a u (sliceEmbed e z.1 z.2) at h2
  change actualTagNuclearMap e R Z a u (sliceEmbed e z.1 z.2)=(a*remoteNuclear R Z
    (physicalCoordinateSplit e (sliceEmbed e z.1 z.2)).2) • (u:L) (sliceEmbed e z.1 z.2) at h3
  rw [h2,h3,h1,show physicalCoordinateSplit e (sliceEmbed e z.1 z.2)=z from (physicalCoordinateSplit e).apply_symm_apply z]

theorem tag_repulsion_product_ae (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)(idx:Fin (k+3)≃Fin n×Fin 3)
    (a:ℝ)(u:(A).domain):
    let J:=physicalCoordinateUnitary (H:=SpinSpace (n+1) s) e
    ∀ᵐ z ∂(volume:Measure (Space (k+3))).prod (volume:Measure (Space 3)),
      J (actualTagRepulsionMap e idx a u) z=(a*remoteRepulsion idx z.1 z.2) • J (u:L) z:=by
  intro J
  filter_upwards [physical_coordinate_unitary_ae e (u:L),physical_coordinate_unitary_ae e (actualTagRepulsionMap e idx a u),
    (physical_coordinate_split_measure e).symm.quasiMeasurePreserving.ae_eq_comp (actual_tag_repulsion_ae e idx a u)] with z h1 h2 h3
  change J (u:L) z=(u:L) (sliceEmbed e z.1 z.2) at h1
  change J (actualTagRepulsionMap e idx a u) z=actualTagRepulsionMap e idx a u (sliceEmbed e z.1 z.2) at h2
  change actualTagRepulsionMap e idx a u (sliceEmbed e z.1 z.2)=(a*remoteRepulsion idx
    (physicalCoordinateSplit e (sliceEmbed e z.1 z.2)).1 (physicalCoordinateSplit e (sliceEmbed e z.1 z.2)).2) •
      (u:L) (sliceEmbed e z.1 z.2) at h3
  rw [h2,h3,h1,show physicalCoordinateSplit e (sliceEmbed e z.1 z.2)=z from (physicalCoordinateSplit e).apply_symm_apply z]


end
end ScottKinetic
#print axioms ScottKinetic.tag_nuclear_product_ae
#print axioms ScottKinetic.tag_repulsion_product_ae

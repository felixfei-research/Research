import ScottActualScaledIonicOffset

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
set_option maxHeartbeats 1500000

/-- Under the exact physical coordinate unitary, the actual spectator
potential acts by the literal ionic potential in the spectator variables
and the actual offset field decomposes pointwise almost everywhere. -/
theorem spectator_product_fields_ae (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(a E:ℝ)(u:(A).domain):
    let J:=physicalCoordinateUnitary (H:=SpinSpace (n+1) s) e
    let U:=J (u:L)
    let T:=J (componentOnFull (spectatorIndices e) u)
    let V:=J (actualSpectatorPotentialMap e idx R Z a u)
    let O:=J (taggedSpectatorOffsetField e idx R Z a E u)
    ∀ᵐ z ∂(volume:Measure (Space (k+3))).prod (volume:Measure (Space 3)),
      V z=(a*molecularPotential idx R Z z.1) • U z ∧
        O z=T z+V z-(E:ℂ) • U z:=by
  intro J U T V O
  have hV:=actual_spectator_potential_ae e idx R Z a u
  have h1:=physical_coordinate_unitary_ae e (actualSpectatorPotentialMap e idx R Z a u)
  have h2:=physical_coordinate_unitary_ae e (u:L)
  have h3:=(physical_coordinate_split_measure e).symm.quasiMeasurePreserving.ae_eq_comp hV
  have hO:O=T+V-(E:ℂ) • U:=by
    change J (componentOnFull (spectatorIndices e) u+actualSpectatorPotentialMap e idx R Z a u-(E:ℂ) • (u:L))=_
    rw [map_sub,map_add,map_smul]
  rw [hO]
  filter_upwards [h1,h2,h3,Lp.coeFn_sub (T+V) ((E:ℂ) • U),Lp.coeFn_add T V,Lp.coeFn_smul (E:ℂ) U] with z h1 h2 h3 h4 h5 h6
  constructor
  · change V z=(a*molecularPotential idx R Z z.1) • U z
    rw [h1,h2]
    change actualSpectatorPotentialMap e idx R Z a u (sliceEmbed e z.1 z.2)=
      (a*molecularPotential idx R Z (physicalCoordinateSplit e (sliceEmbed e z.1 z.2)).1) • (u:L) (sliceEmbed e z.1 z.2) at h3
    change actualSpectatorPotentialMap e idx R Z a u (sliceEmbed e z.1 z.2)=_
    rw [h3,show physicalCoordinateSplit e (sliceEmbed e z.1 z.2)=z from (physicalCoordinateSplit e).apply_symm_apply z]
    rfl

  · rw [h4,Pi.sub_apply,h5,Pi.add_apply,h6,Pi.smul_apply]

end
end ScottKinetic
#print axioms ScottKinetic.spectator_product_fields_ae

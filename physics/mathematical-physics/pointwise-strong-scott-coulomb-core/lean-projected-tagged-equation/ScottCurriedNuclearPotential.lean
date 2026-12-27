import ScottCurryScalarMultiplier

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

/-- The curried nuclear term in the actual ionic Hilbert space is
precisely multiplication by the tag-only scalar potential. -/
theorem curried_tag_nuclear_ae (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)(idx:Fin (k+3)≃Fin n×Fin 3)
    (R:Fin M→Space 3)(Z:Fin M→ℝ)(a:ℝ)(t:Fin s)(u:(A).domain):
    ∀ᵐ x ∂(volume:Measure (Space 3)),
      curriedIonicFieldMap e idx t (actualTagNuclearMap e R Z a u) x=
      (a*remoteNuclear R Z x) • curriedIonicFieldMap e idx t (u:L) x:=by
  let J:=physicalCoordinateUnitary (H:=SpinSpace (n+1) s) e
  let U:=J (u:L)
  let V:=J (actualTagNuclearMap e R Z a u)
  let S:=spinIonicFiberMap idx t
  let g:=curriedIonicFieldMap e idx t (u:L)
  let h:=curriedIonicFieldMap e idx t (actualTagNuclearMap e R Z a u)
  exact curried_scalar_multiplier S U V (fun x=>a*remoteNuclear R Z x) g h
    (tag_nuclear_product_ae e R Z a u) (curried_ionic_field_ae e idx t (u:L))
    (curried_ionic_field_ae e idx t (actualTagNuclearMap e R Z a u))

end
end ScottKinetic
#print axioms ScottKinetic.curried_tag_nuclear_ae

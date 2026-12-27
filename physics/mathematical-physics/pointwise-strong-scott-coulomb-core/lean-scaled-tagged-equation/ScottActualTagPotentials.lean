import ScottTaggedKineticPartition

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
set_option maxHeartbeats 1700000

def actualTagNuclearMap (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (R:Fin M→Space 3)(Z:Fin M→ℝ)(a:ℝ):(A).domain→ₗ[ℂ] L:=
  cartesianTotalPotential (fun _:Fin M=>e) (fun j _=>R j) (fun _=>measurable_const) (fun j=>a*(-Z j))

def actualTagRepulsionMap (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(a:ℝ):(A).domain→ₗ[ℂ] L:=
  cartesianTotalPotential (fun _:Fin n=>e) (fun j y=>electronPosition idx y j)
    (electron_position_measurable idx) (fun _=>a)

theorem tag_nuclear_weight_exact (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (R:Fin M→Space 3)(Z:Fin M→ℝ)(a:ℝ)(x:Space ((k+3)+3)):
    cartesianTotalWeight (fun _:Fin M=>e) (fun j _=>R j) (fun j=>a*(-Z j)) x=
      a*remoteNuclear R Z (physicalCoordinateSplit e x).2:=by
  unfold cartesianTotalWeight remoteNuclear cartesianCoulombWeight
  simp only [mul_assoc,Finset.mul_sum]

theorem tag_repulsion_weight_exact (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(a:ℝ)(x:Space ((k+3)+3)):
    cartesianTotalWeight (fun _:Fin n=>e) (fun j y=>electronPosition idx y j) (fun _=>a) x=
      a*remoteRepulsion idx (physicalCoordinateSplit e x).1 (physicalCoordinateSplit e x).2:=by
  unfold cartesianTotalWeight remoteRepulsion cartesianCoulombWeight
  rw [Finset.mul_sum]

theorem actual_tag_nuclear_ae (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (R:Fin M→Space 3)(Z:Fin M→ℝ)(a:ℝ)(u:(A).domain):
    actualTagNuclearMap e R Z a u=ᵐ[volume]
      (fun x=>(a*remoteNuclear R Z (physicalCoordinateSplit e x).2) • (u:L) x):=by
  have h:=cartesian_total_potential_ae (fun _:Fin M=>e) (fun j _=>R j) (fun _=>measurable_const) (fun j=>a*(-Z j)) u
  filter_upwards [h] with x hx
  change actualTagNuclearMap e R Z a u x=
      cartesianTotalWeight (fun _:Fin M=>e) (fun j _=>R j) (fun j=>a*(-Z j)) x • (u:L) x at hx
  rw [hx,tag_nuclear_weight_exact]

/-- The actual interacting repulsive tag potential belongs to L² on the
entire true H² domain, including pair coincidence singularities. -/
theorem actual_tag_repulsion_ae (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(a:ℝ)(u:(A).domain):
    actualTagRepulsionMap e idx a u=ᵐ[volume]
      (fun x=>(a*remoteRepulsion idx (physicalCoordinateSplit e x).1 (physicalCoordinateSplit e x).2) • (u:L) x):=by
  have h:=cartesian_total_potential_ae (fun _:Fin n=>e) (fun j y=>electronPosition idx y j)
     (electron_position_measurable idx) (fun _=>a) u
  filter_upwards [h] with x hx
  change actualTagRepulsionMap e idx a u x=
      cartesianTotalWeight (fun _:Fin n=>e) (fun j y=>electronPosition idx y j) (fun _=>a) x • (u:L) x at hx
  rw [hx,tag_repulsion_weight_exact]

def actualSpectatorPotentialMap (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(a:ℝ):(A).domain→ₗ[ℂ] L:=
  molecularPotentialMap (tagProductIndex e idx) R Z a-actualTagNuclearMap e R Z a-actualTagRepulsionMap e idx a

theorem actual_spectator_potential_ae (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(a:ℝ)(u:(A).domain):
    actualSpectatorPotentialMap e idx R Z a u=ᵐ[volume]
      (fun x=>(a*molecularPotential idx R Z (physicalCoordinateSplit e x).1) • (u:L) x):=by
  let P:=molecularPotentialMap (s:=s) (tagProductIndex e idx) R Z a u
  let V:=actualTagNuclearMap (s:=s) e R Z a u
  let W:=actualTagRepulsionMap (s:=s) e idx a u
  filter_upwards [Lp.coeFn_sub (P-V) W,Lp.coeFn_sub P V,
    molecular_potential_map_ae (tagProductIndex e idx) R Z a u,actual_tag_nuclear_ae e R Z a u,
    actual_tag_repulsion_ae e idx a u] with x h0 h1 h2 h3 h4
  change (P-V-W) x=_
  rw [h0,Pi.sub_apply,h1,Pi.sub_apply,h2,h3,h4,←sub_smul,←sub_smul,tagged_product_potential_split]
  congr 1
  ring

/-- The actual tag/spectator Coulomb decomposition has all three terms
in L², given the true molecular domain rather than an assumed product
graph for the singular weights. -/
theorem tagged_potentials_sum (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(a:ℝ)(u:(A).domain):
    actualSpectatorPotentialMap e idx R Z a u+actualTagNuclearMap e R Z a u+actualTagRepulsionMap e idx a u=
      molecularPotentialMap (tagProductIndex e idx) R Z a u:=by
  unfold actualSpectatorPotentialMap
  simp only [LinearMap.sub_apply]
  abel

end
end ScottKinetic
#print axioms ScottKinetic.actual_tag_nuclear_ae
#print axioms ScottKinetic.actual_tag_repulsion_ae
#print axioms ScottKinetic.actual_spectator_potential_ae
#print axioms ScottKinetic.tagged_potentials_sum

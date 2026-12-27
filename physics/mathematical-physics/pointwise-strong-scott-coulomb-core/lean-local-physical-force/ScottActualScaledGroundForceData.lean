import ScottActualForceGraphExists
import ScottCurriedNuclearPotential

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
set_option maxHeartbeats 1500000

/-- Genuine scaled physical eigenstate provides the actual positive
uncut Bochner graph input to local force and Caccioppoli, including
the nonnegative ionic and repulsion pairings. -/
theorem actual_scaled_ground_uncut_force_data (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(hZ:∀ j,0≤Z j)(t:Fin s)
    {a:ℝ}(ha:0<a)(p:Space 3)(E:ℝ)
    (hE:∀ q:(molecularHamiltonian (s:=s) (tagProductIndex e idx) R Z).domain,
      (q:L)∈fermionicSector (tagProductIndex e idx)→‖(q:L)‖=1→
      E≤(⟪(q:L),molecularHamiltonian (tagProductIndex e idx) R Z q⟫_ℂ).re)
    (u:(scaledMolecularHamiltonian (s:=s) (tagProductIndex e idx) (scaledNuclei R a p) Z a).domain)
    (hu:(u:L)∈fermionicSector (tagProductIndex e idx))
    (he:scaledMolecularHamiltonian (tagProductIndex e idx) (scaledNuclei R a p) Z a u=
      ((a^2*E:ℝ):ℂ) • (u:L)):
    let J:=curriedIonicFieldMap e idx t
    ActualForceGraphData (J (u:L))
      (J (taggedSpectatorOffsetField e idx (scaledNuclei R a p) Z a (a^2*E) u))
      (J (actualTagRepulsionMap e idx a u))
      (ScottFourier.tagNuclearPotential (fun j=>a*Z j) (scaledNuclei R a p)):=by
  intro J
  let U:=J (u:L)
  let O:=J (taggedSpectatorOffsetField e idx (scaledNuclei R a p) Z a (a^2*E) u)
  let W:=J (actualTagRepulsionMap e idx a u)
  let N:=J (actualTagNuclearMap e (scaledNuclei R a p) Z a u)
  let V:=ScottFourier.tagNuclearPotential (fun j=>a*Z j) (scaledNuclei R a p)
  have heq:=actual_projected_bochner_tagged_equation e idx (scaledNuclei R a p) Z a (a^2*E) t u he
  have hN:∀ᵐ x ∂(volume:Measure (Space 3)),N x=(-V x) • U x:=
    (curried_tag_nuclear_ae e idx (scaledNuclei R a p) Z a t u).mono (fun x hx=>
      hx.trans (congrArg (fun b:ℝ=>b • U x) (scaled_nuclear_scalar_eq (scaledNuclei R a p) Z a x)))
  have hO:=actual_curried_offset_nonneg e idx R Z hZ t ha p E hE u hu
  have hW:=actual_curried_repulsion_nonneg e idx a ha.le t u hu
  exact actual_force_graph_from_exists U O N W V heq hN hO hW

end
end ScottKinetic
#print axioms ScottKinetic.actual_scaled_ground_uncut_force_data

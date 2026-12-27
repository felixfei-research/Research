import ScottActualFiberConvergence

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
set_option maxHeartbeats 1800000

def taggedSpectatorOffsetField (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(a E:ℝ)(u:(A).domain):L:=
  componentOnFull (spectatorIndices e) u+actualSpectatorPotentialMap e idx R Z a u-(E:ℂ) • (u:L)

/-- The actual full molecular eigen-equation splits into four actual L²
fields: tag kinetic, spectator offset, nuclear tag potential, and
repulsive tag potential. Each singular term is already an actual L²
element on the true ambient H² graph. The fibre-domain interpretation
of the spectator offset is a separate assertion. -/
theorem actual_tagged_l2_equation (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(a E:ℝ)
    (u:(scaledMolecularHamiltonian (s:=s) (tagProductIndex e idx) R Z a).domain)
    (he:scaledMolecularHamiltonian (tagProductIndex e idx) R Z a u=(E:ℂ) • (u:L)):
    componentOnFull (selectedTagIndices e) u+
      taggedSpectatorOffsetField e idx R Z a E u+actualTagNuclearMap e R Z a u+
        actualTagRepulsionMap e idx a u=0:=by
  rw [scaled_molecular_hamiltonian_apply] at he
  rw [←actual_tagged_kinetic_partition e u,←tagged_potentials_sum e idx R Z a u] at he
  unfold taggedSpectatorOffsetField
  calc
    _=(componentOnFull (selectedTagIndices e) u+componentOnFull (spectatorIndices e) u)+
      (actualSpectatorPotentialMap e idx R Z a u+actualTagNuclearMap e R Z a u+actualTagRepulsionMap e idx a u)-(E:ℂ) • (u:L):=by abel
    _=0:=by rw [he,sub_self]

/-- Applied directly to a physical antisymmetric eigenvector, the jointly
scaled L² tag equation has the actual translated nuclear positions,
coefficient a of each Coulomb term, and scaled energy a² E. -/
theorem physical_scaled_tagged_l2_equation (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    {a:ℝ}(ha:0<a)(p:Space 3)(E:ℝ)
    (u:(fermionicMolecularHamiltonian (s:=s) (tagProductIndex e idx) R Z).domain)
    (he:fermionicMolecularHamiltonian (tagProductIndex e idx) R Z u=
      (E:ℂ) • (u:fermionicSector (s:=s) (tagProductIndex e idx))):
    ∃ v:(scaledMolecularHamiltonian (s:=s) (tagProductIndex e idx) (scaledNuclei R a p) Z a).domain,
      (v:L)=affineL2Unitary ha (commonMolecularCenter (tagProductIndex e idx) p)
        ((u:fermionicSector (s:=s) (tagProductIndex e idx)):L) ∧
      (v:L)∈fermionicSector (tagProductIndex e idx) ∧
      componentOnFull (selectedTagIndices e) v+
        taggedSpectatorOffsetField e idx (scaledNuclei R a p) Z a (a^2*E) v+
        actualTagNuclearMap e (scaledNuclei R a p) Z a v+
        actualTagRepulsionMap e idx a v=0:=by
  obtain ⟨v,hv,hva,hve⟩:=actual_scaled_fermionic_eigenvector (tagProductIndex e idx) R Z ha p E u he
  refine ⟨v,hv,hva,?_⟩
  exact actual_tagged_l2_equation e idx (scaledNuclei R a p) Z a (a^2*E) v (by simpa only [Complex.ofReal_mul,Complex.ofReal_pow] using hve)

end
end ScottKinetic
#print axioms ScottKinetic.actual_tagged_l2_equation
#print axioms ScottKinetic.physical_scaled_tagged_l2_equation

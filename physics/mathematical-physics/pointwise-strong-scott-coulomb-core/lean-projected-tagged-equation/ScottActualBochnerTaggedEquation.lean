import ScottCurriedTagGraphMap

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "G" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space (k+3)))
local notation "T" => Lp G 2 (volume:Measure (Space 3))
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
local notation "B" => actualFreeKinetic (H:=G) (d:=3)
set_option maxHeartbeats 1500000

/-- The exact scaled physical four-term tagged equation in the ambient
Bochner L² spectator Hilbert space, together with the actual negative
tag-Laplacian graph in that very space. The spin-resolved shifted ionic
graph of its spectator offset is supplied by the separate proved
almost-everywhere fibre theorem. -/
theorem actual_bochner_tagged_equation (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(a E:ℝ)
    (u:(scaledMolecularHamiltonian (s:=s) (tagProductIndex e idx) R Z a).domain)
    (he:scaledMolecularHamiltonian (tagProductIndex e idx) R Z a u=(E:ℂ) • (u:L)):
    let U:=physicalTaggedCurry (H:=SpinSpace (n+1) s) e
    ∃ v:(B).domain,(v:T)=U (u:L) ∧
      B v+U (taggedSpectatorOffsetField e idx R Z a E u)+U (actualTagNuclearMap e R Z a u)+
      U (actualTagRepulsionMap e idx a u)=0:=by
  intro U
  let x:L:=taggedSpectatorOffsetField e idx R Z a E u
  let y:L:=actualTagNuclearMap e R Z a u
  let z:L:=actualTagRepulsionMap e idx a u
  have h:componentOnFull (selectedTagIndices e) u+x+y+z=0:=
    actual_tagged_l2_equation e idx R Z a E u he
  exact physical_tagged_curry_four_equation e u x y z h

theorem actual_physical_bochner_tagged_equation (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    {a:ℝ}(ha:0<a)(p:Space 3)(E:ℝ)
    (u:(fermionicMolecularHamiltonian (s:=s) (tagProductIndex e idx) R Z).domain)
    (he:fermionicMolecularHamiltonian (tagProductIndex e idx) R Z u=
      (E:ℂ) • (u:fermionicSector (s:=s) (tagProductIndex e idx))):
    let U:=physicalTaggedCurry (H:=SpinSpace (n+1) s) e
    ∃ q:(scaledMolecularHamiltonian (s:=s) (tagProductIndex e idx) (scaledNuclei R a p) Z a).domain,
      (q:L)=affineL2Unitary ha (commonMolecularCenter (tagProductIndex e idx) p)
        ((u:fermionicSector (s:=s) (tagProductIndex e idx)):L) ∧
      (q:L)∈fermionicSector (tagProductIndex e idx) ∧
      ∃ v:(B).domain,(v:T)=U (q:L) ∧
        B v+U (taggedSpectatorOffsetField e idx (scaledNuclei R a p) Z a (a^2*E) q)+
          U (actualTagNuclearMap e (scaledNuclei R a p) Z a q)+U (actualTagRepulsionMap e idx a q)=0:=by
  intro U
  obtain ⟨q,hq,hqa,hqe⟩:=actual_scaled_fermionic_eigenvector (tagProductIndex e idx) R Z ha p E u he
  refine ⟨q,hq,hqa,?_⟩
  exact actual_bochner_tagged_equation e idx (scaledNuclei R a p) Z a (a^2*E) q
    (by simpa only [Complex.ofReal_mul,Complex.ofReal_pow] using hqe)

end
end ScottKinetic
#print axioms ScottKinetic.actual_bochner_tagged_equation
#print axioms ScottKinetic.actual_physical_bochner_tagged_equation

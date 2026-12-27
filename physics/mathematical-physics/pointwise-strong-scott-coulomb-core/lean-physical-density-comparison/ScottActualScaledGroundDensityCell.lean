import ScottActualScaledGroundCutoffEnergy
import ScottGraphCutoffSpectralCell
import ScottContinuousDensityScaling
import ScottCutoffCompactGraph

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
set_option maxHeartbeats 1800000

/-- Actual local H² tag Laplacian estimate for a jointly scaled
physical fermionic ground eigenstate. Both actual ionic and singular
Coulomb repulsion cross terms are nonnegative; all local graph and
force approximations are derived, not supplied independently. -/
theorem actual_scaled_ground_density_cell (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(hZ:∀ j,0≤Z j)(t:Fin s)
    {a:ℝ}(ha:0<a)(p:Space 3)(E:ℝ)
    (hE:∀ q:(molecularHamiltonian (s:=s) (tagProductIndex e idx) R Z).domain,
      (q:L)∈fermionicSector (tagProductIndex e idx)→‖(q:L)‖=1→
      E≤(⟪(q:L),molecularHamiltonian (tagProductIndex e idx) R Z q⟫_ℂ).re)
    (u:(scaledMolecularHamiltonian (s:=s) (tagProductIndex e idx) (scaledNuclei R a p) Z a).domain)
    (hu:(u:L)∈fermionicSector (tagProductIndex e idx))
    (he:scaledMolecularHamiltonian (tagProductIndex e idx) (scaledNuclei R a p) Z a u=
      ((a^2*E:ℝ):ℂ) • (u:L))
    (b₁ b₂:Space 3→ℝ)(hb₂Inf:ContDiff ℝ ∞s b₂){D₁ D₂ C L₁ L₂:ℝ}
    (hb₁:ScottFourier.TagCutoff b₁ D₁)(hb₂:ScottFourier.TagCutoff b₂ D₂)
    (hC:0≤C)(hL₁:0≤L₁)(hL₂:0≤L₂)
    (hn:ScottFourier.NestedDerivativeCutoffs b₁ b₂)
    (hL₁B:∀ x,|ScottFourier.tagLaplacian b₁ x|≤L₁)
    (hL₂B:∀ x,|ScottFourier.tagLaplacian b₂ x|≤L₂)
    (hLs:∀ x,x∉ball (0:Space 3) 4→ScottFourier.tagLaplacian b₂ x=0)
    (hOne:∀ x∈ball (0:Space 3) 1,b₂ x=1)
    (hCoulomb:(∑ j,a*Z j)≤C ∨ ∀ x∈ball (0:Space 3) 4,
      |ScottFourier.tagNuclearPotential (fun j=>a*Z j) (scaledNuclei R a p) x|≤C):
    let U:=curriedIonicFieldMap e idx t (u:L)
    letI:InnerProductSpace ℝ (fermionicSector (s:=s) idx):=InnerProductSpace.complexToReal
    let d:=fun x=>‖actualTagContinuousRep (actualIonicTagDom e idx t ⟨(u:L),u.property⟩) x‖^2
    ScottActual.SpectralDensityCell (E:=fermionicSector (s:=s) idx) d
      (max 1 (ScottFourier.tagUniformForceCoeff C D₁ D₂ L₂)) (ScottFourier.tagLocalMass U):=by
  intro U
  dsimp only
  letI:InnerProductSpace ℝ (fermionicSector (s:=s) idx):=InnerProductSpace.complexToReal
  obtain ⟨Tb,seq,hGb,hMass,hEnergy⟩:=
    actual_scaled_ground_cutoff_energy e idx R Z hZ t ha p E hE u hu he b₁ b₂ hb₂Inf
      hb₁ hb₂ hC hL₁ hL₂ hn hL₁B hL₂B hLs hCoulomb
  have hM:=ScottFourier.tagLocalMass_nonneg U
  let v₀:=actualIonicTagDom e idx t ⟨(u:L),u.property⟩
  have hRep:(v₀:Lp (fermionicSector (s:=s) idx) 2 (volume:Measure (Space 3)))=U:=
    actual_ionic_tag_dom_value e idx t _
  exact actual_cutoff_graph_spectral_cell v₀ U hRep b₂ Tb seq hOne hGb
    (hMass.trans (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (ScottFourier.tagUniformForceCoeff C D₁ D₂ L₂)) hM))
    (hEnergy.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) hM))

end
end ScottKinetic
#print axioms ScottKinetic.actual_scaled_ground_density_cell

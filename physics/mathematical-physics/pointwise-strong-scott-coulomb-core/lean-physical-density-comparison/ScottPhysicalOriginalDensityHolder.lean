import ScottPhysicalDensityLocalHolder

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "X" => Space 3
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
set_option maxHeartbeats 1800000

/-- Physical all-spin density in original unscaled coordinates. -/
def groundContinuousDensity (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→X)(Z:Fin M→ℝ)
    (u:(fermionicMolecularHamiltonian (s:=s) (tagProductIndex e idx) R Z).domain):X→ℝ:=
  physicalContinuousDensity e idx ⟨((u:fermionicSector (s:=s) (tagProductIndex e idx)):L),u.property⟩

theorem ground_continuous_density_cont (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→X)(Z:Fin M→ℝ)
    (u:(fermionicMolecularHamiltonian (s:=s) (tagProductIndex e idx) R Z).domain):
    Continuous (groundContinuousDensity e idx R Z u):=
  physical_continuous_density_cont e idx _

/-- A single constant selected from the all-particle-count estimate,
before any ground vector, charges, or geometry are specified. -/
def physicalHolderCoeff (C:ℝ)(hC:0≤C):ℝ:=
  Classical.choose (actual_scaled_ground_density_holder C hC)

theorem physical_holder_coeff_pos (C:ℝ)(hC:0≤C):0<physicalHolderCoeff C hC:=
  (Classical.choose_spec (actual_scaled_ground_density_holder C hC)).1

/-- Actual unscaled ground eigenvector yields the exact mass-based
Hölder estimate at every physical center and length. -/
theorem original_ground_scaled_density_holder
    (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→X)(Z:Fin M→ℝ)(hZ:∀ j,0≤Z j)
    (E:ℝ)
    (hE:∀ q:(molecularHamiltonian (s:=s) (tagProductIndex e idx) R Z).domain,
      (q:L)∈fermionicSector (tagProductIndex e idx)→‖(q:L)‖=1→
      E≤(⟪(q:L),molecularHamiltonian (tagProductIndex e idx) R Z q⟫_ℂ).re)
    (u:(fermionicMolecularHamiltonian (s:=s) (tagProductIndex e idx) R Z).domain)
    (he:fermionicMolecularHamiltonian (tagProductIndex e idx) R Z u=
      (E:ℂ) • (u:fermionicSector (s:=s) (tagProductIndex e idx)))
    (C:ℝ)(hC:0≤C):
    ∀ {a:ℝ}(ha:0<a)(p:X),
      ((∑ j,a*Z j)≤C ∨ (∀ x∈ball (0:X) 4,
      |ScottFourier.tagNuclearPotential (fun j=>a*Z j)
        (scaledNuclei R a (physicalScaleCenter a p)) x|≤C)) →
      PhysicalDensityHolder (ScottActual.scaledDensity (groundContinuousDensity e idx R Z u) p a) (physicalHolderCoeff C hC):=by
  let K:=physicalHolderCoeff C hC
  intro a ha p hB
  obtain ⟨v,hv,hu,hve⟩:=actual_scaled_fermionic_eigenvector (tagProductIndex e idx) R Z ha (physicalScaleCenter a p) E u he
  let u₀:(A).domain:=⟨((u:fermionicSector (s:=s) (tagProductIndex e idx)):L),u.property⟩
  let v₀:(A).domain:=⟨(v:L),v.property⟩
  have hScale:=actual_continuous_density_physical_scale e idx ha p u₀ v₀
    (u:fermionicSector (s:=s) (tagProductIndex e idx)).property hu hv
  have hve' : scaledMolecularHamiltonian (tagProductIndex e idx) (scaledNuclei R a (physicalScaleCenter a p)) Z a v=((a^2*E:ℝ):ℂ) • (v:L):=by
    push_cast;exact hve
  have H:=(Classical.choose_spec (actual_scaled_ground_density_holder C hC)).2 e idx R Z hZ ha (physicalScaleCenter a p) E hE v hu hve' hB
  change PhysicalDensityHolder (physicalContinuousDensity e idx v₀) K at H
  rw [hScale] at H
  exact H

end
end ScottKinetic
#print axioms ScottKinetic.ground_continuous_density_cont
#print axioms ScottKinetic.original_ground_scaled_density_holder

#print axioms ScottKinetic.physical_holder_coeff_pos

import ScottPhysicalDensitySum
import ScottNestedFixedTagCutoffs

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
local notation "X" => Space 3
set_option maxHeartbeats 700000

/-- Universal physical spin-summed local density Hölder estimate.
The spin/electron factors occur in the exact B4 mass and cancel;
the constant is independent of the number of particles. -/
theorem actual_scaled_ground_density_holder (C:ℝ)(hC:0≤C):
    ∃ K:ℝ,0<K ∧ ∀ {k n s M:ℕ}
    (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→X)(Z:Fin M→ℝ)(hZ:∀ j,0≤Z j)
    {a:ℝ}(ha:0<a)(p:X)(E:ℝ)
    (hE:∀ q:(molecularHamiltonian (s:=s) (tagProductIndex e idx) R Z).domain,
      (q:PhysicalDensityL k n s)∈fermionicSector (tagProductIndex e idx)→‖(q:PhysicalDensityL k n s)‖=1→
      E≤(⟪(q:PhysicalDensityL k n s),molecularHamiltonian (tagProductIndex e idx) R Z q⟫_ℂ).re)
    (u:(scaledMolecularHamiltonian (s:=s) (tagProductIndex e idx) (scaledNuclei R a p) Z a).domain)
    (hu:(u:PhysicalDensityL k n s)∈fermionicSector (tagProductIndex e idx))
    (he:scaledMolecularHamiltonian (tagProductIndex e idx) (scaledNuclei R a p) Z a u=
      ((a^2*E:ℝ):ℂ) • (u:PhysicalDensityL k n s))
    (hCoulomb:(∑ j,a*Z j)≤C ∨ ∀ x∈ball (0:X) 4,
      |ScottFourier.tagNuclearPotential (fun j=>a*Z j) (scaledNuclei R a p) x|≤C),
    PhysicalDensityHolder (physicalContinuousDensity e idx ⟨(u:PhysicalDensityL k n s),u.property⟩) K:=by
  obtain ⟨D₁,D₂,L₁,L₂,h₁,h₂,hInf,hL₁,hL₂,hn,h₁B,h₂B,h₂S,hOne⟩:=actual_fixed_scott_cutoffs
  let Q:=max 1 (ScottFourier.tagUniformForceCoeff C D₁ D₂ L₂)
  have hQ:0<Q:=zero_lt_one.trans_le (le_max_left _ _)
  let K:=ScottActual.spectralCellCoeff Q
  refine ⟨K,ScottActual.spectralCellCoeff_pos hQ,?_⟩
  intro k n s M e idx R Z hZ a ha p E hE u hu he hCoulomb
  letI:InnerProductSpace ℝ (fermionicSector (s:=s) idx):=InnerProductSpace.complexToReal
  let u₀:(PhysicalDensityA k n s).domain:=⟨(u:PhysicalDensityL k n s),u.property⟩
  let d:=fun t:Fin s=>fun x:X=>‖actualTagContinuousRep (actualIonicTagDom e idx t u₀) x‖^2
  let m:=fun t:Fin s=>ScottFourier.tagLocalMass (curriedIonicFieldMap e idx t (u:PhysicalDensityL k n s))
  have h(t:Fin s): (0≤d t 0 ∧ d t 0≤K*m t) ∧
      ∀ y∈ball (0:X) 1,|d t y-d t 0|≤K*m t*Real.sqrt (dist y 0):=by
    have hCell:=actual_scaled_ground_density_cell e idx R Z hZ t ha p E hE u hu he
      scottOuterTagBump scottInnerTagBump hInf h₁ h₂ hC hL₁ hL₂ hn h₁B h₂B h₂S hOne hCoulomb
    exact ScottActual.spectral_cell_density_holder _ hQ (ScottFourier.tagLocalMass_nonneg _)
      hCell
  have hMass:=actual_continuous_density_local_mass e idx u₀ hu
  change (∫ x in ball (0:X) 4,physicalContinuousDensity e idx u₀ x)=(n+1:ℝ)*∑ t:Fin s,m t at hMass
  unfold PhysicalDensityHolder
  rw [hMass]
  exact physical_holder_finite_sum d m (show 0≤(n+1:ℝ) by positivity) h

end
end ScottKinetic
#print axioms ScottKinetic.actual_scaled_ground_density_holder

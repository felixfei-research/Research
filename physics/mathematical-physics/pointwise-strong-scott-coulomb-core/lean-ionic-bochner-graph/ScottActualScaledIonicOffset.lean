import ScottScaledFermionicHamiltonian

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L₀" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "L₁" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
set_option maxHeartbeats 1500000

def scaledFermionicOffset (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(a E:ℝ):
    fermionicSector (s:=s) idx→ₗ.[ℂ] fermionicSector (s:=s) idx:=
  ScottFourier.spectatorScaledOffset (scaledFermionicMolecularHamiltonian idx R Z a) 1 E

theorem scaled_fermionic_offset_selfadjoint (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(a E:ℝ):
    IsSelfAdjoint (scaledFermionicOffset (s:=s) idx R Z a E):=
  ScottFourier.spectator_scaled_offset_selfadjoint _
    (scaled_fermionic_molecular_selfadjoint idx R Z a) zero_lt_one

/-- The translated and jointly scaled genuine ionic spectator offset
is positive self-adjoint in the actual fermionic spectator spin Hilbert
space. Its lower bound is supplied by the unscaled full-system
Rayleigh lower bound via the proved ionic escape comparison, not an
assumed ordering of ionic and full-system spectra. -/
theorem actual_scaled_ionic_offset (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(hZ:∀ a,0≤Z a)(t:Fin s)
    {a:ℝ}(ha:0<a)(p:Space 3)(E:ℝ)
    (hE:∀ q:(molecularHamiltonian (s:=s) (tagProductIndex e idx) R Z).domain,
      (q:L₁)∈fermionicSector (tagProductIndex e idx)→‖(q:L₁)‖=1→
      E≤(⟪(q:L₁),molecularHamiltonian (tagProductIndex e idx) R Z q⟫_ℂ).re):
    let C:=scaledFermionicOffset (s:=s) idx (scaledNuclei R a p) Z a (a^2*E)
    IsSelfAdjoint C ∧ (∀ u:C.domain,0≤(⟪(u:fermionicSector (s:=s) idx),C u⟫_ℂ).re):=by
  intro C
  let B:=scaledFermionicMolecularHamiltonian (s:=s) idx (scaledNuclei R a p) Z a
  have hB:IsSelfAdjoint B:=scaled_fermionic_molecular_selfadjoint (s:=s) idx (scaledNuclei R a p) Z a
  have hs:IsSelfAdjoint C:=scaled_fermionic_offset_selfadjoint (s:=s) idx (scaledNuclei R a p) Z a (a^2*E)
  have hform (u:B.domain):(a^2*E)*‖(u:fermionicSector (s:=s) idx)‖^2≤
      (⟪(u:fermionicSector (s:=s) idx),B u⟫_ℂ).re:=by
    let x:(scaledMolecularHamiltonian (s:=s) idx (scaledNuclei R a p) Z a).domain:=
      ⟨((u:fermionicSector (s:=s) idx):L₀),u.prop⟩
    have hh:=scaled_fermionic_lower_bound idx R Z ha p E
      (actual_ionic_lower_bound e idx R Z hZ t E hE) x (u:fermionicSector (s:=s) idx).prop
    have hmap:((B u:fermionicSector (s:=s) idx):L₀)=scaledMolecularHamiltonian idx (scaledNuclei R a p) Z a x:=rfl
    change (a^2*E)*‖((u:fermionicSector (s:=s) idx):L₀)‖^2≤
      (⟪((u:fermionicSector (s:=s) idx):L₀),((B u:fermionicSector (s:=s) idx):L₀)⟫_ℂ).re
    rw [hmap]
    exact hh
  have hpos:∀ u:C.domain,0≤(⟪(u:fermionicSector (s:=s) idx),C u⟫_ℂ).re:=
    ScottFourier.spectator_scaled_offset_nonnegative (s:=1) (E:=a^2*E) B zero_lt_one hform
  exact ⟨hs,hpos⟩

end
end ScottKinetic
#print axioms ScottKinetic.actual_scaled_ionic_offset

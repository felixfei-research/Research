import ScottActualIonicVariational
import ScottCoulombSpectatorOffset

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L₀" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "L₁" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
set_option maxHeartbeats 2200000

/-- The neutral variational lower bound is a true quadratic-form lower
bound on the complete actual ionic fermionic operator domain. -/
theorem actual_ionic_lower_bound (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(hZ:∀ a,0≤Z a)(t:Fin s)
    (E:ℝ)
    (hE:∀ q:(molecularHamiltonian (s:=s) (tagProductIndex e idx) R Z).domain,
      (q:L₁)∈fermionicSector (tagProductIndex e idx)→‖(q:L₁)‖=1→
      E≤(⟪(q:L₁),molecularHamiltonian (tagProductIndex e idx) R Z q⟫_ℂ).re)
    (u:(molecularHamiltonian (s:=s) idx R Z).domain)(hu:(u:L₀)∈fermionicSector idx):
    E*‖(u:L₀)‖^2≤(⟪(u:L₀),molecularHamiltonian idx R Z u⟫_ℂ).re:=by
  let B:=molecularHamiltonian (s:=s) idx R Z
  by_cases h0:‖(u:L₀)‖=0
  · have hz:u=0:=Subtype.ext (norm_eq_zero.mp h0)
    rw [hz]
    simp
  have hN:0<‖(u:L₀)‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  let c:ℂ:=(‖(u:L₀)‖:ℂ)⁻¹
  let v:B.domain:=c • u
  have hc:‖c‖=‖(u:L₀)‖⁻¹:=by simp [c]
  have hva:(v:L₀)∈fermionicSector idx:=by
    change c • (u:L₀)∈fermionicSector idx
    exact (fermionicSector idx).smul_mem _ hu
  have hvn:‖(v:L₀)‖=1:=by
    change ‖c • (u:L₀)‖=1
    rw [norm_smul,hc,inv_mul_cancel₀ h0]
  have hr:=actual_ionic_normalized_lower e idx R Z hZ t E hE v hva hvn
  change E≤(⟪c • (u:L₀),B.toFun (c • u)⟫_ℂ).re at hr
  rw [map_smul,inner_smul_left,inner_smul_right] at hr
  have hcr:c=(‖(u:L₀)‖⁻¹:ℝ):=by simp [c]
  rw [hcr,Complex.conj_ofReal,←mul_assoc,←Complex.ofReal_mul,Complex.re_ofReal_mul] at hr
  have he:‖(u:L₀)‖⁻¹*‖(u:L₀)‖⁻¹=(‖(u:L₀)‖^2)⁻¹:=by ring
  change E≤(‖(u:L₀)‖⁻¹*‖(u:L₀)‖⁻¹)*(⟪(u:L₀),B u⟫_ℂ).re at hr
  rw [he,mul_comm,←div_eq_mul_inv] at hr
  exact (le_div_iff₀ (pow_pos hN 2)).mp hr

set_option maxHeartbeats 700000 in
/-- The actual fermionic ionic Hamiltonian, shifted by any lower bound
of the actual neutral normalized energies and multiplied by a positive
scale, is positive self-adjoint. In particular no ionic spectral-order
hypothesis is needed once the neutral variational lower bound is given. -/
theorem actual_fermionic_ionic_offset (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(hZ:∀ a,0≤Z a)(t:Fin s)
    (E:ℝ)
    (hE:∀ q:(molecularHamiltonian (s:=s) (tagProductIndex e idx) R Z).domain,
      (q:L₁)∈fermionicSector (tagProductIndex e idx)→‖(q:L₁)‖=1→
      E≤(⟪(q:L₁),molecularHamiltonian (tagProductIndex e idx) R Z q⟫_ℂ).re)
    (a:ℝ)(ha:0<a):
    let B:=fermionicMolecularHamiltonian (s:=s) idx R Z
    let C:=ScottFourier.spectatorScaledOffset B a E
    IsSelfAdjoint C ∧ (∀ u:C.domain,0≤(⟪(u:fermionicSector (s:=s) idx),C u⟫_ℂ).re):=by
  intro B C
  have hB:IsSelfAdjoint B:=fermionic_molecular_hamiltonian_selfadjoint (s:=s) idx R Z
  have hsC:IsSelfAdjoint C:=ScottFourier.spectator_scaled_offset_selfadjoint (s:=a) (E:=E) B hB ha
  have hform (u:B.domain):E*‖(u:fermionicSector (s:=s) idx)‖^2≤
      (⟪(u:fermionicSector (s:=s) idx),B u⟫_ℂ).re:=by
    let x:(molecularHamiltonian (s:=s) idx R Z).domain:=⟨((u:fermionicSector (s:=s) idx):L₀),u.prop⟩
    have hh:=actual_ionic_lower_bound e idx R Z hZ t E hE x (u:fermionicSector (s:=s) idx).prop
    have hmap:((B u:fermionicSector (s:=s) idx):L₀)=molecularHamiltonian idx R Z x:=rfl
    change E*‖((u:fermionicSector (s:=s) idx):L₀)‖^2≤
      (⟪((u:fermionicSector (s:=s) idx):L₀),((B u:fermionicSector (s:=s) idx):L₀)⟫_ℂ).re
    rw [hmap]
    exact hh
  have hpos:∀ u:C.domain,0≤(⟪(u:fermionicSector (s:=s) idx),C u⟫_ℂ).re:=
    ScottFourier.spectator_scaled_offset_nonnegative (s:=a) (E:=E) B ha hform
  exact ⟨hsC,hpos⟩

/-- Comparison of the variational bottoms of the actual antisymmetric
neutral and ionic molecular Rayleigh sets. -/
theorem actual_ionic_variational_bottom_le (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(hZ:∀ a,0≤Z a)(t:Fin s)
    (hB:BddBelow {r:ℝ | ∃ q:(molecularHamiltonian (s:=s) (tagProductIndex e idx) R Z).domain,
      (q:L₁)∈fermionicSector (tagProductIndex e idx) ∧ ‖(q:L₁)‖=1 ∧
      r=(⟪(q:L₁),molecularHamiltonian (tagProductIndex e idx) R Z q⟫_ℂ).re})
    (hN:{r:ℝ | ∃ u:(molecularHamiltonian (s:=s) idx R Z).domain,
      (u:L₀)∈fermionicSector idx ∧ ‖(u:L₀)‖=1 ∧
      r=(⟪(u:L₀),molecularHamiltonian idx R Z u⟫_ℂ).re}.Nonempty):
    sInf {r:ℝ | ∃ q:(molecularHamiltonian (s:=s) (tagProductIndex e idx) R Z).domain,
      (q:L₁)∈fermionicSector (tagProductIndex e idx) ∧ ‖(q:L₁)‖=1 ∧
      r=(⟪(q:L₁),molecularHamiltonian (tagProductIndex e idx) R Z q⟫_ℂ).re}≤
    sInf {r:ℝ | ∃ u:(molecularHamiltonian (s:=s) idx R Z).domain,
      (u:L₀)∈fermionicSector idx ∧ ‖(u:L₀)‖=1 ∧
      r=(⟪(u:L₀),molecularHamiltonian idx R Z u⟫_ℂ).re}:=by
  apply le_csInf hN
  rintro r ⟨u,hu,hn,rfl⟩
  apply actual_ionic_normalized_lower e idx R Z hZ t
  · intro q hqa hqn
    exact csInf_le hB ⟨q,hqa,hqn,rfl⟩
  · exact hu
  · exact hn

end
end ScottKinetic
#print axioms ScottKinetic.actual_ionic_lower_bound
#print axioms ScottKinetic.actual_fermionic_ionic_offset
#print axioms ScottKinetic.actual_ionic_variational_bottom_le

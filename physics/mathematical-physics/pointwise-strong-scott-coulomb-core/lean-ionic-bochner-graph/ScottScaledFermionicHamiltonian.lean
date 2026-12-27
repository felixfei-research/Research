import ScottActualFermionicSpectatorFiber

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d N s M:ℕ}
local notation "L" => Lp (SpinSpace N s) 2 (volume:Measure (Space (d+3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace N s) (d:=d+3)
set_option maxHeartbeats 1800000

theorem scaled_molecular_domain_invariant (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    (a:ℝ)(σ:Equiv.Perm (Fin N))(u:(scaledMolecularHamiltonian (s:=s) idx R Z a).domain):
    electronExchange idx σ (u:L)∈(scaledMolecularHamiltonian (s:=s) idx R Z a).domain:=
  physical_symmetry_domain _ _ u

theorem scaled_molecular_exchange (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    (a:ℝ)(σ:Equiv.Perm (Fin N))(u:(scaledMolecularHamiltonian (s:=s) idx R Z a).domain):
    scaledMolecularHamiltonian idx R Z a ⟨electronExchange idx σ (u:L),scaled_molecular_domain_invariant idx R Z a σ u⟩=
      electronExchange idx σ (scaledMolecularHamiltonian idx R Z a u):=by
  apply cartesian_hamiltonian_symmetry
  apply ae_of_all
  intro x
  rw [scaled_molecular_weight_exact,scaled_molecular_weight_exact,molecular_potential_exchange]

/-- The exact scaled Hamiltonian restricted to the physical fermionic
spin-coordinate sector, including the literal scaled interactions. -/
def scaledFermionicMolecularHamiltonian (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(a:ℝ):
    fermionicSector (s:=s) idx→ₗ.[ℂ] fermionicSector (s:=s) idx:=
  characterRestrictedHamiltonian (electronExchange idx) electronSign (scaledMolecularHamiltonian idx R Z a)
    (scaled_molecular_domain_invariant idx R Z a) (scaled_molecular_exchange idx R Z a)

theorem scaled_fermionic_molecular_selfadjoint (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(a:ℝ):
    IsSelfAdjoint (scaledFermionicMolecularHamiltonian (s:=s) idx R Z a):=
  character_restricted_selfadjoint _ _ _ _ _ (electron_exchange_mul idx)
    electron_sign_mul electron_sign_square electron_sign_real (scaled_molecular_hamiltonian_selfadjoint idx R Z a)

theorem common_molecular_center_smul (idx:Fin (d+3)≃Fin N×Fin 3)(c:ℝ)(p:Space 3):
    commonMolecularCenter idx (c • p)=c • commonMolecularCenter idx p:=by
  ext i
  rfl

theorem affine_inverse_unitary (idx:Fin (d+3)≃Fin N×Fin 3){a:ℝ}(ha:0<a)(p:Space 3)(v:L):
    affineL2Unitary ha (commonMolecularCenter idx p)
      (affineL2Unitary (inv_pos.mpr ha) (commonMolecularCenter idx (-a • p)) v)=v:=by
  rw [common_molecular_center_smul]
  exact affine_l2_inverse ha (commonMolecularCenter idx p) v

/-- The jointly scaled labeled molecular graph is exactly the unitary
image of the original graph, and every scaled physical fermionic
domain vector comes from an original physical fermionic domain vector. -/
theorem scaled_fermionic_graph_preimage (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    {a:ℝ}(ha:0<a)(p:Space 3)
    (v:(scaledMolecularHamiltonian (s:=s) idx (scaledNuclei R a p) Z a).domain)
    (hv:(v:L)∈fermionicSector idx):
    let U:=affineL2Unitary (H:=SpinSpace N s) ha (commonMolecularCenter idx p)
    ∃ u:(molecularHamiltonian (s:=s) idx R Z).domain,(u:L)∈fermionicSector idx ∧
      U (u:L)=(v:L) ∧
      scaledMolecularHamiltonian idx (scaledNuclei R a p) Z a v=(a^2:ℂ) • U (molecularHamiltonian idx R Z u):=by
  intro U
  let Q:=affineL2Unitary (H:=SpinSpace N s) (inv_pos.mpr ha) (commonMolecularCenter idx (-a • p))
  obtain ⟨u,hu⟩:=(A).mem_graph_iff.mp (actual_affine_free_graph (H:=SpinSpace N s) (inv_pos.mpr ha) (commonMolecularCenter idx (-a • p)) v)
  change (u:L)=Q (v:L) ∧ A u=(a⁻¹^2:ℂ) • Q (A v) at hu
  have hue:U (u:L)=(v:L):=by rw [hu.1];exact affine_inverse_unitary idx ha p (v:L)
  have hua:(u:L)∈fermionicSector idx:=by rw [hu.1];exact molecular_affine_fermionic idx (inv_pos.mpr ha) (-a • p) _ hv
  have hg:=actual_scaled_molecular_graph idx R Z ha p u
  let B:=scaledMolecularHamiltonian (s:=s) idx (scaledNuclei R a p) Z a
  obtain ⟨w,hw⟩:=B.mem_graph_iff.mp hg
  change (w:L)=U (u:L) ∧ B w=(a^2:ℂ) • U (molecularHamiltonian idx R Z u) at hw
  have he:w=v:=Subtype.ext (hw.1.trans hue)
  rw [he] at hw
  exact ⟨u,hua,hue,hw.2⟩

/-- A Rayleigh lower bound of the true unscaled fermionic molecular
Hamiltonian transfers exactly to the scaled fermionic Hamiltonian. -/
theorem scaled_fermionic_lower_bound (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    {a:ℝ}(ha:0<a)(p:Space 3)(E:ℝ)
    (hE:∀ u:(molecularHamiltonian (s:=s) idx R Z).domain,(u:L)∈fermionicSector idx→
      E*‖(u:L)‖^2≤(⟪(u:L),molecularHamiltonian idx R Z u⟫_ℂ).re)
    (v:(scaledMolecularHamiltonian (s:=s) idx (scaledNuclei R a p) Z a).domain)
    (hv:(v:L)∈fermionicSector idx):
    (a^2*E)*‖(v:L)‖^2≤(⟪(v:L),scaledMolecularHamiltonian idx (scaledNuclei R a p) Z a v⟫_ℂ).re:=by
  obtain ⟨u,hua,hue,hgraph⟩:=scaled_fermionic_graph_preimage idx R Z ha p v hv
  let U:=affineL2Unitary (H:=SpinSpace N s) ha (commonMolecularCenter idx p)
  change U (u:L)=(v:L) at hue
  change scaledMolecularHamiltonian idx (scaledNuclei R a p) Z a v=(a^2:ℂ) • U (molecularHamiltonian idx R Z u) at hgraph
  rw [hgraph,←hue,U.norm_map,inner_smul_right,U.inner_map_map]
  have hr:(a^2:ℂ)=((a^2:ℝ):ℂ):=by simp
  rw [hr,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hE u hua) (sq_nonneg _)

end
end ScottKinetic
#print axioms ScottKinetic.scaled_fermionic_molecular_selfadjoint
#print axioms ScottKinetic.scaled_fermionic_graph_preimage
#print axioms ScottKinetic.scaled_fermionic_lower_bound

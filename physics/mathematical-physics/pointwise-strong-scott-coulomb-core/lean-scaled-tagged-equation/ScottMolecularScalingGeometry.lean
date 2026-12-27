import ScottActualAffineKinetic

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d N s M:ℕ}
local notation "L" => Lp (SpinSpace N s) 2 (volume:Measure (Space (d+3)))
set_option maxHeartbeats 1800000

def commonMolecularCenter (idx:Fin (d+3)≃Fin N×Fin 3)(p:Space 3):Space (d+3):=
  WithLp.toLp 2 (fun i=>p (idx i).2)

theorem molecular_center_exchange (idx:Fin (d+3)≃Fin N×Fin 3)(p:Space 3)(σ:Equiv.Perm (Fin N)):
    electronCoordinateExchange idx σ (commonMolecularCenter idx p)=commonMolecularCenter idx p:=by
  ext i
  obtain ⟨⟨j,k⟩,rfl⟩:=idx.symm.surjective i
  rw [electron_coordinate_exchange_apply]
  change p (idx (idx.symm (σ j,k))).2=p (idx (idx.symm (j,k))).2
  rw [idx.apply_symm_apply,idx.apply_symm_apply]

theorem electron_position_affine (idx:Fin (d+3)≃Fin N×Fin 3)(p:Space 3)(a:ℝ)
    (x:Space (d+3))(i:Fin N):
    electronPosition idx (affineCoordinate a (commonMolecularCenter idx p) x) i=
      a • (electronPosition idx x i-p):=by
  ext j
  change (affineCoordinate a (commonMolecularCenter idx p) x) (idx.symm (i,j))=
    (a • (electronPosition idx x i-p)) j
  change a*(x (idx.symm (i,j))-p (idx (idx.symm (i,j))).2)=a*(x (idx.symm (i,j))-p j)
  rw [idx.apply_symm_apply]

def scaledNuclei (R:Fin M→Space 3)(a:ℝ)(p:Space 3):Fin M→Space 3:=
  fun j=>a⁻¹ • R j+p

theorem affine_nuclear_distance (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)
    {a:ℝ}(ha:0<a)(p:Space 3)(x:Space (d+3))(i:Fin N)(j:Fin M):
    electronPosition idx (affineCoordinate a (commonMolecularCenter idx p) x) i-R j=
      a • (electronPosition idx x i-scaledNuclei R a p j):=by
  rw [electron_position_affine]
  simp only [scaledNuclei,smul_sub,smul_add,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  abel

theorem affine_pair_distance (idx:Fin (d+3)≃Fin N×Fin 3)(a:ℝ)(p:Space 3)(x:Space (d+3))(i j:Fin N):
    electronPosition idx (affineCoordinate a (commonMolecularCenter idx p) x) i-
      electronPosition idx (affineCoordinate a (commonMolecularCenter idx p) x) j=
        a • (electronPosition idx x i-electronPosition idx x j):=by
  rw [electron_position_affine,electron_position_affine]
  simp only [smul_sub]
  abel

/-- The literal Coulomb potential scales exactly, including nuclear
translations and every pair reciprocal distance. -/
theorem molecular_potential_affine (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    {a:ℝ}(ha:0<a)(p:Space 3)(x:Space (d+3)):
    molecularPotential idx R Z (affineCoordinate a (commonMolecularCenter idx p) x)=
      a⁻¹*molecularPotential idx (scaledNuclei R a p) Z x:=by
  unfold molecularPotential
  simp_rw [affine_nuclear_distance idx R ha p x,affine_pair_distance idx a p x,
    norm_smul,Real.norm_of_nonneg ha.le,one_div,mul_inv_rev]
  rw [mul_add]
  congr 1
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem affine_exchange_coordinate (idx:Fin (d+3)≃Fin N×Fin 3)(σ:Equiv.Perm (Fin N))
    (p:Space 3)(a:ℝ)(x:Space (d+3)):
    affineCoordinate a (commonMolecularCenter idx p) (electronCoordinateExchange idx σ x)=
      electronCoordinateExchange idx σ (affineCoordinate a (commonMolecularCenter idx p) x):=by
  unfold affineCoordinate
  rw [map_smul, map_sub,molecular_center_exchange]

/-- Common physical translation and dilation preserve the exact
simultaneous electron coordinate and spin-label antisymmetry. -/
theorem molecular_affine_exchange (idx:Fin (d+3)≃Fin N×Fin 3)(σ:Equiv.Perm (Fin N))
    {a:ℝ}(ha:0<a)(p:Space 3)(u:L):
    affineL2Unitary ha (commonMolecularCenter idx p) (electronExchange idx σ u)=
      electronExchange idx σ (affineL2Unitary ha (commonMolecularCenter idx p) u):=by
  let b:=commonMolecularCenter idx p
  let U:=affineL2Unitary (H:=SpinSpace N s) ha b
  let Q:=electronExchange (s:=s) idx σ
  apply Lp.ext
  filter_upwards [affine_unitary_ae ha b (Q u),electron_exchange_ae idx σ (U u),
    (affine_coordinate_quasi ha b).ae_eq_comp (electron_exchange_ae idx σ u),
    (electronCoordinateExchange idx σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp (affine_unitary_ae ha b u)] with x h1 h2 h3 h4
  change U (Q u) x=Q (U u) x
  rw [h1,h2]
  change Q u (affineCoordinate a b x)=electronSpinExchange σ (u (electronCoordinateExchange idx σ (affineCoordinate a b x))) at h3
  change U u (electronCoordinateExchange idx σ x)=(affineAmplitude a (d+3):ℂ) • u (affineCoordinate a b (electronCoordinateExchange idx σ x)) at h4
  rw [h3,h4,affine_exchange_coordinate idx σ p a x,map_smul]

theorem molecular_affine_fermionic (idx:Fin (d+3)≃Fin N×Fin 3)
    {a:ℝ}(ha:0<a)(p:Space 3)(u:L)(hu:u∈fermionicSector idx):
    affineL2Unitary ha (commonMolecularCenter idx p) u∈fermionicSector idx:=by
  intro σ
  rw [←molecular_affine_exchange idx σ ha p u,hu σ,map_smul]

end
end ScottKinetic
#print axioms ScottKinetic.molecular_potential_affine
#print axioms ScottKinetic.molecular_affine_exchange
#print axioms ScottKinetic.molecular_affine_fermionic

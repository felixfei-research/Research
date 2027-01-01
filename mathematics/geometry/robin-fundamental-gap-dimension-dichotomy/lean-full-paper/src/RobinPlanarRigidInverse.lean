import RobinPlanarRigidSpectrum
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 850000
theorem rigid_region_inverse (K : Region 2) (U : Point 2≃ₗᵢ[ℝ]Point 2) (b : Point 2) :
    rigidRegion (rigidRegion K U b) U.symm (-U.symm b)=K := by
  have h : (rigidRegion (rigidRegion K U b) U.symm (-U.symm b)).carrier=K.carrier := by
    ext x
    change robinRigidHomeo U b (robinRigidHomeo U.symm (-U.symm b) x)∈K.carrier ↔ x∈K.carrier
    rw [robin_rigid_apply,robin_rigid_apply,map_add,map_neg,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
    abel_nf
  generalize hJ : rigidRegion (rigidRegion K U b) U.symm (-U.symm b)=J at h ⊢
  cases J
  cases K
  cases h
  rfl
theorem rigid_centered_inverse (K : CenteredRegion 2) (U : Point 2≃ₗᵢ[ℝ]Point 2) (b : Point 2) :
    rigidCentered (rigidCentered K U b) U.symm (-U.symm b)=K := by
  have hR : (rigidCentered (rigidCentered K U b) U.symm (-U.symm b)).region=K.region:=
    rigid_region_inverse K.region U b
  have hC : (rigidCentered (rigidCentered K U b) U.symm (-U.symm b)).center=K.center := by
    change (robinRigidHomeo U.symm (-U.symm b)).symm ((robinRigidHomeo U b).symm K.center)=K.center
    rw [robin_rigid_symm_apply,robin_rigid_symm_apply,LinearIsometryEquiv.symm_symm,
      sub_neg_eq_add,←map_add,LinearIsometryEquiv.apply_symm_apply,sub_add_cancel]
  generalize hJ : rigidCentered (rigidCentered K U b) U.symm (-U.symm b)=J at hR hC ⊢
  cases J
  cases K
  cases hR
  cases hC
  rfl
theorem rigid_eigenvalue_eq (K : CenteredRegion 2) (U : Point 2≃ₗᵢ[ℝ]Point 2) (b : Point 2) {β : ℝ} (hβ : 0≤β) (k : ℕ) :
    robinEigenvalue (rigidCentered K U b) β k=robinEigenvalue K β k := by
  apply le_antisymm (rigid_eigenvalue_le K U b hβ k)
  have H:=rigid_eigenvalue_le (rigidCentered K U b) U.symm (-U.symm b) hβ k
  rwa [rigid_centered_inverse] at H
#print axioms rigid_region_inverse
#print axioms rigid_centered_inverse
#print axioms rigid_eigenvalue_eq
end RobinFull

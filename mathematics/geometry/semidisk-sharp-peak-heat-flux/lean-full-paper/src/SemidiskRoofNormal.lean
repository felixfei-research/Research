import SemidiskEuclideanAlgebra
import SemidiskRoofLocalBoundary
import SemidiskGlobalRigidity
noncomputable section
open Set Filter MeasureTheory Metric SharpSteklov
open scoped NNReal Topology InnerProductSpace
namespace SemidiskPhysical

def roofNormal {Ω:Set Point} (P:PhysicalDiameterChart Ω) (m:ℝ):Point:=
  coordLinear ((graphSpeed m)⁻¹•P.A (planeCart m (-1)))

def roofVelocity {Ω:Set Point} (P:PhysicalDiameterChart Ω) (m:ℝ):Point:=
  coordLinear (P.D•P.A (planeCart 1 m))

theorem roof_normal_unit {Ω:Set Point} (P:PhysicalDiameterChart Ω) (m:ℝ) :
    roofNormal P m∈SemidiskModel.UnitNormals := by
  let q:Plane:=(graphSpeed m)⁻¹•P.A (planeCart m (-1))
  change (coordLinear q).1^2+(coordLinear q).2^2=1
  rw [coordLinear_apply,←norm_sq_coords]
  change ‖(graphSpeed m)⁻¹•P.A (planeCart m (-1))‖^2=1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (graphSpeed_pos m)),P.A.norm_map,mul_pow,norm_planeCart_sq]
  have hs:graphSpeed m^2=1+m^2:=by rw [graphSpeed,norm_planeCart_sq];ring
  field_simp [(graphSpeed_pos m).ne']
  rw [hs]
  ring

theorem roof_velocity_length {Ω:Set Point} (P:PhysicalDiameterChart Ω) (m:ℝ) :
    (roofVelocity P m).1^2+(roofVelocity P m).2^2=(P.D*graphSpeed m)^2 := by
  rw [roofVelocity,coordLinear_apply,←norm_sq_coords,norm_smul,Real.norm_eq_abs,abs_of_pos P.positive,P.A.norm_map,graphSpeed]

theorem roof_normal_velocity_orthogonal {Ω:Set Point} (P:PhysicalDiameterChart Ω) (m:ℝ) :
    (roofNormal P m).1*(roofVelocity P m).1+(roofNormal P m).2*(roofVelocity P m).2=0 := by
  rw [roofNormal,roofVelocity,coordLinear_apply,coordLinear_apply,←euclidean_inner_coords,
    real_inner_smul_left,real_inner_smul_right,P.A.inner_map_map,euclidean_inner_coords]
  change (graphSpeed m)⁻¹*(P.D*(m*1+(-1)*m))=0
  ring

theorem roof_curve_spatial_deriv {Ω:Set Point} (P:PhysicalDiameterChart Ω) {e t m:ℝ}
    (ht:t∈Ioo e (1-e)) (hd:HasDerivAt P.body.roof m t) :
    HasDerivAt (fun x=>coordLinear (actualRoofCurve P e x)) (roofVelocity P m) t :=
  coordLinear.hasFDerivAt.comp_hasDerivAt t (physicalRoofCurve_deriv P ht hd)

theorem roof_normal_support {Ω:Set Point} (P:PhysicalDiameterChart Ω) {e t m:ℝ}
    (he:0<e) (ht:t∈Ioo e (1-e)) (hd:HasDerivAt P.body.roof m t) :
    ∀ z∈Ω,0≤(SemidiskModel.spatialToLocal (coordLinear (actualRoofCurve P e t)) (roofNormal P m) z).2 := by
  have ht0:t∈Ioo (0:ℝ) 1:=⟨he.trans ht.1,ht.2.trans (by linarith)⟩
  intro z hz
  have hzE:physicalCoord.symm z∈physicalCoord ⁻¹' Ω:=by simp [hz]
  rw [P.mappedInterior] at hzE
  obtain ⟨q,hq,heq⟩:=hzE
  have heZ:coordLinear (P.F.symm q)=z:=by
    change physicalCoord (P.F.symm q)=z
    rw [heq,physicalCoord.apply_symm_apply]
  let p0:=euclideanGraph P.body.roof t
  have ho:actualRoofCurve P e t=P.F.symm p0:=roofCurve_apply P (Ioo_subset_Icc_self ht)
  let nE:Plane:=(graphSpeed m)⁻¹•P.A (planeCart m (-1))
  have hV:P.F.symm q-P.F.symm p0=P.D•P.A (q-p0):=by
    rw [P.inverseAffine,P.inverseAffine,add_sub_add_right_eq_sub,←smul_sub,←map_sub]
  let v:=coordLinear (P.F.symm q-P.F.symm p0)
  have hv:v=z-coordLinear (actualRoofCurve P e t):=by
    unfold v
    rw [map_sub,heZ,ho]
  have H : 0≤⟪nE,P.F.symm q-P.F.symm p0⟫_ℝ := by
    rw [hV,show nE=(graphSpeed m)⁻¹•P.A (planeCart m (-1)) from rfl,
      real_inner_smul_left,real_inner_smul_right,P.A.inner_map_map,euclidean_inner_coords]
    have hs:=roof_support_all P.body ht0 hd q (interior_subset hq)
    have hExpr:0≤m*(euclideanX q-t)-(euclideanY q-P.body.roof t):=by linarith
    change 0≤(graphSpeed m)⁻¹*(P.D*(m*(euclideanX q-t)+(-1)*(euclideanY q-P.body.roof t)))
    exact mul_nonneg (inv_nonneg.mpr (graphSpeed_pos m).le)
      (mul_nonneg P.positive.le (by linarith))
  rw [euclidean_inner_coords] at H
  change 0≤(coordLinear nE).1*v.1+(coordLinear nE).2*v.2 at H
  rw [hv] at H
  exact H

#print axioms roof_normal_unit
#print axioms roof_velocity_length
#print axioms roof_normal_velocity_orthogonal
#print axioms roof_curve_spatial_deriv
#print axioms roof_normal_support
end SemidiskPhysical

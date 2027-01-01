import RobinThinSliceScale

import RobinPhysicalCenterIndependent
import SteklovActualDiameterNormalization
import RobinThinPhysicalDiameter
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 900000
theorem planar_horizontal_unit : ‖planeCart 1 0‖=1 := by
  have e:=planeCart_dist_sq 1 0 0 0
  have h0 : planeCart 0 0=(0:Point 2):=planeCart_reconstruct 0
  rw [h0,dist_zero_right] at e
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using e)
theorem planar_unit_alignment {v : Point 2} (hv : ‖v‖=1) :
    ∃ U : Point 2≃ₗᵢ[ℝ]Point 2,U (planeCart 1 0)=v := by
  let A:=(Submodule.span ℝ {v-planeCart 1 0})ᗮ.reflection
  have H : A v=planeCart 1 0:=Submodule.reflection_sub (hv.trans planar_horizontal_unit.symm)
  exact ⟨A.symm,by rw [←H,A.symm_apply_apply]⟩
theorem robin_region_diam_positive (K : Region 2) : 0<Metric.diam K.carrier := by
  let B : ActualPlanarConvexBody:=⟨closure K.carrier,K.compactClosure,K.convex.closure,by
    rw [K.convex.interior_closure_eq_interior_of_nonempty_interior (by simpa [K.open_carrier.interior_eq] using K.nonempty),K.open_carrier.interior_eq]
    exact K.nonempty⟩
  have H:=B.actual_diameter_positive
  change 0<Metric.diam (closure K.carrier) at H
  simpa [Metric.diam_closure] using H
theorem planar_region_ext {J K : Region 2} (h : J.carrier=K.carrier) : J=K := by
  cases J;cases K;cases h;rfl
theorem robin_planar_align_unit (K : CenteredRegion 2) (hD : Metric.diam K.region.carrier=1) :
    ∃ B : DiameterAlignedBody,∀ β≥0,∀ k,robinEigenvalue (alignedRobinCentered B) β k=robinEigenvalue K β k := by
  let D:=K.region
  have hI : interior (closure D.carrier)=D.carrier := by
    rw [D.convex.interior_closure_eq_interior_of_nonempty_interior (by simpa [D.open_carrier.interior_eq] using D.nonempty),D.open_carrier.interior_eq]
  let B : ActualPlanarConvexBody:=⟨closure D.carrier,D.compactClosure,D.convex.closure,by rw [hI];exact D.nonempty⟩
  obtain ⟨p,hp,q,hq,hPQ⟩:=B.actual_diameter_attained
  have hD' : Metric.diam B.carrier=1:=by change Metric.diam (closure D.carrier)=1; rwa [Metric.diam_closure]
  have hV : ‖q-p‖=1 := by rw [←dist_eq_norm,dist_comm,hPQ,hD']
  obtain ⟨U,hU⟩:=planar_unit_alignment hV
  let J:=rigidRegion D U p
  have hcl : closure J.carrier=(robinRigidHomeo U p) ⁻¹' closure D.carrier := by
    exact ((robinRigidHomeo U p).preimage_closure D.carrier).symm
  have h0 : planeCart 0 0∈closure J.carrier := by
    rw [hcl]
    change robinRigidHomeo U p (planeCart 0 0)∈closure D.carrier
    simpa [robin_rigid_apply,show planeCart 0 0=(0:Point 2) from planeCart_reconstruct 0] using hp
  have h1 : planeCart 1 0∈closure J.carrier := by
    rw [hcl]
    change robinRigidHomeo U p (planeCart 1 0)∈closure D.carrier
    rw [robin_rigid_apply,hU,sub_add_cancel]
    exact hq
  have hDiam : Metric.diam (closure J.carrier)≤1 := by
    apply Metric.diam_le_of_forall_dist_le zero_le_one
    intro x hx y hy
    rw [hcl] at hx hy
    rw [←(robin_rigid_isometry U p).dist_eq]
    exact (Metric.dist_le_diam_of_mem D.compactClosure.isBounded hx hy).trans_eq hD'
  have hInt : interior (closure J.carrier)=J.carrier := by
    rw [J.convex.interior_closure_eq_interior_of_nonempty_interior (by simpa [J.open_carrier.interior_eq] using J.nonempty),J.open_carrier.interior_eq]
  let A : DiameterAlignedBody := ⟨closure J.carrier,J.compactClosure,J.convex.closure,by rw [hInt];exact J.nonempty,h0,h1,hDiam⟩
  have hReg : alignedRobinRegion A=J:=planar_region_ext hInt
  refine ⟨A,?_⟩
  intro β hβ k
  have hEq := rigid_eigenvalue_eq K U p hβ k
  have hR : (rigidCentered K U p).region=J:=rfl
  let c:=(alignedRobinCentered A).center
  have hc : c∈J.carrier := by
    rw [←hReg]
    exact (alignedRobinCentered A).inside
  have hd : (rigidCentered K U p).center∈J.carrier:=(rigidCentered K U p).inside
  have H:=robin_eigen_center_independent J hc hd (by norm_num) hβ k
  have hC : (⟨J,c,hc⟩:CenteredRegion 2)=alignedRobinCentered A:=centered_region_ext hReg.symm rfl
  have hD'' : (⟨J,(rigidCentered K U p).center,hd⟩:CenteredRegion 2)=rigidCentered K U p:=centered_region_ext rfl rfl
  rw [hC,hD''] at H
  exact H.trans hEq
#print axioms planar_horizontal_unit
#print axioms planar_unit_alignment
#print axioms robin_region_diam_positive
#print axioms planar_region_ext
#print axioms robin_planar_align_unit
end RobinFull

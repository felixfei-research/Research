import SteklovDiameterSlices
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Topology.Order.Compact

/-!
Actual normalization of every compact planar convex body with interior.
The two diameter endpoints attain the true Euclidean diameter. An exact
orientation chosen by an orthogonal reflection sends their displacement
to the horizontal axis even for vertical diameter directions. No
diameter-normalized shape is supplied as an external input.
-/
noncomputable section
open Set Metric
open scoped Topology
namespace SharpSteklov

structure ActualPlanarConvexBody where
  carrier : Set Plane
  compact : IsCompact carrier
  convex : Convex ℝ carrier
  solid : (interior carrier).Nonempty

private theorem actual_plane_horizontal_unit_norm :
    ‖planeCart 1 0‖=1 := by
  have e := planeCart_dist_sq 1 0 0 0
  have hZ : planeCart 0 0=(0:Plane) := planeCart_reconstruct 0
  rw [hZ,dist_zero_right] at e
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa only [sub_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero] using e

namespace ActualPlanarConvexBody

theorem actual_diameter_positive (K : ActualPlanarConvexBody) :
    0<Metric.diam K.carrier := by
  obtain ⟨z,hz⟩ := K.solid
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let w := z+(r/2) • planeCart 1 0
  have hd : dist w z=r/2 := by
    rw [dist_eq_norm]
    change ‖z+(r/2) • planeCart 1 0-z‖=r/2
    rw [add_sub_cancel_left,norm_smul,actual_plane_horizontal_unit_norm,mul_one,
      Real.norm_of_nonneg (div_nonneg hr.le (by norm_num))]
  have hw : w∈K.carrier := hB (by rw [mem_ball,hd]; linarith only [hr])
  exact (show 0<dist w z by rw [hd]; positivity).trans_le
    (Metric.dist_le_diam_of_mem K.compact.isBounded hw (interior_subset hz))

theorem actual_diameter_attained (K : ActualPlanarConvexBody) :
    ∃ p∈K.carrier,∃ q∈K.carrier,dist p q = Metric.diam K.carrier := by
  have hNon := K.solid.mono interior_subset
  have hC : Continuous (fun z : Plane × Plane => dist z.1 z.2) :=
    continuous_fst.dist continuous_snd
  obtain ⟨z,hz,hMax⟩ := (K.compact.prod K.compact).exists_isMaxOn (hNon.prod hNon) hC.continuousOn
  refine ⟨z.1,hz.1,z.2,hz.2,le_antisymm (Metric.dist_le_diam_of_mem K.compact.isBounded hz.1 hz.2) ?_⟩
  exact Metric.diam_le_of_forall_dist_le dist_nonneg
    (fun p hp q hq => isMaxOn_iff.mp hMax (p,q) ⟨hp,hq⟩)

end ActualPlanarConvexBody

private def euclideanDiameterAlignment (v : Plane) (D : ℝ) : Plane ≃ₗᵢ[ℝ] Plane :=
  (Submodule.span ℝ {v-D • planeCart 1 0})ᗮ.reflection

private theorem euclideanDiameterAlignment_apply {v : Plane} {D : ℝ} (hD : 0<D) (h : ‖v‖=D) :
    euclideanDiameterAlignment v D v=D • planeCart 1 0 := by
  apply Submodule.reflection_sub
  rwa [norm_smul,Real.norm_of_nonneg hD.le,actual_plane_horizontal_unit_norm,mul_one]

private def actualConvexDiameterSimilarity (p q : Plane) (D : ℝ) (hD : 0<D) : Plane ≃ₜ Plane where
  toEquiv :=
    { toFun := fun z => D⁻¹ • euclideanDiameterAlignment (q-p) D (z-p)
      invFun := fun z => (euclideanDiameterAlignment (q-p) D).symm (D • z)+p
      left_inv := fun z => by
        change (euclideanDiameterAlignment (q-p) D).symm
          (D • (D⁻¹ • euclideanDiameterAlignment (q-p) D (z-p)))+p=z
        rw [smul_smul,mul_inv_cancel₀ hD.ne',one_smul,LinearIsometryEquiv.symm_apply_apply,sub_add_cancel]
      right_inv := fun z => by
        change D⁻¹ • euclideanDiameterAlignment (q-p) D
          (((euclideanDiameterAlignment (q-p) D).symm (D • z)+p)-p)=z
        rw [add_sub_cancel_right,LinearIsometryEquiv.apply_symm_apply,smul_smul,inv_mul_cancel₀ hD.ne',one_smul] }
  continuous_toFun := continuous_const.smul ((euclideanDiameterAlignment _ _).continuous.comp
    (continuous_id.sub continuous_const))
  continuous_invFun := ((euclideanDiameterAlignment _ _).symm.continuous.comp
    (continuous_const.smul continuous_id)).add continuous_const

private theorem actualConvexDiameterSimilarity_combo
    (p q : Plane) (D : ℝ) (hD : 0<D) (u v : ℝ) (x y : Plane) (hUV : u+v=1) :
    actualConvexDiameterSimilarity p q D hD (u • x+v • y) =
      u • actualConvexDiameterSimilarity p q D hD x+v • actualConvexDiameterSimilarity p q D hD y := by
  let A := euclideanDiameterAlignment (q-p) D
  have e : (u • x+v • y)-p=u • (x-p)+v • (y-p) := by
    rw [smul_sub,smul_sub]
    calc
      _ = u • x+v • y-(u+v) • p := by rw [hUV,one_smul]
      _ = _ := by rw [add_smul]; abel
  change D⁻¹ • A ((u • x+v • y)-p) = u • (D⁻¹ • A (x-p))+v • (D⁻¹ • A (y-p))
  rw [e,map_add,map_smul,map_smul,smul_add,smul_comm D⁻¹ u,smul_comm D⁻¹ v]

/-- A real compact convex body has a true normalized representative,
with its genuine Euclidean distance scaling together with the actual
diameter endpoints. -/
theorem ActualPlanarConvexBody.actual_diameter_normalization (K : ActualPlanarConvexBody) :
    ∃ (B : DiameterAlignedBody) (F : Plane ≃ₜ Plane) (p q : Plane),
      p∈K.carrier ∧ q∈K.carrier ∧ dist p q=Metric.diam K.carrier ∧
      F p=planeCart 0 0 ∧ F q=planeCart 1 0 ∧
      B.carrier=F '' K.carrier ∧
      ∀ x y : Plane,dist (F x) (F y)=dist x y/Metric.diam K.carrier := by
  obtain ⟨p,hp,q,hq,hd⟩ := K.actual_diameter_attained
  let D := Metric.diam K.carrier
  have hD : 0<D := K.actual_diameter_positive
  let F := actualConvexDiameterSimilarity p q D hD
  have hP : F p=planeCart 0 0 := by
    change D⁻¹ • euclideanDiameterAlignment (q-p) D (p-p)=planeCart 0 0
    rw [sub_self,map_zero,smul_zero]
    exact (planeCart_reconstruct (0:Plane)).symm
  have hQ : F q=planeCart 1 0 := by
    change D⁻¹ • euclideanDiameterAlignment (q-p) D (q-p)=planeCart 1 0
    have hqp : ‖q-p‖=D := by rw [← dist_eq_norm,dist_comm]; exact hd
    rw [euclideanDiameterAlignment_apply hD hqp,smul_smul,inv_mul_cancel₀ hD.ne',one_smul]
  have hScale (x y : Plane) : dist (F x) (F y)=dist x y/D := by
    change dist (D⁻¹ • euclideanDiameterAlignment (q-p) D (x-p))
      (D⁻¹ • euclideanDiameterAlignment (q-p) D (y-p))=_
    rw [dist_smul₀,(euclideanDiameterAlignment (q-p) D).isometry.dist_eq,dist_sub_right,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hD),div_eq_mul_inv,mul_comm]
  let B : DiameterAlignedBody :=
    { carrier := F '' K.carrier
      compact := K.compact.image F.continuous
      convex := by
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ u v hu hv huv
        exact ⟨u • x+v • y,K.convex hx hy hu hv huv,
          actualConvexDiameterSimilarity_combo p q D hD u v x y huv⟩
      solid := by rw [← F.image_interior]; exact K.solid.image F
      left_point := ⟨p,hp,hP⟩
      right_point := ⟨q,hq,hQ⟩
      diameter_le_one := by
        apply Metric.diam_le_of_forall_dist_le zero_le_one
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        rw [hScale,div_le_one hD]
        exact Metric.dist_le_diam_of_mem K.compact.isBounded hx hy }
  exact ⟨B,F,p,q,hp,hq,hd,hP,hQ,rfl,hScale⟩

#print axioms ActualPlanarConvexBody.actual_diameter_normalization
end SharpSteklov

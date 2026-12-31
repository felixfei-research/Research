import SemidiskRigidFlatGeometry
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem spatialToLocal_lip (o n:Point):∃ C:NNReal,LipschitzWith C (spatialToLocal o n):=by
  let L:=localRotation n
  have H:LipschitzWith ‖L‖₊ (fun p:Point=>L (p-o)):=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have H:=L.lipschitz.dist_le_mul (x-o) (y-o)
    simpa only [dist_eq_norm,sub_sub_sub_cancel_right] using H
  refine ⟨‖L‖₊,?_⟩
  convert H using 1
  funext p
  exact (spatialToLocal_center o n p).symm

def flatSegment (o n:Point) (a:ℝ):Set Point:=
  (fun x:ℝ=>localToSpatial o n (x,0)) '' Icc (-a) a

theorem flatSegment_compact (o n:Point) (a:ℝ):IsCompact (flatSegment o n a):=
  isCompact_Icc.image (by unfold localToSpatial;fun_prop)

theorem flatSegment_measure_pos {Ω:Set Point} (ho:IsOpen Ω) (o n:Point) (hn:n∈UnitNormals) {R a:ℝ}
    (hΩ:Ω=spatialToLocal o n ⁻¹' domain R) (ha:0<a) (haR:a<R):
    0<euclideanBoundaryMeasure Ω (flatSegment o n a) := by
  let S:=flatSegment o n a
  have hS:MeasurableSet S:=(flatSegment_compact o n a).measurableSet
  have hSF:S⊆frontier Ω:=by
    rintro z ⟨x,hx,rfl⟩
    exact rigid_flat_frontier ho o n hn hΩ ((abs_le.mpr hx).trans_lt haR)
  have H:=cartesian_hausdorff_le_euclidean S hS
  have hMap:(Measure.map SharpSteklov.euclideanCoordinates (Measure.hausdorffMeasure 1)) S=euclideanBoundaryMeasure Ω S:=by
    unfold euclideanBoundaryMeasure
    rw [Measure.restrict_apply hS,inter_eq_left.mpr hSF]
  obtain ⟨C,hC⟩:=spatialToLocal_lip o n
  let χ:=fun p:Point=>(spatialToLocal o n p).1
  have hχ:LipschitzWith C χ:=by simpa only [one_mul] using (LipschitzWith.prod_fst (α:=ℝ) (β:=ℝ)).comp hC
  have hI:χ '' S=Icc (-a) a:=by
    ext x
    constructor
    · rintro ⟨z,⟨t,ht,rfl⟩,rfl⟩
      change (spatialToLocal o n (localToSpatial o n (t,0))).1∈Icc (-a) a
      rw [to_from_spatial_inverse o n (t,0) hn]
      exact ht
    · intro hx
      refine ⟨localToSpatial o n (x,0),⟨x,hx,rfl⟩,?_⟩
      change (spatialToLocal o n (localToSpatial o n (x,0))).1=x
      rw [to_from_spatial_inverse o n (x,0) hn]
  have hMeasure:=hχ.hausdorffMeasure_image_le (d:=(1:ℝ)) zero_le_one S
  rw [hI,hausdorffMeasure_real,ENNReal.rpow_one,Real.volume_Icc] at hMeasure
  rw [hMap] at H
  by_contra Hbad
  have hzero:euclideanBoundaryMeasure Ω S=0:=le_antisymm (le_of_not_gt Hbad) bot_le
  rw [hzero] at H
  have hz:Measure.hausdorffMeasure 1 S=0:=le_antisymm H bot_le
  rw [hz,mul_zero] at hMeasure
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (by linarith : 0<a-(-a)))) hMeasure

#print axioms spatialToLocal_lip
#print axioms flatSegment_measure_pos
end SemidiskPhysical

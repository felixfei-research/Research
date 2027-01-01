import RobinSliceShiftWeak
import RobinAlignedEndpointSurface
import RobinAlignedSliceProjection
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal Interval
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
theorem projected_mode_smooth_identity (K:DiameterAlignedBody) {β:ℝ} (hβ:0≤β)
    (f:Point 2→ℝ) (hf:ContDiff ℝ 1 f) (g:ℝ→ℝ) (F G:Point 2→ℝ) (hF:Continuous F)
    (hV:∀ x∈Ioo (0:ℝ) 1,∀ y∈Icc (K.floor x) (K.roof x),F (planeCart x y)=g x*sliceShiftMode (K.floor x) (K.roof x) β y)
    (hG:∀ x∈Ioo (0:ℝ) 1,∀ y∈Ioo (K.floor x) (K.roof x),G (planeCart x y)=g x*deriv (sliceShiftMode (K.floor x) (K.roof x) β) y)
    (hI:Integrable (fun z=>G z*bulkPartial 1 f z) (BulkMeasure (alignedRobinRegion K).carrier))
    (hQ:Integrable (fun z=>alignedFiberGround K β (euclideanX z)*F z*f z) (BulkMeasure (alignedRobinRegion K).carrier)) :
    (∫ z,G z*bulkPartial 1 f z ∂BulkMeasure (alignedRobinRegion K).carrier)+
      β*(∫ z,|alignedNy K z| *(F z*f z) ∂alignedSurface K)=
      ∫ z,alignedFiberGround K β (euclideanX z)*F z*f z ∂BulkMeasure (alignedRobinRegion K).carrier := by
  have hS:Integrable (fun z=>F z*f z) (alignedSurface K):=
    (surface_cont_memLp (alignedRobinCentered K) hF).integrable_mul (surface_cont_memLp (alignedRobinCentered K) hf.continuous)
  have hr:Integrable (fun x=>F (alignedRoofMap K x)*f (alignedRoofMap K x)) (volume.restrict (Ioo (0:ℝ) 1)):=
    (hS.mono_measure ((Measure.le_add_right le_rfl).trans (aligned_projected_le_surface K))).comp_aemeasurable (aligned_roof_map_measurable K).aemeasurable
  have hl:Integrable (fun x=>F (alignedFloorMap K x)*f (alignedFloorMap K x)) (volume.restrict (Ioo (0:ℝ) 1)):=
    (hS.mono_measure ((Measure.le_add_left le_rfl).trans (aligned_projected_le_surface K))).comp_aemeasurable (aligned_floor_map_measurable K).aemeasurable
  rw [aligned_projected_surface_readout K (hF.measurable.mul hf.continuous.measurable) hS,
    ←integral_add hr hl,←integral_const_mul,aligned_bulk_fubini K hI,aligned_bulk_fubini K hQ,
    ]
  have hSI:Integrable (fun x=>β*(F (alignedRoofMap K x)*f (alignedRoofMap K x)+F (alignedFloorMap K x)*f (alignedFloorMap K x))) (volume.restrict (Ioo (0:ℝ) 1)) := (hr.add hl).const_mul β
  rw [←integral_add (aligned_slice_integrability K hI) hSI]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  let l:=K.floor x
  let r:=K.roof x
  let v (y:ℝ):=f (planeCart x y)
  let w:=sliceShiftMode l r β
  have hD:=aligned_slice_deriv f hf x
  have h1 : (∫ y in Ioo l r,G (planeCart x y)*bulkPartial 1 f (planeCart x y))=
      g x*(∫ y in Ioo l r,deriv v y*deriv w y):=by
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    dsimp only
    rw [hG x hx y hy]
    change g x*deriv w y*bulkPartial 1 f (planeCart x y)=g x*(deriv v y*deriv w y)
    rw [show deriv v y=bulkPartial 1 f (planeCart x y) from by rw [hD y];unfold bulkPartial;rw [(hf.differentiable (by norm_num) _).lineDeriv_eq_fderiv]; congr 1;ext i;fin_cases i <;> simp [planeCart,euclideanCoordinates,EuclideanSpace.single_apply] ]
    ring
  have h2:(∫ y in Ioo l r,alignedFiberGround K β (euclideanX (planeCart x y))*F (planeCart x y)*f (planeCart x y))=
      g x*sliceGroundEnergy l r β*(∫ y in Ioo l r,v y*w y):=by
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    dsimp only
    rw [planeCart_x,hV x hx y (Ioo_subset_Icc_self hy)]
    unfold alignedFiberGround
    simp only [alignedFloorExt,alignedRoofExt,Set.piecewise,hx,if_true]
    change sliceGroundEnergy l r β*(g x*w y)*v y=_
    ring
  have h3:F (alignedRoofMap K x)=g x*w r:=by
    unfold alignedRoofMap alignedRoofExt
    simp only [Set.piecewise,hx,if_true]
    exact hV x hx _ ⟨(aligned_width_positive K hx).le,le_rfl⟩
  have h4:F (alignedFloorMap K x)=g x*w l:=by
    unfold alignedFloorMap alignedFloorExt
    simp only [Set.piecewise,hx,if_true]
    exact hV x hx _ ⟨le_rfl,(aligned_width_positive K hx).le⟩
  change (∫ y in Ioo l r,G (planeCart x y)*bulkPartial 1 f (planeCart x y))+
      β*(F (alignedRoofMap K x)*f (alignedRoofMap K x)+F (alignedFloorMap K x)*f (alignedFloorMap K x))=_
  rw [h1,h2,h3,h4]
  have hShift:=slice_shift_mode_weak (aligned_width_positive K hx) hβ v (aligned_slice_smooth f hf x)
  unfold sliceBilinear sliceInner at hShift
  simp only [intervalIntegral.integral_of_le (aligned_width_positive K hx).le,integral_Ioc_eq_integral_Ioo] at hShift
  have h5:f (alignedRoofMap K x)=v r:=by simp [alignedRoofMap,alignedRoofExt,Set.piecewise,hx,v,r]
  have h6:f (alignedFloorMap K x)=v l:=by simp [alignedFloorMap,alignedFloorExt,Set.piecewise,hx,v,l]
  rw [h5,h6]
  have H:=congrArg (fun t=>g x*t) hShift
  dsimp [w,l,r] at *
  nlinarith only [H]
#print axioms projected_mode_smooth_identity
end RobinFull

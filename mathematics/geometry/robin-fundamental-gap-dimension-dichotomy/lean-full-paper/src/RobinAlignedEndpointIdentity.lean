import RobinFiberEndpointMean
import RobinAlignedEndpointWeights
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1250000
theorem aligned_endpoint_smooth_identity (K : DiameterAlignedBody) {f : Point 2→ℝ} (hf : ContDiff ℝ 1 f)
    {g : ℝ→ℝ} (hg : Measurable g) {a C : ℝ} (ha : 0<a) (hC : 0≤C)
    (hb : ∀ x,|g x|≤C) (hs : ∀ x∉Icc a (1-a),g x=0) :
    (∫ z,alignedEndpointBulkCoeff K g z*f z ∂BulkMeasure (alignedRobinRegion K).carrier)+
      (∫ z,alignedEndpointDerivCoeff K g z*bulkPartial 1 f z ∂BulkMeasure (alignedRobinRegion K).carrier)=
      ∫ x in Ioo (0:ℝ) 1,g x*(f (alignedRoofMap K x)+f (alignedFloorMap K x)) := by
  let J:=alignedRobinRegion K
  have hF:=cont_memLp_bounded_region J.compactClosure subset_closure J.open_carrier.measurableSet hf.continuous
  have hD:=cont_memLp_bounded_region J.compactClosure subset_closure J.open_carrier.measurableSet (partial_continuous hf 1)
  have hA : MemLp (alignedEndpointBulkCoeff K g) 2 (BulkMeasure J.carrier) :=
    MemLp.of_bound (aligned_endpoint_bulk_measurable K hg).aestronglyMeasurable _ (by
      filter_upwards [ae_restrict_mem J.open_carrier.measurableSet] with z hz
      exact aligned_endpoint_bulk_bound K ha hC hb hs hz)
  have hB : MemLp (alignedEndpointDerivCoeff K g) 2 (BulkMeasure J.carrier) :=
    MemLp.of_bound (aligned_endpoint_deriv_measurable K hg).aestronglyMeasurable _ (by
      filter_upwards [ae_restrict_mem J.open_carrier.measurableSet] with z hz
      exact aligned_endpoint_deriv_bound K hb hz)
  have hI1 : Integrable (fun z=>alignedEndpointBulkCoeff K g z*f z) (BulkMeasure J.carrier):=hA.integrable_mul hF
  have hI2 : Integrable (fun z=>alignedEndpointDerivCoeff K g z*bulkPartial 1 f z) (BulkMeasure J.carrier):=hB.integrable_mul hD
  rw [aligned_bulk_fubini K hI1,aligned_bulk_fubini K hI2,
    ←integral_add (aligned_slice_integrability K hI1) (aligned_slice_integrability K hI2)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [alignedEndpointBulkCoeff,alignedEndpointDerivCoeff,alignedWidthExt,alignedRoofExt,alignedFloorExt,
    alignedRoofMap,alignedFloorMap,planeCart_x,planeCart_y,Set.piecewise,hx,if_true]
  rw [integral_const_mul]
  have h:=slice_endpoint_mean_identity (aligned_width_positive K hx) (aligned_slice_smooth f hf x)
  have he (y : ℝ) : deriv (fun t=>f (planeCart x t)) y=bulkPartial 1 f (planeCart x y) :=
    (aligned_slice_deriv f hf x y).trans (aligned_smooth_vertical_partial hf _)
  simp_rw [he] at h
  have hE : (fun y=>g x*(2*y-K.roof x-K.floor x)/(K.roof x-K.floor x)*bulkPartial 1 f (planeCart x y))=
      fun y=>g x*(((2*y-K.floor x-K.roof x)/(K.roof x-K.floor x))*bulkPartial 1 f (planeCart x y)) := by funext y;ring
  rw [hE,integral_const_mul,←h]
  ring
#print axioms aligned_endpoint_smooth_identity
end RobinFull

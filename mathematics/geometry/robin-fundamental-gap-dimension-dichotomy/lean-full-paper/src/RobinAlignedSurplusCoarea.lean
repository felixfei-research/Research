import RobinAlignedSurfaceCoarea
import RobinAlignedEndpointSurface
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1200000
theorem aligned_roof_surplus_map_ae (K:DiameterAlignedBody) :
    ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)),
      sqrt (1+(deriv K.roof x)^2)*(1-|alignedNy K (alignedRoofMap K x)|)=
        sqrt (1+(deriv K.roof x)^2)-1 := by
  have hL:alignedRoofProjected K≤(alignedSurface K).restrict (alignedRoofSet K):=by
    rw [←Measure.restrict_eq_self_of_ae_mem (aligned_roof_projected_ae K)]
    exact Measure.restrict_mono le_rfl ((Measure.le_add_right le_rfl).trans (aligned_projected_le_surface K))
  have H:=ae_mono hL ((aligned_roof_density_inverse K).and (aligned_roof_density_pos K))
  have hQ:(Measure.QuasiMeasurePreserving (alignedRoofMap K) (volume.restrict (Ioo (0:ℝ) 1)) (alignedRoofProjected K)):=
    (aligned_roof_map_measurable K).quasiMeasurePreserving _
  filter_upwards [hQ.ae H] with x hx
  have h1:alignedNy K (alignedRoofMap K x)*sqrt (1+(deriv K.roof x)^2)=1:=by
    simpa only [alignedRoofWeight,alignedRoofMap,planeCart_x] using hx.1
  rw [abs_of_pos hx.2]
  linarith only [h1]
theorem aligned_floor_surplus_map_ae (K:DiameterAlignedBody) :
    ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)),
      sqrt (1+(deriv K.floor x)^2)*(1-|alignedNy K (alignedFloorMap K x)|)=
        sqrt (1+(deriv K.floor x)^2)-1 := by
  have hL:alignedFloorProjected K≤(alignedSurface K).restrict (alignedFloorSet K):=by
    rw [←Measure.restrict_eq_self_of_ae_mem (aligned_floor_projected_ae K)]
    exact Measure.restrict_mono le_rfl ((Measure.le_add_left le_rfl).trans (aligned_projected_le_surface K))
  have H:=ae_mono hL ((aligned_floor_density_inverse K).and (aligned_floor_density_pos K))
  have hQ:(Measure.QuasiMeasurePreserving (alignedFloorMap K) (volume.restrict (Ioo (0:ℝ) 1)) (alignedFloorProjected K)):=
    (aligned_floor_map_measurable K).quasiMeasurePreserving _
  filter_upwards [hQ.ae H] with x hx
  have h1:-alignedNy K (alignedFloorMap K x)*sqrt (1+(deriv K.floor x)^2)=1:=by
    simpa only [alignedFloorWeight,alignedFloorMap,planeCart_x] using hx.1
  rw [abs_of_neg (neg_pos.mp hx.2)]
  linarith only [h1]
theorem aligned_surplus_coarea (K:DiameterAlignedBody) {f:Point 2→ℝ} (hf:Measurable f)
    (hI:Integrable f (alignedSurface K)) (hZ:∀ z,euclideanX z∉Ioo (0:ℝ) 1→f z=0) :
    (∫ z,(1-|alignedNy K z|)*f z ∂alignedSurface K)=
      (∫ x in Ioo (0:ℝ) 1,(sqrt (1+(deriv K.roof x)^2)-1)*f (alignedRoofMap K x))+
      ∫ x in Ioo (0:ℝ) 1,(sqrt (1+(deriv K.floor x)^2)-1)*f (alignedFloorMap K x) := by
  let N (z:Point 2):=1-|alignedNy K z|
  have hN:Measurable N:=measurable_const.sub (continuous_abs.measurable.comp (aligned_Ny_measurable K))
  have hNI:Integrable (fun z=>N z*f z) (alignedSurface K):=hI.bdd_mul' (c:=1) hN.aestronglyMeasurable
    (by filter_upwards [aligned_Ny_abs_le K] with z hz;unfold N;rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hz)];linarith [abs_nonneg (alignedNy K z)])
  have H:=aligned_surface_coarea_local K (hN.mul hf) hNI (fun z hz=>by rw [hZ z hz,mul_zero])
  change (∫ z,N z*f z ∂alignedSurface K)=_
  rw [H]
  congr 1
  · apply integral_congr_ae
    filter_upwards [aligned_roof_surplus_map_ae K] with x hx
    unfold N
    rw [←mul_assoc,hx]
  · apply integral_congr_ae
    filter_upwards [aligned_floor_surplus_map_ae K] with x hx
    unfold N
    rw [←mul_assoc,hx]
#print axioms aligned_roof_surplus_map_ae
#print axioms aligned_floor_surplus_map_ae
#print axioms aligned_surplus_coarea
end RobinFull

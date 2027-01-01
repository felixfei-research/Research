import RobinBoundedThinAxialEquation
import RobinConvexFiberMean
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1100000
theorem region_hausdorff_indicator_global (D : ℕ→Region 2) (K : Region 2)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0)) :
    ∀ᵐ z ∂(volume:Measure (Point 2)),Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator K z)) := by
  have hAE : ∀ᵐ z ∂(volume:Measure (Point 2)),z∉frontier K.carrier := by
    rw [ae_iff]
    simpa using K.convex.addHaar_frontier (volume:Measure (Point 2))
  filter_upwards [hAE] with z hz
  by_cases hzK:z∈K.carrier
  · have H := region_hausdorff_compact_inside D K h {z} isCompact_singleton (singleton_subset_iff.mpr hzK)
    apply tendsto_const_nhds.congr'
    filter_upwards [H] with n hn
    unfold ambientIndicator
    rw [indicator_of_mem (hn (mem_singleton z)),indicator_of_mem hzK]
  · have hzC : z∉closure K.carrier := by
      intro hC
      apply hz
      change z∈closure K.carrier \ interior K.carrier
      exact ⟨hC,by rwa [K.open_carrier.interior_eq]⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [region_hausdorff_outside D K h hzC] with n hn
    unfold ambientIndicator
    rw [indicator_of_notMem hn,indicator_of_notMem hzK]
theorem bounded_thin_width_readout (K : DiameterAlignedBody) (x : ℝ) :
    boundedThinWidth K x=planarSliceIntegral (boundedThinRegion K) (fun _=>1) x := by
  have hE := convex_fiber_integral (boundedThinRegion K) (fun _=>1) x
  rw [hE]
  by_cases hx : x∈Ioo (0:ℝ) 1
  · let e:=alignedThickness K
    have he : 0<e:=(aligned_thickness_spec K).2.1
    have hS : convexOpenFiber (boundedThinRegion K) x=Ioo (K.floor x/e) (K.roof x/e):=by
      ext y
      change planeCart x y∈(boundedThinRegion K).carrier↔_
      rw [bounded_thin_region_mem]
      simp only [hx,true_and,mem_Ioo]
      constructor
      · intro h
        exact ⟨(div_lt_iff₀ he).mpr (by simpa [mul_comm] using h.1),(lt_div_iff₀ he).mpr (by simpa [mul_comm] using h.2)⟩
      · intro h
        exact ⟨by simpa [mul_comm] using (div_lt_iff₀ he).mp h.1,by simpa [mul_comm] using (lt_div_iff₀ he).mp h.2⟩
    rw [hS,integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_div_of_nonneg_right (aligned_width_positive K hx).le he.le)),smul_eq_mul,mul_one]
    simp [boundedThinWidth,alignedWidthExt,alignedFloorExt,alignedRoofExt,Set.piecewise,hx,e,sub_div]
  · have hS : convexOpenFiber (boundedThinRegion K) x=∅:=by
      ext y
      change (planeCart x y∈(boundedThinRegion K).carrier)↔False
      rw [bounded_thin_region_mem]
      simp [hx]
    simp [hS,boundedThinWidth,alignedWidthExt,alignedFloorExt,alignedRoofExt,Set.piecewise,hx]
theorem convex_fiber_width_ae_limit (D : ℕ→Region 2) (K : Region 2)
    (hBox : ∀ n z,z∈(D n).carrier→|euclideanY z|≤1)
    (hBoxK : ∀ z,z∈K.carrier→|euclideanY z|≤1)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0)) :
    ∀ᵐ x ∂(volume:Measure ℝ),Tendsto (fun n=>planarSliceIntegral (D n) (fun _=>1) x) atTop
      (𝓝 (planarSliceIntegral K (fun _=>1) x)) := by
  have H := region_hausdorff_indicator_global D K h
  have H' : ∀ᵐ p : ℝ×ℝ ∂(volume:Measure (ℝ×ℝ)),
      Tendsto (fun n=>ambientIndicator (D n) (planeCart p.1 p.2)) atTop
        (𝓝 (ambientIndicator K (planeCart p.1 p.2))) :=
    ((euclideanCoordinates_volumePreserving.symm euclideanCoordinates).quasiMeasurePreserving.ae H)
  have HH := Measure.ae_ae_of_ae_prod H'
  filter_upwards [HH] with x hx
  unfold planarSliceIntegral
  apply tendsto_integral_of_dominated_convergence (fun y=>(Icc (-1:ℝ) 1).indicator (fun _=>1) y)
  · intro n
    exact (((measurable_const.indicator (D n).open_carrier.measurableSet).comp robinPlaneCLE.symm.continuous.measurable).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact integrable_indicator_iff measurableSet_Icc |>.mpr (integrable_const _)
  · intro n
    exact ae_of_all _ fun y=>by
      change ‖(D n).carrier.indicator (fun _=>1) (planeCart x y)‖≤_
      by_cases hy : planeCart x y∈(D n).carrier
      · rw [indicator_of_mem hy,indicator_of_mem (show y∈Icc (-1:ℝ) 1 from abs_le.mp (hBox n _ hy))]
        norm_num
      · rw [indicator_of_notMem hy,norm_zero]
        exact indicator_nonneg (fun _ _=>zero_le_one) _
  · exact hx
#print axioms region_hausdorff_indicator_global
#print axioms bounded_thin_width_readout
#print axioms convex_fiber_width_ae_limit
end RobinFull

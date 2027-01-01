import RobinAlignedVerticalGreen
import RobinScalarMeasureUnique
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
def alignedSurface (K : DiameterAlignedBody) : Measure (Point 2) := surfaceMeasure (alignedRobinCentered K)
instance alignedSurface_finite (K : DiameterAlignedBody) : IsFiniteMeasure (alignedSurface K) := by unfold alignedSurface; infer_instance
def alignedNy (K : DiameterAlignedBody) (z : Point 2) : ℝ :=
  outwardCovector (alignedRobinRegion K) (alignedRobinCentered K).center z (planeCart 0 1)
theorem aligned_Ny_measurable (K : DiameterAlignedBody) : Measurable (alignedNy K) :=
  ((ContinuousLinearMap.apply ℝ ℝ (planeCart 0 1)).continuous.measurable).comp
    (outward_covector_measurable (alignedRobinRegion K) (alignedRobinCentered K).center)
theorem aligned_Ny_abs_le (K : DiameterAlignedBody) : ∀ᵐ z ∂alignedSurface K,|alignedNy K z|≤1 := by
  have hE : ‖planeCart 0 1‖=1 := by
    have H := planeCart_dist_sq 0 1 0 0
    have h0 : planeCart 0 0=0:=planeCart_reconstruct 0
    rw [h0,dist_zero_right] at H
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    norm_num at H ⊢
    exact H
  filter_upwards [surface_covector_norm_one (alignedRobinRegion K) (alignedRobinCentered K).inside] with z hz
  have H:=(outwardCovector (alignedRobinRegion K) (alignedRobinCentered K).center z).le_opNorm (planeCart 0 1)
  rw [hz,hE,one_mul,Real.norm_eq_abs] at H
  exact H
def alignedPosNormalMeasure (K : DiameterAlignedBody) := (alignedSurface K).withDensity (fun z=>ENNReal.ofReal (alignedNy K z))
def alignedNegNormalMeasure (K : DiameterAlignedBody) := (alignedSurface K).withDensity (fun z=>ENNReal.ofReal (-alignedNy K z))
theorem aligned_pos_density_le (K : DiameterAlignedBody) : alignedPosNormalMeasure K≤alignedSurface K := by
  have H : ∀ᵐ z ∂alignedSurface K, ENNReal.ofReal (alignedNy K z)≤1 := by
    filter_upwards [aligned_Ny_abs_le K] with z hz
    simpa using ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hz)
  simpa [alignedPosNormalMeasure] using withDensity_mono (μ:=alignedSurface K) H
theorem aligned_neg_density_le (K : DiameterAlignedBody) : alignedNegNormalMeasure K≤alignedSurface K := by
  have H : ∀ᵐ z ∂alignedSurface K, ENNReal.ofReal (-alignedNy K z)≤1 := by
    filter_upwards [aligned_Ny_abs_le K] with z hz
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self (-alignedNy K z)).trans (by simpa using hz))
  simpa [alignedNegNormalMeasure] using withDensity_mono (μ:=alignedSurface K) H
instance alignedPosNormalMeasure_finite (K : DiameterAlignedBody) : IsFiniteMeasure (alignedPosNormalMeasure K) := by
  exact isFiniteMeasure_of_le _ (aligned_pos_density_le K)
instance alignedNegNormalMeasure_finite (K : DiameterAlignedBody) : IsFiniteMeasure (alignedNegNormalMeasure K) := by
  exact isFiniteMeasure_of_le _ (aligned_neg_density_le K)
def alignedRoofProjected (K : DiameterAlignedBody) : Measure (Point 2) :=
  Measure.map (alignedRoofMap K) (volume.restrict (Ioo (0:ℝ) 1))
def alignedFloorProjected (K : DiameterAlignedBody) : Measure (Point 2) :=
  Measure.map (alignedFloorMap K) (volume.restrict (Ioo (0:ℝ) 1))
instance alignedRoofProjected_finite (K : DiameterAlignedBody) : IsFiniteMeasure (alignedRoofProjected K) := by
  unfold alignedRoofProjected
  infer_instance
instance alignedFloorProjected_finite (K : DiameterAlignedBody) : IsFiniteMeasure (alignedFloorProjected K) := by
  unfold alignedFloorProjected
  infer_instance
theorem aligned_vertical_signed_measure (K : DiameterAlignedBody) :
    alignedPosNormalMeasure K+alignedFloorProjected K=alignedNegNormalMeasure K+alignedRoofProjected K := by
  apply planar_finite_measure_unique
  intro φ hφ hC
  have hInt (μ : Measure (Point 2)) [IsFiniteMeasure μ] : Integrable φ μ :=
    hφ.continuous.integrable_of_hasCompactSupport hC
  rw [integral_add_measure (hInt _) (hInt _),integral_add_measure (hInt _) (hInt _)]
  unfold alignedPosNormalMeasure alignedNegNormalMeasure
  have hmP : Measurable (fun z=>ENNReal.ofReal (alignedNy K z)) := ENNReal.measurable_ofReal.comp (aligned_Ny_measurable K)
  have hmN : Measurable (fun z=>ENNReal.ofReal (-alignedNy K z)) := ENNReal.measurable_ofReal.comp (aligned_Ny_measurable K).neg
  rw [integral_withDensity_eq_integral_toReal_smul (μ:=alignedSurface K) hmP (ae_of_all _ fun _=>ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (μ:=alignedSurface K) hmN (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal',smul_eq_mul]
  have hP : Integrable (fun z=>max (alignedNy K z) 0*φ z) (alignedSurface K) := by
    have H:=hInt (alignedSurface K)
    apply H.bdd_mul' (c:=1) ((aligned_Ny_measurable K).max measurable_const).aestronglyMeasurable
    filter_upwards [aligned_Ny_abs_le K] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans hz) zero_le_one
  have hN : Integrable (fun z=>max (-alignedNy K z) 0*φ z) (alignedSurface K) := by
    have H:=hInt (alignedSurface K)
    apply H.bdd_mul' (c:=1) ((aligned_Ny_measurable K).neg.max measurable_const).aestronglyMeasurable
    filter_upwards [aligned_Ny_abs_le K] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self (-alignedNy K z)).trans (by simpa using hz)) zero_le_one
  have he : (∫ z,max (alignedNy K z) 0*φ z ∂alignedSurface K)-
      (∫ z,max (-alignedNy K z) 0*φ z ∂alignedSurface K)=
      ∫ z,φ z*alignedNy K z ∂alignedSurface K := by
    rw [←integral_sub hP hN]
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : 0≤alignedNy K z
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
    · rw [max_eq_right (le_of_not_ge h),max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]; ring
  have H:=aligned_vertical_green K hφ hC
  rw [smooth_surface_gauss_green (alignedRobinRegion K) (alignedRobinCentered K).inside (by norm_num) (planeCart 0 1) hφ hC] at H
  change (∫ z,φ z*alignedNy K z ∂alignedSurface K)=_ at H
  rw [←he] at H
  unfold alignedRoofProjected alignedFloorProjected
  rw [integral_map (aligned_floor_map_measurable K).aemeasurable hφ.continuous.aestronglyMeasurable,
    integral_map (aligned_roof_map_measurable K).aemeasurable hφ.continuous.aestronglyMeasurable]
  have hRf : Integrable (φ∘alignedRoofMap K) (volume.restrict (Ioo (0:ℝ) 1)) :=
    (hφ.continuous.integrable_of_hasCompactSupport hC : Integrable φ (alignedRoofProjected K)).comp_aemeasurable (aligned_roof_map_measurable K).aemeasurable
  have hFl : Integrable (φ∘alignedFloorMap K) (volume.restrict (Ioo (0:ℝ) 1)) :=
    (hφ.continuous.integrable_of_hasCompactSupport hC : Integrable φ (alignedFloorProjected K)).comp_aemeasurable (aligned_floor_map_measurable K).aemeasurable
  change _ = ∫ x, (φ∘alignedRoofMap K) x - (φ∘alignedFloorMap K) x ∂(volume.restrict (Ioo (0:ℝ) 1)) at H
  rw [integral_sub hRf hFl] at H
  simp only [Function.comp_apply] at H
  linarith
#print axioms aligned_Ny_abs_le
#print axioms aligned_pos_density_le
#print axioms aligned_neg_density_le
#print axioms aligned_vertical_signed_measure
end RobinFull

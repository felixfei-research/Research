import RobinAlignedProjectionSplit
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 700000
theorem real_pos_neg_parts (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
  by_cases h : 0≤x
  · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h]
  · have H : x≤0:=le_of_not_ge h
    simp [max_eq_right H,max_eq_left (neg_nonneg.mpr H),abs_of_nonpos H]
theorem aligned_projected_le_surface (K : DiameterAlignedBody) :
    alignedRoofProjected K+alignedFloorProjected K≤alignedSurface K := by
  rw [←aligned_pos_normal_eq_roof,←aligned_neg_normal_eq_floor]
  unfold alignedPosNormalMeasure alignedNegNormalMeasure
  have hm : Measurable (fun z=>ENNReal.ofReal (alignedNy K z)) := ENNReal.measurable_ofReal.comp (aligned_Ny_measurable K)
  rw [←withDensity_add_left hm]
  have H : (fun z=>ENNReal.ofReal (alignedNy K z)) + (fun z=>ENNReal.ofReal (-alignedNy K z))
      ≤ᶠ[ae (alignedSurface K)] (fun _=>1) := by
    filter_upwards [aligned_Ny_abs_le K] with z hz
    change ENNReal.ofReal (alignedNy K z)+ENNReal.ofReal (-alignedNy K z)≤1
    by_cases h : 0≤alignedNy K z
    · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h),add_zero,←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hz)
    · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h),zero_add,←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans hz)
  simpa using withDensity_mono H
theorem aligned_surface_integral_lower (K : DiameterAlignedBody) {f : Point 2→ℝ}
    (hf : Integrable f (alignedSurface K)) (hfm : Measurable f) (hf0 : ∀ z,0≤f z) :
    (∫ x in Ioo (0:ℝ) 1,f (alignedRoofMap K x)+f (alignedFloorMap K x))≤∫ z,f z ∂alignedSurface K := by
  have H:=aligned_projected_le_surface K
  have hp : Integrable f (alignedRoofProjected K) := hf.mono_measure ((Measure.le_add_right le_rfl).trans H)
  have hn : Integrable f (alignedFloorProjected K) := hf.mono_measure ((Measure.le_add_left le_rfl).trans H)
  have hi:=integral_mono_measure H (ae_of_all _ hf0) hf
  rw [integral_add_measure hp hn] at hi
  have hpi : Integrable (fun x=>f (alignedRoofMap K x)) (volume.restrict (Ioo (0:ℝ) 1)) :=
    hp.comp_aemeasurable (aligned_roof_map_measurable K).aemeasurable
  have hni : Integrable (fun x=>f (alignedFloorMap K x)) (volume.restrict (Ioo (0:ℝ) 1)) :=
    hn.comp_aemeasurable (aligned_floor_map_measurable K).aemeasurable
  unfold alignedRoofProjected alignedFloorProjected at hi
  rw [integral_map (aligned_roof_map_measurable K).aemeasurable hfm.aestronglyMeasurable,
    integral_map (aligned_floor_map_measurable K).aemeasurable hfm.aestronglyMeasurable] at hi
  rw [integral_add hpi hni]
  exact hi
#print axioms real_pos_neg_parts
#print axioms aligned_projected_le_surface
#print axioms aligned_surface_integral_lower
end RobinFull

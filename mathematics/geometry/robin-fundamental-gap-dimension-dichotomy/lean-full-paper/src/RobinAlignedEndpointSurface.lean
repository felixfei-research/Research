import RobinAlignedEndpointWeights
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
theorem aligned_projected_surface_readout (K : DiameterAlignedBody) {f : Point 2→ℝ}
    (hf : Measurable f) (hI : Integrable f (alignedSurface K)) :
    (∫ z,|alignedNy K z| * f z ∂alignedSurface K)=
      (∫ x in Ioo (0:ℝ) 1,f (alignedRoofMap K x))+
        ∫ x in Ioo (0:ℝ) 1,f (alignedFloorMap K x) := by
  have hP : Integrable (fun z=>max (alignedNy K z) 0*f z) (alignedSurface K) := by
    apply hI.bdd_mul' (c:=1) ((aligned_Ny_measurable K).max measurable_const).aestronglyMeasurable
    filter_upwards [aligned_Ny_abs_le K] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans hz) zero_le_one
  have hN : Integrable (fun z=>max (-alignedNy K z) 0*f z) (alignedSurface K) := by
    apply hI.bdd_mul' (c:=1) ((aligned_Ny_measurable K).neg.max measurable_const).aestronglyMeasurable
    filter_upwards [aligned_Ny_abs_le K] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self (-alignedNy K z)).trans (by simpa using hz)) zero_le_one
  have hE : (∫ z,|alignedNy K z| * f z ∂alignedSurface K)=
      (∫ z,max (alignedNy K z) 0*f z ∂alignedSurface K)+(∫ z,max (-alignedNy K z) 0*f z ∂alignedSurface K) := by
    rw [←integral_add hP hN]
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : 0≤alignedNy K z
    · rw [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h),zero_mul,add_zero]
    · have h':=le_of_not_ge h
      rw [abs_of_nonpos h',max_eq_right h',max_eq_left (neg_nonneg.mpr h'),zero_mul,zero_add]
  rw [hE]
  have hP' : (∫ z,max (alignedNy K z) 0*f z ∂alignedSurface K)=∫ z,f z ∂alignedPosNormalMeasure K:=by
    unfold alignedPosNormalMeasure
    have hm : Measurable (fun z=>ENNReal.ofReal (alignedNy K z)):=ENNReal.measurable_ofReal.comp (aligned_Ny_measurable K)
    rw [integral_withDensity_eq_integral_toReal_smul (μ:=alignedSurface K) hm (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
    simp [ENNReal.toReal_ofReal',smul_eq_mul]
  have hN' : (∫ z,max (-alignedNy K z) 0*f z ∂alignedSurface K)=∫ z,f z ∂alignedNegNormalMeasure K:=by
    unfold alignedNegNormalMeasure
    have hm : Measurable (fun z=>ENNReal.ofReal (-alignedNy K z)):=ENNReal.measurable_ofReal.comp (aligned_Ny_measurable K).neg
    rw [integral_withDensity_eq_integral_toReal_smul (μ:=alignedSurface K) hm (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
    simp [ENNReal.toReal_ofReal',smul_eq_mul]
  rw [hP',hN',aligned_pos_normal_eq_roof,aligned_neg_normal_eq_floor]
  unfold alignedRoofProjected alignedFloorProjected
  rw [integral_map (aligned_roof_map_measurable K).aemeasurable hf.aestronglyMeasurable,
    integral_map (aligned_floor_map_measurable K).aemeasurable hf.aestronglyMeasurable]
theorem aligned_projected_surface_factor {d n : ℝ} (hn : 0≤n) (hN : n≤1)
    (h : n*Real.sqrt (1+d^2)=1) : 1-n≤d^2 := by
  have hS : 1≤Real.sqrt (1+d^2) := by
    apply (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith
  have hS' : Real.sqrt (1+d^2)-1≤d^2 := by
    nlinarith [Real.sq_sqrt (show 0≤1+d^2 by positivity)]
  have H:=mul_le_mul hN hS' (by linarith) zero_le_one
  nlinarith
theorem aligned_normal_trim_deficit (K : DiameterAlignedBody) {a : ℝ} (ha : 0<a) :
    ∀ᵐ z ∂alignedSurface K,euclideanX z∈Ioo a (1-a)→
      1-|alignedNy K z|≤(alignedThickness K/a)^2 := by
  have hRoof : ∀ᵐ z ∂(alignedSurface K).restrict (alignedRoofSet K),
      euclideanX z∈Ioo a (1-a)→1-|alignedNy K z|≤(alignedThickness K/a)^2 := by
    filter_upwards [aligned_roof_density_inverse K,aligned_roof_density_pos K,
      ae_restrict_of_ae (aligned_Ny_abs_le K)] with z he hp hB hx
    have T:=aligned_projected_surface_factor hp.le (by simpa only [abs_of_pos hp] using hB) he
    rw [abs_of_pos hp]
    exact T.trans (by
      have H:=pow_le_pow_left₀ (abs_nonneg _) (aligned_roof_floor_slope_bound K ha hx).1 2
      simpa only [sq_abs] using H)
  have hFloor : ∀ᵐ z ∂(alignedSurface K).restrict (alignedFloorSet K),
      euclideanX z∈Ioo a (1-a)→1-|alignedNy K z|≤(alignedThickness K/a)^2 := by
    filter_upwards [aligned_floor_density_inverse K,aligned_floor_density_pos K,
      ae_restrict_of_ae (aligned_Ny_abs_le K)] with z he hp hB hx
    have hn : alignedNy K z<0:=neg_pos.mp hp
    have T:=aligned_projected_surface_factor hp.le (by simpa only [abs_of_neg hn] using hB) he
    rw [abs_of_neg hn]
    exact T.trans (by
      have H:=pow_le_pow_left₀ (abs_nonneg _) (aligned_roof_floor_slope_bound K ha hx).2 2
      simpa only [sq_abs] using H)
  rw [ae_restrict_iff' (aligned_roof_set_measurable K)] at hRoof
  rw [ae_restrict_iff' (aligned_floor_set_measurable K)] at hFloor
  filter_upwards [hRoof,hFloor,radial_surface_supported (alignedRobinCentered K)] with z hR hF hz hx
  have hI : euclideanX z∈Ioo (0:ℝ) 1:=⟨ha.trans hx.1,hx.2.trans (by linarith)⟩
  rcases aligned_frontier_graph_cover K hz hI with H|H
  · exact hR H hx
  · exact hF H hx
#print axioms aligned_projected_surface_readout
#print axioms aligned_projected_surface_factor
#print axioms aligned_normal_trim_deficit
end RobinFull

import SteklovIntegratedRadialBounds

noncomputable section
open Set Metric MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace SharpSteklov

theorem steklov_uniform_radius (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) :
    ∃ m M : ℝ,0<m ∧∀ (i : Fin 4) t, t∈Icc (-1:ℝ) 1 →
      m≤steklovRadialRadius K c i t ∧ steklovRadialRadius K c i t≤M := by
  choose m M hm h using fun i=>steklov_square_radius_bounds K hc i
  obtain ⟨i,hi,hmin⟩ := (Finset.univ : Finset (Fin 4)).exists_min_image m Finset.univ_nonempty
  obtain ⟨j,hj,hmax⟩ := (Finset.univ : Finset (Fin 4)).exists_max_image M Finset.univ_nonempty
  exact ⟨m i,M j,hm i,fun k t ht=>⟨(hmin k (Finset.mem_univ k)).trans (h k t ht).1,
    (h k t ht).2.trans (hmax k (Finset.mem_univ k))⟩⟩

theorem steklov_uniform_boundary_chart_upper (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) :
    ∃ C : ℝ≥0,∀ (i : Fin 4) (g : Plane→ℝ≥0∞),Measurable g →
      (∫⁻ z in steklovRadialChart K c i '' Icc (-1:ℝ) 1,g z ∂Measure.hausdorffMeasure 1) ≤
        (C:ℝ≥0∞)*(∫⁻ t in Icc (-1:ℝ) 1,g (steklovRadialChart K c i t)) := by
  choose C H using fun i=>steklov_boundary_sector_integral_upper K hc i
  obtain ⟨j,hj,hmax⟩ := (Finset.univ : Finset (Fin 4)).exists_max_image C Finset.univ_nonempty
  refine ⟨C j,fun i g hg=>(H i g hg).trans ?_⟩
  gcongr
  exact hmax i (Finset.mem_univ i)

theorem steklov_uniform_boundary_chart_lower (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) :
    ∃ D : ℝ≥0,∀ (i : Fin 4) (g : Plane→ℝ≥0∞),Measurable g →
      (∫⁻ t in Icc (-1:ℝ) 1,g (steklovRadialChart K c i t)) ≤
        (D:ℝ≥0∞)*(∫⁻ z in steklovRadialChart K c i '' Icc (-1:ℝ) 1,g z ∂Measure.hausdorffMeasure 1) := by
  choose D H using fun i=>steklov_boundary_sector_integral_lower K hc i
  obtain ⟨j,hj,hmax⟩ := (Finset.univ : Finset (Fin 4)).exists_max_image D Finset.univ_nonempty
  refine ⟨D j,fun i g hg=>(H i g hg).trans ?_⟩
  gcongr
  exact hmax i (Finset.mem_univ i)

theorem steklov_boundary_charts_cover_integral (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (g : Plane→ℝ≥0∞) :
    (∫⁻ z in frontier K.carrier,g z ∂Measure.hausdorffMeasure 1) ≤
      ∑ i : Fin 4, ∫⁻ z in steklovRadialChart K c i '' Icc (-1:ℝ) 1,g z ∂Measure.hausdorffMeasure 1 := by
  rw [steklov_frontier_chart_cover K hc]
  exact (lintegral_iUnion_le _ _).trans_eq (tsum_fintype _)

theorem steklov_bulk_sectors_cover_integral (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (g : Plane→ℝ≥0∞) :
    (∫⁻ z in interior K.carrier,g z) ≤
      ∑ i : Fin 4, ∫⁻ z in steklovPhysicalSector K c i,g z := by
  have he : interior K.carrier \ ({c}:Set Plane)=ᵐ[(volume:Measure Plane)] interior K.carrier :=
    diff_ae_eq_self.2 (measure_mono_null inter_subset_right (measure_singleton c))
  rw [←setLIntegral_congr he]
  exact (lintegral_mono_set (steklov_physical_sector_cover K hc)).trans
    ((lintegral_iUnion_le _ _).trans_eq (tsum_fintype _))

#print axioms steklov_uniform_radius
#print axioms steklov_uniform_boundary_chart_upper
#print axioms steklov_uniform_boundary_chart_lower
#print axioms steklov_boundary_charts_cover_integral
#print axioms steklov_bulk_sectors_cover_integral
end SharpSteklov

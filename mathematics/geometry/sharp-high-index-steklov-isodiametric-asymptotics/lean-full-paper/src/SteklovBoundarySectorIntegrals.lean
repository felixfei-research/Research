import SteklovPhysicalRadialBounds

noncomputable section
open Set Metric MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace SharpSteklov

theorem steklov_radial_chart_continuous (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (i : Fin 4) :
    Continuous (steklovRadialChart K c i) := by
  unfold steklovRadialChart
  exact continuous_const.add ((steklov_radius_continuous K hc i).smul (steklov_square_direction_lip i).continuous)

theorem steklov_boundary_sector_integral_upper (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (i : Fin 4) :
    ∃ C : ℝ≥0, ∀ g : Plane→ℝ≥0∞, Measurable g →
      (∫⁻ z in steklovRadialChart K c i '' Icc (-1:ℝ) 1,g z ∂Measure.hausdorffMeasure 1) ≤
        (C:ℝ≥0∞)*(∫⁻ t in Icc (-1:ℝ) 1,g (steklovRadialChart K c i t)) := by
  obtain ⟨C,hC⟩ := steklov_square_chart_measure_upper K hc i
  refine ⟨C,fun g hg=>?_⟩
  have H := lintegral_mono' hC (fun _=>le_rfl : g≤g)
  rwa [lintegral_smul_measure,lintegral_map hg (steklov_radial_chart_continuous K hc i).measurable] at H

theorem steklov_boundary_sector_integral_lower (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (i : Fin 4) :
    ∃ D : ℝ≥0, ∀ g : Plane→ℝ≥0∞, Measurable g →
      (∫⁻ t in Icc (-1:ℝ) 1,g (steklovRadialChart K c i t)) ≤
        (D:ℝ≥0∞)*(∫⁻ z in steklovRadialChart K c i '' Icc (-1:ℝ) 1,g z ∂Measure.hausdorffMeasure 1) := by
  obtain ⟨D,hD⟩ := steklov_square_chart_measure_lower K hc i
  let γ:=steklovRadialChart K c i
  let ψ:=steklovSquareChartInv c i
  let S:=γ '' Icc (-1:ℝ) 1
  let μ:=(Measure.hausdorffMeasure (X:=Plane) 1).restrict S
  have hS : MeasurableSet S := (isCompact_Icc.image (steklov_radial_chart_continuous K hc i)).measurableSet
  obtain ⟨C,hC⟩:=steklov_square_chart_inverse_lip K hc i
  have hψ : AEMeasurable ψ μ:=hC.continuousOn.aemeasurable hS
  refine ⟨D,fun g hg=>?_⟩
  have hG : Measurable (fun t=>g (γ t)) :=
    hg.comp (steklov_radial_chart_continuous K hc i).measurable
  have H := lintegral_mono' hD (fun _=>le_rfl : (fun t=>g (γ t))≤(fun t=>g (γ t)))
  rw [lintegral_smul_measure,lintegral_map' hG.aemeasurable hψ] at H
  have he : (fun z=>g (γ (ψ z)))=ᵐ[μ] g := by
    filter_upwards [ae_restrict_mem (μ:=Measure.hausdorffMeasure 1) hS] with z hz
    obtain ⟨t,ht,rfl⟩:=hz
    have hInv := steklov_square_chart_inv K hc i t
    change g (γ (ψ (γ t)))=g (γ t)
    have Hinv : ψ (γ t)=t := hInv
    rw [Hinv]
  rwa [lintegral_congr_ae he] at H

#print axioms steklov_boundary_sector_integral_upper
#print axioms steklov_boundary_sector_integral_lower
end SharpSteklov

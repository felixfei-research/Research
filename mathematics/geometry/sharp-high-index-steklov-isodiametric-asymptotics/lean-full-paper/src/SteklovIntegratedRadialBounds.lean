import SteklovBoundarySectorIntegrals

noncomputable section
open Set Metric MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace SharpSteklov

theorem steklov_radial_trace_integrated (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (i : Fin 4) {u : Plane→ℝ} (hu : ContDiff ℝ 1 u)
    {m M δ : ℝ} (hm : 0<m) (hR : ∀ t∈Icc (-1:ℝ) 1,
      m≤steklovRadialRadius K c i t ∧ steklovRadialRadius K c i t≤M)
    (hδ : 0<δ) (hδ2 : δ≤1/2) :
    ENNReal.ofReal (δ*m^2)*(∫⁻ t in Icc (-1:ℝ) 1,steklovMassDensity u (steklovRadialChart K c i t)) ≤
      ENNReal.ofReal 4*(∫⁻ z in steklovPhysicalSector K c i,steklovMassDensity u z)+
      ENNReal.ofReal (4*δ^2*M^2)*(∫⁻ z in steklovPhysicalSector K c i,steklovEnergyDensity u z) := by
  let γ:=steklovRadialChart K c i
  have hg:=steklov_massDensity_measurable hu
  have hE:=steklov_energyDensity_measurable hu
  have hA : Measurable (fun t=>steklovMassDensity u (γ t)) :=
    hg.comp (steklov_radial_chart_continuous K hc i).measurable
  have hB:=steklov_radial_integral_measurable K hc i _ hg
  have hC:=steklov_radial_integral_measurable K hc i _ hE
  rw [←steklov_physical_sector_lintegral K hc i _ hg,←steklov_physical_sector_lintegral K hc i _ hE]
  change ENNReal.ofReal (δ*m^2)*(∫⁻ t in Icc (-1:ℝ) 1,steklovMassDensity u (γ t))≤
    ENNReal.ofReal 4*(∫⁻ t in Icc (-1:ℝ) 1,steklovRadialIntegral K c i (steklovMassDensity u) t)+
      ENNReal.ofReal (4*δ^2*M^2)*(∫⁻ t in Icc (-1:ℝ) 1,steklovRadialIntegral K c i (steklovEnergyDensity u) t)
  rw [←lintegral_const_mul _ hA,←lintegral_const_mul _ hB,←lintegral_const_mul _ hC,
    ←lintegral_add_left (measurable_const.mul hB)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
  exact steklov_radial_point_trace K hc i hu hm (hR t ht).1 (hR t ht).2 hδ hδ2 ht

theorem steklov_radial_coercive_integrated (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (i : Fin 4) {u : Plane→ℝ} (hu : ContDiff ℝ 1 u)
    {M : ℝ} (hR : ∀ t∈Icc (-1:ℝ) 1,steklovRadialRadius K c i t≤M) :
    (∫⁻ z in steklovPhysicalSector K c i,steklovMassDensity u z) ≤
      ENNReal.ofReal (M^2)*(∫⁻ t in Icc (-1:ℝ) 1,steklovMassDensity u (steklovRadialChart K c i t))+
      ENNReal.ofReal (2*M^2)*(∫⁻ z in steklovPhysicalSector K c i,steklovEnergyDensity u z) := by
  let γ:=steklovRadialChart K c i
  have hg:=steklov_massDensity_measurable hu
  have hE:=steklov_energyDensity_measurable hu
  have hA : Measurable (fun t=>steklovMassDensity u (γ t)) :=
    hg.comp (steklov_radial_chart_continuous K hc i).measurable
  have hC:=steklov_radial_integral_measurable K hc i _ hE
  rw [←steklov_physical_sector_lintegral K hc i _ hg,←steklov_physical_sector_lintegral K hc i _ hE]
  change (∫⁻ t in Icc (-1:ℝ) 1,steklovRadialIntegral K c i (steklovMassDensity u) t)≤
    ENNReal.ofReal (M^2)*(∫⁻ t in Icc (-1:ℝ) 1,steklovMassDensity u (γ t))+
      ENNReal.ofReal (2*M^2)*(∫⁻ t in Icc (-1:ℝ) 1,steklovRadialIntegral K c i (steklovEnergyDensity u) t)
  rw [←lintegral_const_mul _ hA,←lintegral_const_mul _ hC,
    ←lintegral_add_left (measurable_const.mul hA)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
  exact steklov_radial_point_coercive K hc i hu (hR t ht) ht

#print axioms steklov_radial_trace_integrated
#print axioms steklov_radial_coercive_integrated
end SharpSteklov

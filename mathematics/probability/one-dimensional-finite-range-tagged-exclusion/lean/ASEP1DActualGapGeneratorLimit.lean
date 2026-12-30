import ASEP1DActualAmbientTwoSided
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem actualGapGenerator_integral_tendstoAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ) (hF:gapCylinderSupport V F) (hM:Measurable F)
    (C:ℝ) (hC:∀g,|F g|≤C):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀s t:NNReal,s≤t→
      Tendsto (fun N:ℕ=>∫v in (s:ℝ)..(t:ℝ),orderEnvGenerator S p N L (fun ξ=>F (gapSequence (orderClamp N ξ))) (actualAmbientOrderEnvAdapted S v.toNNReal a)) atTop
      (𝓝 (∫v in (s:ℝ)..(t:ℝ),orderGapGenerator S p L V F (actualAmbientOrderEnvAdapted S v.toNNReal a))):=by
  filter_upwards [actualAmbientOrderEnv_twoSidedAE S hS ρ hρ hρ1 p hp] with a ha
  intro s t hst
  let M:ℝ:=(∑z∈S,p z)*((2*V.card+3)*(2*L+1).toNat:ℕ)*(2*C)
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]
  apply tendsto_integral_of_dominated_convergence (fun _=>M)
  · intro N
    have hq:Measurable (fun v:ℝ=>((a,v.toNNReal):PathTime S)):=measurable_const.prodMk (show Measurable Real.toNNReal by fun_prop)
    have hm0:Measurable (fun q:PathTime S=>actualAmbientOrderEnvAdapted S q.2 q.1):=actualAmbientOrderEnvAdapted_jointMeasurable S
    have hm:=hm0.comp hq
    change Measurable (fun v:ℝ=>actualAmbientOrderEnvAdapted S v.toNNReal a) at hm
    exact ((orderEnvGenerator_measurable S p N L _ (hM.comp (gapSequence_measurable.comp (orderClamp_measurable N)))).comp hm).stronglyMeasurable.aestronglyMeasurable
  · exact integrable_const _
  · intro N
    exact Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact orderGapClampGenerator_bound S p hp N L (Int.natCast_nonneg _) hZ V F hF C hC _
  · exact Eventually.of_forall fun v=>tendsto_const_nhds.congr' ((gapClampGenerator_eventual S p L hL hZ V F hF _ (ha v.toNNReal)).mono fun N h=>h.symm)
theorem actualGapGenerator_expectation_tendsto (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ) (hF:gapCylinderSupport V F) (hM:Measurable F)
    (C:ℝ) (hC:∀g,|F g|≤C) (s t:NNReal) (hst:s≤t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))):
    Tendsto (fun N:ℕ=>∫a in B,(∫v in (s:ℝ)..(t:ℝ),orderEnvGenerator S p N L (fun ξ=>F (gapSequence (orderClamp N ξ))) (actualAmbientOrderEnvAdapted S v.toNNReal a)) ∂pathLaw S ρ hρ hρ1 p hp) atTop
      (𝓝 (∫a in B,(∫v in (s:ℝ)..(t:ℝ),orderGapGenerator S p L V F (actualAmbientOrderEnvAdapted S v.toNNReal a)) ∂pathLaw S ρ hρ hρ1 p hp)):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let M:ℝ:=(∑z∈S,p z)*((2*V.card+3)*(2*L+1).toNat:ℕ)*(2*C)
  apply tendsto_integral_of_dominated_convergence (fun _=>M*|(t:ℝ)-(s:ℝ)|)
  · intro N
    exact (jointlyMeasurable_intervalIntegral (fun a v=>orderEnvGenerator S p N L (fun ξ=>F (gapSequence (orderClamp N ξ))) (actualAmbientOrderEnvAdapted S v a))
      ((orderEnvGenerator_measurable S p N L _ (hM.comp (gapSequence_measurable.comp (orderClamp_measurable N)))).comp (actualAmbientOrderEnvAdapted_jointMeasurable S)) s t hst).stronglyMeasurable.aestronglyMeasurable
  · exact integrable_const _
  · intro N
    exact Eventually.of_forall fun a=>intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv=>by rw [Real.norm_eq_abs];exact orderGapClampGenerator_bound S p hp N L (Int.natCast_nonneg _) hZ V F hF C hC _)
  · apply ae_restrict_of_ae
    filter_upwards [actualGapGenerator_integral_tendstoAE S hS ρ hρ hρ1 p hp L hL hZ V F hF hM C hC] with a ha
    exact ha s t hst
#print axioms actualGapGenerator_integral_tendstoAE
#print axioms actualGapGenerator_expectation_tendsto
end
end ASEP1D

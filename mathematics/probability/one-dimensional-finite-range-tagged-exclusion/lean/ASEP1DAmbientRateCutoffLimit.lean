import ASEP1DAmbientCutoffExpectation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 12000000
theorem ambientRateCutoff_integral_boundAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R L:ℤ) (hR:0≤R) (hZ:∀z∈S,|z|≤L) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F)
    (C:ℝ) (hC:∀η,|F η|≤C) (φ:ℝ→ℝ) (hφ:φ 0=0) (hφB:∀x:ℝ,|x|≤2*C→|φ x|≤2*C):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀s t:NNReal,∀K:ℕ,
      |∫v in (s:ℝ)..(t:ℝ),ambientRateCutoff S p F φ a v.toNNReal K|≤ambientRateBound S p R L C*|(t:ℝ)-(s:ℝ)|:=by
  filter_upwards [ambientRateCutoff_boundAE S hS ρ hρ hρ1 p hp R L hR hZ F hF C hC φ hφ hφB] with a ha
  intro s t K
  rw [←Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv=>by simpa [Real.norm_eq_abs] using ha v.toNNReal K)
theorem ambientRateCutoff_integral_tendstoAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R L:ℤ) (hR:0≤R) (hZ:∀z∈S,|z|≤L) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (hM:Measurable F)
    (C:ℝ) (hC:∀η,|F η|≤C) (φ:ℝ→ℝ) (hφ:φ 0=0) (hφM:Measurable φ) (hφB:∀x:ℝ,|x|≤2*C→|φ x|≤2*C):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀s t:NNReal,s≤t→
      Tendsto (fun K:ℕ=>∫v in (s:ℝ)..(t:ℝ),ambientRateCutoff S p F φ a v.toNNReal K) atTop
        (𝓝 (∫v in (s:ℝ)..(t:ℝ),ambientTransformedGenerator S p F φ R L (actualAmbientOrderEnv S a v.toNNReal))):=by
  filter_upwards [ambientRateCutoff_boundAE S hS ρ hρ hρ1 p hp R L hR hZ F hF C hC φ hφ hφB,
    ambientRateCutoff_eventuallyAE S hS ρ hρ hρ1 p hp R L hR hZ F hF φ hφ] with a hb he
  intro s t hst
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]
  apply tendsto_integral_of_dominated_convergence (fun _=>ambientRateBound S p R L C)
  · intro K
    exact ((ambientRateCutoff_jointMeasurable S p F hM φ hφM K).comp (measurable_const.prodMk (show Measurable Real.toNNReal by fun_prop))).stronglyMeasurable.aestronglyMeasurable
  · exact integrable_const _
  · intro K
    exact Eventually.of_forall fun v=>by simpa [Real.norm_eq_abs] using hb v.toNNReal K
  · exact Eventually.of_forall fun v=>tendsto_const_nhds.congr' ((he v.toNNReal).mono fun K h=>h.symm)
theorem ambientRateCutoff_expectation_tendsto (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R L:ℤ) (hR:0≤R) (hZ:∀z∈S,|z|≤L) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (hM:Measurable F)
    (C:ℝ) (hC:∀η,|F η|≤C) (φ:ℝ→ℝ) (hφ:φ 0=0) (hφM:Measurable φ) (hφB:∀x:ℝ,|x|≤2*C→|φ x|≤2*C)
    (s t:NNReal) (hst:s≤t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))):
    Tendsto (fun K:ℕ=>∫a in B,(∫v in (s:ℝ)..(t:ℝ),ambientRateCutoff S p F φ a v.toNNReal K) ∂pathLaw S ρ hρ hρ1 p hp) atTop
      (𝓝 (∫a in B,(∫v in (s:ℝ)..(t:ℝ),ambientTransformedGenerator S p F φ R L (actualAmbientOrderEnv S a v.toNNReal)) ∂pathLaw S ρ hρ hρ1 p hp)):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  apply tendsto_integral_of_dominated_convergence (fun _=>ambientRateBound S p R L C*|(t:ℝ)-(s:ℝ)|)
  · intro K
    exact (jointlyMeasurable_intervalIntegral (fun a v=>ambientRateCutoff S p F φ a v K) (ambientRateCutoff_jointMeasurable S p F hM φ hφM K) s t hst).stronglyMeasurable.aestronglyMeasurable
  · exact integrable_const _
  · intro K
    apply ae_restrict_of_ae
    filter_upwards [ambientRateCutoff_integral_boundAE S hS ρ hρ hρ1 p hp R L hR hZ F hF C hC φ hφ hφB] with a ha
    simpa [Real.norm_eq_abs] using ha s t K
  · apply ae_restrict_of_ae
    filter_upwards [ambientRateCutoff_integral_tendstoAE S hS ρ hρ hρ1 p hp R L hR hZ F hF hM C hC φ hφ hφM hφB] with a ha
    exact ha s t hst
#print axioms ambientRateCutoff_integral_boundAE
#print axioms ambientRateCutoff_integral_tendstoAE
#print axioms ambientRateCutoff_expectation_tendsto
end
end ASEP1D

import ASEP1DLabFieldCutoffDomination
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labFieldRateCutoff_integral_bound (S D:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0)
    (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal) (K:ℕ):
    |∫v in (s:ℝ)..(t:ℝ),labFieldRateCutoff S p q a v.toNNReal K|≤labFieldRateBound S D p C*|(t:ℝ)-(s:ℝ)|:=by
  rw [←Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro v hv
  rw [Real.norm_eq_abs,labFieldRateCutoff_reindex S hS p q a]
  exact labFieldRate_bound S D _ p hp q hq C hC hBq _
theorem labFieldRateCutoff_integral_tendsto (S D:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0)
    (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal) (hst:s≤t):
      Tendsto (fun K:ℕ=>∫v in (s:ℝ)..(t:ℝ),labFieldRateCutoff S p q a v.toNNReal K) atTop
        (𝓝 (∫v in (s:ℝ)..(t:ℝ),labFieldRate S D p q (actualLabOccupation S a v.toNNReal))):=by
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]
  apply tendsto_integral_of_dominated_convergence (fun _=>labFieldRateBound S D p C)
  · intro K
    exact ((labFieldRateCutoff_jointMeasurable S p q K).comp (measurable_const.prodMk (show Measurable Real.toNNReal by fun_prop))).stronglyMeasurable.aestronglyMeasurable
  · exact integrable_const _
  · intro K
    exact Eventually.of_forall fun v=>by
      rw [Real.norm_eq_abs,labFieldRateCutoff_reindex S hS p q a]
      exact labFieldRate_bound S D _ p hp q hq C hC hBq _
  · exact Eventually.of_forall fun v=>tendsto_const_nhds.congr' ((labFieldRateCutoff_eventually S D hS p q hq a v.toNNReal).mono fun K h=>h.symm)
theorem labFieldRateCutoff_expectation_tendsto (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C)
    (s t:NNReal) (hst:s≤t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))):
    Tendsto (fun K:ℕ=>∫a in B,(∫v in (s:ℝ)..(t:ℝ),labFieldRateCutoff S p q a v.toNNReal K) ∂pathLaw S ρ hρ hρ1 p hp) atTop
      (𝓝 (∫a in B,(∫v in (s:ℝ)..(t:ℝ),labFieldRate S D p q (actualLabOccupation S a v.toNNReal)) ∂pathLaw S ρ hρ hρ1 p hp)):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  apply tendsto_integral_of_dominated_convergence (fun _=>labFieldRateBound S D p C*|(t:ℝ)-(s:ℝ)|)
  · intro K
    exact (jointlyMeasurable_intervalIntegral (fun a v=>labFieldRateCutoff S p q a v K) (labFieldRateCutoff_jointMeasurable S p q K) s t hst).stronglyMeasurable.aestronglyMeasurable
  · exact integrable_const _
  · intro K
    exact Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact labFieldRateCutoff_integral_bound S D hS p hp q hq C hC hBq a s t K
  · exact Eventually.of_forall fun a=>labFieldRateCutoff_integral_tendsto S D hS p hp q hq C hC hBq a s t hst
#print axioms labFieldRateCutoff_integral_bound
#print axioms labFieldRateCutoff_integral_tendsto
#print axioms labFieldRateCutoff_expectation_tendsto
end
end ASEP1D

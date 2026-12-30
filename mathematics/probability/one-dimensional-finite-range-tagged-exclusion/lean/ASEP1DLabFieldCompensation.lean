import ASEP1DLabFieldRateLimit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem labFieldVariation_integrable (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C) (s t:NNReal) (hst:s≤t):
    Integrable (fun a=>labFieldJumpTotal S D (fun u z=>|q u z|) a s t) (pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let A:=labFieldRateBound S D p C*|(t:ℝ)-(s:ℝ)|
  let qA:=fun u z=>|q u z|
  have hqa:∀u∉D,∀z,qA u z=0:=by intro u hu z;unfold qA;rw [hq u hu,abs_zero]
  have hBqa:∀u z,|qA u z|≤C:=by intro u z;unfold qA;rw [abs_abs];exact hBq _ _
  have hU:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) Set.univ:=MeasurableSet.univ
  have hres:=fun K=>labFieldWeightedCountCutoff_integrable_expectation S hS ρ hρ hρ1 p hp hpos qA C hC hBqa s t hst Set.univ hU K
  apply nonnegative_aeEventual_integrable μ (fun K a=>labFieldWeightedCountCutoff S qA a s t K) _ A (fun K=>(hres K).1)
  · intro K
    filter_upwards [labFieldWeightedCountCutoff_nonneg_monoAE S hS ρ hρ hρ1 p hp D q hq] with a ha
    exact (ha s t).1 K
  · intro K
    have H:(∫a,labFieldWeightedCountCutoff S qA a s t K ∂μ)=∫a,(∫v in (s:ℝ)..(t:ℝ),labFieldRateCutoff S p qA a v.toNNReal K)∂μ:=by
      simpa only [Measure.restrict_univ] using (hres K).2
    rw [H]
    apply (le_abs_self _).trans
    rw [←Real.norm_eq_abs]
    have H:=norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun a=>∫v in (s:ℝ)..(t:ℝ),labFieldRateCutoff S p qA a v.toNNReal K) (C:=A) (Eventually.of_forall fun a=>by
      rw [Real.norm_eq_abs];exact labFieldRateCutoff_integral_bound S D hS p hp qA hqa C hC hBqa a s t K)
    simpa using H
  · filter_upwards [labFieldWeightedCountCutoff_eventuallyAE S hS ρ hρ hρ1 p hp D qA hqa] with a ha
    exact ha s t
theorem labFieldJumpTotal_compensation (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C) (s t:NNReal) (hst:s≤t)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    Integrable (fun a=>labFieldJumpTotal S D q a s t) (pathLaw S ρ hρ hρ1 p hp)∧
    (∫a in B,labFieldJumpTotal S D q a s t∂pathLaw S ρ hρ hρ1 p hp)=
      (∫a in B,(∫v in (s:ℝ)..(t:ℝ),labFieldRate S D p q (actualLabOccupation S a v.toNNReal))∂pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let qA:=fun u z=>|q u z|
  have hqa:∀u∉D,∀z,qA u z=0:=by intro u hu z;unfold qA;rw [hq u hu,abs_zero]
  have hres:=fun K=>labFieldWeightedCountCutoff_integrable_expectation S hS ρ hρ hρ1 p hp hpos q C hC hBq s t hst B hB K
  have hVI:=labFieldVariation_integrable S D hS ρ hρ hρ1 p hp hpos q hq C hC hBq s t hst
  have hbound:∀K,∀ᵐa∂μ,‖labFieldWeightedCountCutoff S q a s t K‖≤labFieldJumpTotal S D qA a s t:=by
    intro K
    filter_upwards [labFieldWeightedCountCutoff_nonneg_monoAE S hS ρ hρ hρ1 p hp D q hq,labFieldWeightedCountCutoff_eventuallyAE S hS ρ hρ hρ1 p hp D qA hqa] with a hn he
    obtain ⟨K',hK',hE⟩:=((eventually_ge_atTop K).and (he s t)).exists
    rw [Real.norm_eq_abs,←hE]
    exact ((hn s t).2.2 K).trans ((hn s t).2.1 hK')
  have hlim:∀ᵐa∂μ,Tendsto (fun K=>labFieldWeightedCountCutoff S q a s t K) atTop (𝓝 (labFieldJumpTotal S D q a s t)):=by
    filter_upwards [labFieldWeightedCountCutoff_eventuallyAE S hS ρ hρ hρ1 p hp D q hq] with a ha
    exact tendsto_const_nhds.congr' ((ha s t).mono fun K hn=>hn.symm)
  have hI:Integrable (fun a=>labFieldJumpTotal S D q a s t) μ:=by
    apply hVI.mono'
    · exact aestronglyMeasurable_of_tendsto_ae atTop (fun K=>(hres K).1.aestronglyMeasurable) hlim
    · filter_upwards [labFieldWeightedCountCutoff_eventuallyAE S hS ρ hρ hρ1 p hp D q hq,ae_all_iff.mpr hbound] with a he hb
      obtain ⟨K,hK⟩:=(he s t).exists
      rw [←hK]
      exact hb K
  refine ⟨hI,?_⟩
  have H:=tendsto_integral_of_dominated_convergence (μ:=μ.restrict B) (fun a=>labFieldJumpTotal S D qA a s t)
    (fun K=>(hres K).1.integrableOn.aestronglyMeasurable) hVI.integrableOn (fun K=>ae_restrict_of_ae (hbound K)) (ae_restrict_of_ae hlim)
  have HQ:=labFieldRateCutoff_expectation_tendsto S D hS ρ hρ hρ1 p hp q hq C hC hBq s t hst B
  exact tendsto_nhds_unique H (HQ.congr (fun K=>(hres K).2.symm))
#print axioms labFieldVariation_integrable
#print axioms labFieldJumpTotal_compensation
end
end ASEP1D

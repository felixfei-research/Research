import ASEP1DLabJumpVariationIntegrable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 14000000
theorem actualLabCylinder_Dynkin (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    (∫a in B,actualLabCylinder S F a t-actualLabCylinder S F a s ∂pathLaw S ρ hρ hρ1 p hp)=
      (∫a in B,(∫v in (s:ℝ)..(t:ℝ),labTransformedGenerator S p F id R L (actualLabOccupation S a v.toNNReal)) ∂pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  have hres:=fun K=>labWeightedCountCutoff_integrable_expectation S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC id measurable_id (fun x h=>h) s t hst B hB K
  have hVI:=labJumpVariation_integrable S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC s t hst
  have hbound:∀K,∀ᵐa∂μ,‖labWeightedCountCutoff S F id a s t K‖≤labJumpTotal S F abs a s t:=by
    intro K
    filter_upwards [labWeightedCountCutoff_nonneg_monoAE S hS ρ hρ hρ1 p hp R L hR hL hZ F hF,labWeightedCountCutoff_eventuallyAE S hS ρ hρ hρ1 p hp R L hR hL hZ F hF] with a hn he
    obtain ⟨K',hK',hE⟩:=((eventually_ge_atTop K).and (he s t abs abs_zero)).exists
    rw [Real.norm_eq_abs,←hE]
    exact ((hn s t).2.2 K).trans ((hn s t).2.1 hK')
  have hlim:∀ᵐa∂μ,Tendsto (fun K=>labWeightedCountCutoff S F id a s t K) atTop (𝓝 (actualLabCylinder S F a t-actualLabCylinder S F a s)):=by
    filter_upwards [labWeightedCountCutoff_eventuallyAE S hS ρ hρ hρ1 p hp R L hR hL hZ F hF,actualLabCylinderJumpSumAE S hS ρ hρ hρ1 p hp R F hF,
      actualLabCylinderJumpTimes_finiteAE S hS ρ hρ hρ1 p hp R F hF] with a he hs hf
    have hE:labJumpTotal S F id a s t=actualLabCylinder S F a t-actualLabCylinder S F a s:=by
      unfold labJumpTotal;rw [dif_pos (hf t)];exact (hs s t hst (hf t)).symm
    exact tendsto_const_nhds.congr' ((he s t id rfl).mono fun K hn=>by dsimp only;rw [hn,hE])
  have H:=tendsto_integral_of_dominated_convergence (μ:=μ.restrict B) (fun a=>labJumpTotal S F abs a s t)
    (fun K=>(hres K).1.integrableOn.aestronglyMeasurable) hVI.integrableOn (fun K=>ae_restrict_of_ae (hbound K)) (ae_restrict_of_ae hlim)
  have HQ:=labRateCutoff_expectation_tendsto S hS ρ hρ hρ1 p hp R L hR hZ F hF hM C hC id rfl measurable_id (fun x h=>h) s t hst B
  exact tendsto_nhds_unique H (HQ.congr (fun K=>(hres K).2.symm))
#print axioms actualLabCylinder_Dynkin
end
end ASEP1D

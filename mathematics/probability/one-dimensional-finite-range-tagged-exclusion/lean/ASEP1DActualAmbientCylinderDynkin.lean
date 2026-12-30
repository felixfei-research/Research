import ASEP1DAmbientJumpVariationIntegrable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 14000000
theorem ambientTransformedGenerator_id (S:Finset ℤ) (p:ℤ→ℝ) (F:(ℤ→Bool)→ℝ) (R L:ℤ) (η:ℤ→Bool):
    ambientTransformedGenerator S p F id R L η=orderEnvGenerator S p R L F η:=by
  unfold ambientTransformedGenerator orderEnvGenerator
  simp only [id_eq,←Finset.mul_sum]
  let g:=fun z:Site=>p z.1*(∑u∈Finset.Icc (-(R+L)) (R+L),(F (orderArrowUpdate η u z.1)-F η))
  change (∑i:{z:Site//z∈embeddedSupport S},g i.val)=_
  rw [Finset.sum_coe_sort (embeddedSupport S) g,embeddedSupport,Finset.sum_map]
  rfl
theorem actualAmbientCylinder_Dynkin (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    (∫a in B,actualAmbientCylinder S F a t-actualAmbientCylinder S F a s ∂pathLaw S ρ hρ hρ1 p hp)=
      (∫a in B,(∫v in (s:ℝ)..(t:ℝ),orderEnvGenerator S p R L F (actualAmbientOrderEnv S a v.toNNReal)) ∂pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  have hres:=fun K=>ambientWeightedCountCutoff_integrable_expectation S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC id measurable_id (fun x h=>h) s t hst B hB K
  have hVI:=ambientJumpVariation_integrable S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC s t hst
  have hbound:∀K,∀ᵐa∂μ,‖ambientWeightedCountCutoff S F id a s t K‖≤ambientJumpTotal S F abs a s t:=by
    intro K
    filter_upwards [ambientWeightedCountCutoff_nonneg_monoAE S hS ρ hρ hρ1 p hp R L hR hL hZ F hF,ambientWeightedCountCutoff_eventuallyAE S hS ρ hρ hρ1 p hp R L hR hL hZ F hF] with a hn he
    obtain ⟨K',hK',hE⟩:=((eventually_ge_atTop K).and (he s t abs abs_zero)).exists
    rw [Real.norm_eq_abs,←hE]
    exact ((hn s t).2.2 K).trans ((hn s t).2.1 hK')
  have hlim:∀ᵐa∂μ,Tendsto (fun K=>ambientWeightedCountCutoff S F id a s t K) atTop (𝓝 (actualAmbientCylinder S F a t-actualAmbientCylinder S F a s)):=by
    filter_upwards [ambientWeightedCountCutoff_eventuallyAE S hS ρ hρ hρ1 p hp R L hR hL hZ F hF,actualAmbientCylinderJumpSumAE S hS ρ hρ hρ1 p hp R F hF,
      actualAmbientCylinderJumpTimes_finiteAE S hS ρ hρ hρ1 p hp R F hF] with a he hs hf
    have hE:ambientJumpTotal S F id a s t=actualAmbientCylinder S F a t-actualAmbientCylinder S F a s:=by
      unfold ambientJumpTotal;rw [dif_pos (hf t)];exact (hs s t hst (hf t)).symm
    exact tendsto_const_nhds.congr' ((he s t id rfl).mono fun K hn=>by dsimp only;rw [hn,hE])
  have H:=tendsto_integral_of_dominated_convergence (μ:=μ.restrict B) (fun a=>ambientJumpTotal S F abs a s t)
    (fun K=>(hres K).1.integrableOn.aestronglyMeasurable) hVI.integrableOn (fun K=>ae_restrict_of_ae (hbound K)) (ae_restrict_of_ae hlim)
  have HQ:=ambientRateCutoff_expectation_tendsto S hS ρ hρ hρ1 p hp R L hR hZ F hF hM C hC id rfl measurable_id (fun x h=>h) s t hst B
  simp_rw [ambientTransformedGenerator_id] at HQ
  exact tendsto_nhds_unique H (HQ.congr (fun K=>(hres K).2.symm))
#print axioms ambientTransformedGenerator_id
#print axioms actualAmbientCylinder_Dynkin
end
end ASEP1D

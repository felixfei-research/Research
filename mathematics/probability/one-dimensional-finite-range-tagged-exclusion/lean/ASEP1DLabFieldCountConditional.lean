import ASEP1DLabFieldCount
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labFieldCountConditional_bound (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s≤t)
    (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hg:@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) g)
    (K:ℝ) (hK:∀a,|g a|≤K) (hg0:∀a,0≤g a):
    (∫a,g a*(labFieldCount S D a t-labFieldCount S D a s)∂pathLaw S ρ hρ hρ1 p hp)≤
      labFieldRateBound S D p 1*((t:ℝ)-(s:ℝ))*(∫a,g a∂pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let N:=fun a=>labFieldCount S D a t-labFieldCount S D a s
  let A:=fun a=>∫v in (s:ℝ)..(t:ℝ),labFieldRate S D p (labFieldCountQ D) (actualLabOccupation S a v.toNNReal)
  let E:=labFieldRateBound S D p 1*((t:ℝ)-(s:ℝ))
  have hgM:Measurable g:=(hg.mono (asepFiniteRangeMarkedNaturalPastLE _ _)).measurable
  have hgI:Integrable g μ:=Integrable.of_bound hgM.stronglyMeasurable.aestronglyMeasurable K (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hK a)
  have hNI:Integrable N μ:=(labFieldCount_integrable S D hS ρ hρ hρ1 p hp hpos t).sub (labFieldCount_integrable S D hS ρ hρ hρ1 p hp hpos s)
  have hAM:Measurable A:=jointlyMeasurable_intervalIntegral (fun a v=>labFieldRate S D p (labFieldCountQ D) (actualLabOccupation S a v)) ((labFieldRate_measurable S D p _).comp (actualLabOccupation_jointMeasurable S)) s t hst
  have hAB:∀a,|A a|≤E:=by
    intro a
    unfold A E
    rw [←Real.norm_eq_abs]
    have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(s:ℝ)) (b:=(t:ℝ)) (C:=labFieldRateBound S D p 1) (f:=fun v=>labFieldRate S D p (labFieldCountQ D) (actualLabOccupation S a v.toNNReal)) (fun v hv=>by rw [Real.norm_eq_abs];exact labFieldRate_bound S D D p hp _ (labFieldCountQ_support D) 1 (by norm_num) (labFieldCountQ_bound D) _)
    rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))] at H
    exact H
  have hAI:Integrable A μ:=Integrable.of_bound hAM.stronglyMeasurable.aestronglyMeasurable E (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hAB a)
  have hI:Integrable (fun a=>N a-A a) μ:=hNI.sub hAI
  have hDyn:∀B,@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B→∫a in B,N a-A a∂μ=0:=by
    intro B hB
    have h:= (labFieldJumpTotal_compensation S D hS ρ hρ hρ1 p hp hpos _ (labFieldCountQ_support D) 1 (by norm_num) (labFieldCountQ_bound D) s t hst B hB).2
    have he:∀ᵐa∂μ,N a=labFieldJumpTotal S D (labFieldCountQ D) a s t:=by
      filter_upwards [labFieldJumpTotal_addAE S D hS ρ hρ hρ1 p hp (labFieldCountQ D)] with a ha
      unfold N labFieldCount
      linarith [ha 0 s t (zero_le _) hst]
    rw [integral_sub hNI.integrableOn hAI.integrableOn,integral_congr_ae (ae_restrict_of_ae he),h,sub_self]
  have hW:Integrable (fun a=>g a*(N a-A a)) μ:=by
    simpa only [mul_comm] using integrable_boundedRight μ _ g hI hgM K hK
  have H:=actualPalmIntegrablePastMultiplierZero (asepFiniteRangeMarkedNaturalPastLE (embeddedSupport S) s) μ _ hI hDyn g hg hW
  simp_rw [mul_sub] at H
  have hGN:Integrable (fun a=>g a*N a) μ:=by simpa only [mul_comm] using integrable_boundedRight μ N g hNI hgM K hK
  have hGA:Integrable (fun a=>g a*A a) μ:=integrable_boundedRight μ g A hgI hAM E hAB
  rw [integral_sub hGN hGA] at H
  change (∫a,g a*N a∂μ)≤E*(∫a,g a∂μ)
  rw [sub_eq_zero.mp H,←integral_const_mul]
  apply integral_mono hGA (hgI.const_mul E)
  intro a
  have h:=mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hAB a)) (hg0 a)
  nlinarith only [h]
#print axioms labFieldCountConditional_bound
end
end ASEP1D

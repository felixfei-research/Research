import ASEP1DHeightAffinePointL2
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem actualLabCylinder_variationMean (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C) (s t:NNReal) (hst:s≤t):
    (∫a,labJumpTotal S F abs a s t∂pathLaw S ρ hρ hρ1 p hp)=
      (∫a,(∫v in (s:ℝ)..(t:ℝ),labTransformedGenerator S p F abs R L (actualLabOccupation S a v.toNNReal))∂pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  have hφB:∀x:ℝ,|x|≤2*C→|abs x|≤2*C:=by intro x h;simpa [abs_abs] using h
  have hU:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) Set.univ:=MeasurableSet.univ
  have hres:=fun K=>labWeightedCountCutoff_integrable_expectation S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC abs continuous_abs.measurable hφB s t hst Set.univ hU K
  have hVI:=labJumpVariation_integrable S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC s t hst
  have hbound:∀K,∀ᵐa∂μ,‖labWeightedCountCutoff S F abs a s t K‖≤labJumpTotal S F abs a s t:=by
    intro K
    filter_upwards [labWeightedCountCutoff_nonneg_monoAE S hS ρ hρ hρ1 p hp R L hR hL hZ F hF,labWeightedCountCutoff_eventuallyAE S hS ρ hρ hρ1 p hp R L hR hL hZ F hF] with a hn he
    obtain ⟨K',hK',hE⟩:=((eventually_ge_atTop K).and (he s t abs abs_zero)).exists
    rw [Real.norm_eq_abs,abs_of_nonneg ((hn s t).1 K),←hE]
    exact (hn s t).2.1 hK'
  have hlim:∀ᵐa∂μ,Tendsto (fun K=>labWeightedCountCutoff S F abs a s t K) atTop (𝓝 (labJumpTotal S F abs a s t)):=by
    filter_upwards [labWeightedCountCutoff_eventuallyAE S hS ρ hρ hρ1 p hp R L hR hL hZ F hF] with a he
    exact tendsto_const_nhds.congr' ((he s t abs abs_zero).mono fun K hn=>hn.symm)
  have H:=tendsto_integral_of_dominated_convergence (μ:=μ) (fun a=>labJumpTotal S F abs a s t)
    (fun K=>(hres K).1.aestronglyMeasurable) hVI hbound hlim
  have HQ:=labRateCutoff_expectation_tendsto S hS ρ hρ hρ1 p hp R L hR hZ F hF hM C hC abs abs_zero continuous_abs.measurable hφB s t hst Set.univ
  simp only [Measure.restrict_univ] at HQ
  exact tendsto_nhds_unique H (HQ.congr (fun K=>by simpa only [Measure.restrict_univ] using (hres K).2.symm))
#print axioms actualLabCylinder_variationMean
end
end ASEP1D

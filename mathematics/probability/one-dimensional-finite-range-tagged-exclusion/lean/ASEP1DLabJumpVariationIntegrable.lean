import ASEP1DLabRateCutoffLimit
import ASEP1DNonnegativeLimitIntegrable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem labJumpVariation_integrable (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C) (s t:NNReal) (hst:s≤t):
    Integrable (fun a=>labJumpTotal S F abs a s t) (pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let A:=labRateBound S p R L C*|(t:ℝ)-(s:ℝ)|
  have hφB:∀x:ℝ,|x|≤2*C→|abs x|≤2*C:=by intro x h;simpa [abs_abs] using h
  have hU:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) Set.univ:=MeasurableSet.univ
  have hres:=fun K=>labWeightedCountCutoff_integrable_expectation S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC abs continuous_abs.measurable hφB s t hst Set.univ hU K
  apply nonnegative_aeEventual_integrable μ (fun K a=>labWeightedCountCutoff S F abs a s t K) _ A (fun K=>(hres K).1)
  · intro K
    filter_upwards [labWeightedCountCutoff_nonneg_monoAE S hS ρ hρ hρ1 p hp R L hR hL hZ F hF] with a ha
    exact (ha s t).1 K
  · intro K
    have H: (∫a,labWeightedCountCutoff S F abs a s t K ∂μ)=∫a,(∫v in (s:ℝ)..(t:ℝ),labRateCutoff S p F abs a v.toNNReal K) ∂μ:=by
      simpa only [Measure.restrict_univ] using (hres K).2
    rw [H]
    apply (le_abs_self _).trans
    rw [←Real.norm_eq_abs]
    have H:=norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun a=>∫v in (s:ℝ)..(t:ℝ),labRateCutoff S p F abs a v.toNNReal K) (C:=A) (by
      filter_upwards [labRateCutoff_integral_boundAE S hS ρ hρ hρ1 p hp R L hR hZ F hF C hC abs abs_zero hφB] with a ha
      simpa [Real.norm_eq_abs] using ha s t K)
    simpa using H
  · filter_upwards [labWeightedCountCutoff_eventuallyAE S hS ρ hρ hρ1 p hp R L hR hL hZ F hF] with a ha
    exact ha s t abs abs_zero
#print axioms labJumpVariation_integrable
end
end ASEP1D

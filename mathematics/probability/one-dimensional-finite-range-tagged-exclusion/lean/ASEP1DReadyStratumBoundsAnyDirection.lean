import ASEP1DReadyStratumBounds
import ASEP1DLargeGapDeterministicReadyAnyDirection
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem largeGapStratum_energy_general (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (z₀:ℤ) (h1:z₀∈S) (hp1:0<p z₀)
    (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (Q N K R:ℕ) (hQ:2*L<(Q:ℤ)) (hQN:Q≤N) (hNK:N<K) (h2NK:2*N≤K) (hR:(K:ℤ)+L≤R) (hR2:R≤2*K)
    (T h:NNReal) (hT:0<T) (hh:0<h) (hsmall:anchorReadyGeneratorBound S p Q L*(h:ℝ)≤1/2) (hTime:4*(N:ℝ)*(2*K-N)≤p z₀*(T:ℝ))
    (d:LineL2 ρ hρ hρ1) (A B C:ℝ) (hA:(∫η in anchorVacancySet (Q:ℤ),(d η)^2 ∂palmMeasure ρ hρ hρ1)≤A)
    (hBC:∀t:NNReal,(lineEndpointNorm false S hS ρ hρ hρ1 p hp hpos d t)^2≤ B*(t:ℝ)+C*(t:ℝ)^2):
    (∫η in largeGapStratum N,(d η)^2 ∂palmMeasure ρ hρ hρ1)≤
    8*∑k∈Finset.range (⌈(T:ℝ)/(h:ℝ)⌉₊+1),(2*A+2*(B*((k:ℝ)*(h:ℝ))+C*((k:ℝ)*(h:ℝ))^2)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hCoef:=readyCoefficient_lower N K (by omega) h2NK ((N:ℝ)*(2*K-N)) (p z₀*(T:ℝ)) (mul_pos hp1 (by exact_mod_cast hT)) (by nlinarith only [hTime])
  have H:=ambient_initialStratumEnergy S hS ρ hρ hρ1 p hp hpos Q d A B C hA hBC (largeGapStratum N) (largeGapStratum_measurable N) ⌈(T:ℝ)/(h:ℝ)⌉₊ (fun k=>(k:NNReal)*h) ?_
  · simpa only [NNReal.coe_mul,NNReal.coe_natCast] using H
  · intro F hF
    let f:=actualAmbientOrderEnvAdapted S 0
    let V:=f⁻¹'(largeGapStratum N∩F)
    have hV:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) V:=(actualAmbientOrderEnvAdapted_measurable S 0) ((largeGapStratum_measurable N).inter hF)
    have hV0:MeasurableSet V:=asepFiniteRangeMarkedNaturalPastLE _ _ _ hV
    have hinit:∀ᵐω∂μ.restrict V,actualAmbientGapAdapted S 0 ω 0=N:=(ae_restrict_mem hV0).mono fun ω hω=>hω.1
    have H:=largeGap_deterministicReady_general S hS ρ hρ hρ1 p hp hpos z₀ h1 hp1 L hL hZ Q N K R Q hQ hQN hNK le_rfl hR hR2 T h hT hh hsmall V hV hinit
    exact (mul_le_mul_of_nonneg_right hCoef ENNReal.toReal_nonneg).trans H
#print axioms largeGapStratum_energy_general
end
end ASEP1D

import ASEP1DReadyStratumBounds
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem leftFrontStratum_energy (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hm:(∑z∈S,p z*(z:ℝ))<0)
    (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (Q N K R:ℕ) (hQ:2*L<(Q:ℤ)) (hQR:Q≤R) (hNK:N<K) (h2NK:2*N≤K) (hKR:K≤R)
    (T h:NNReal) (hT:0<T) (hh:0<h) (hsmall:anchorReadyGeneratorBound S p Q L*(h:ℝ)≤1/2) (hTime:4*(N:ℝ)≤(-(∑z∈S,p z*(z:ℝ)))*(T:ℝ))
    (d:LineL2 ρ hρ hρ1) (A B C:ℝ) (hA:(∫η in anchorVacancySet (Q:ℤ),(d η)^2 ∂palmMeasure ρ hρ hρ1)≤A)
    (hBC:∀t:NNReal,(lineEndpointNorm false S hS ρ hρ hρ1 p hp hpos d t)^2≤ B*(t:ℝ)+C*(t:ℝ)^2):
    (∫η in leftFrontStratum Q N R,(d η)^2 ∂palmMeasure ρ hρ hρ1)≤
    8*∑k∈Finset.range (⌈(T:ℝ)/(h:ℝ)⌉₊+1),(2*A+2*(B*((k:ℝ)*(h:ℝ))+C*((k:ℝ)*(h:ℝ))^2)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hCoef:=readyCoefficient_lower N K (by omega) h2NK (N:ℝ) ((-(∑z∈S,p z*(z:ℝ)))*(T:ℝ)) (mul_pos (neg_pos.mpr hm) (by exact_mod_cast hT)) hTime
  have H:=ambient_initialStratumEnergy S hS ρ hρ hρ1 p hp hpos Q d A B C hA hBC (leftFrontStratum Q N R) (leftFrontStratum_measurable Q N R) ⌈(T:ℝ)/(h:ℝ)⌉₊ (fun k=>(k:NNReal)*h) ?_
  · simpa only [NNReal.coe_mul,NNReal.coe_natCast] using H
  · intro F hF
    let f:=actualAmbientOrderEnvAdapted S 0
    let V:=f⁻¹'(leftFrontStratum Q N R∩F)
    have hV:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) V:=(actualAmbientOrderEnvAdapted_measurable S 0) ((leftFrontStratum_measurable Q N R).inter hF)
    have hV0:MeasurableSet V:=asepFiniteRangeMarkedNaturalPastLE _ _ _ hV
    have hinit:∀ᵐω∂μ.restrict V,solidNeighborhood Q (f ω)∧vacancyFrontNat R (reflectConfig (f ω))=N:=(ae_restrict_mem hV0).mono fun ω hω=>hω.1
    have H:=leftVacancyFront_deterministicReady S hS ρ hρ hρ1 p hp hpos hm L hL hZ Q N K R hQ hQR hNK hKR T h hT hh hsmall V hV hinit
    exact (mul_le_mul_of_nonneg_right hCoef ENNReal.toReal_nonneg).trans H
#print axioms leftFrontStratum_energy
end
end ASEP1D

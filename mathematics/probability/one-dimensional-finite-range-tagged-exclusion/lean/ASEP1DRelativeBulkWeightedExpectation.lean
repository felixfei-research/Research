import ASEP1DWeightedRateConvergence
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRelativeBulkWeightedStep_expectation (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (b w:ℤ) (hb:b≠0) (hw:w∈S) (s t:NNReal) (hst:s≤t)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B)
    (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ) (hg:@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) g) (C:ℝ) (hgC:∀a,|g a|≤C):
    (∫a in B,g a*actualRelativeBulkCount S b w a s t ∂pathLaw S ρ hρ hρ1 p hp)=
    (∫a in B,g a*actualRelativeBulkRateIntegral S p b w a s t ∂pathLaw S ρ hρ hρ1 p hp):=by
  let D:=embeddedSupport S
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let f:=fun a:ASEPFiniteRangeMarkedRealTimePath D=>actualRelativeBulkCount S b w a s t-actualRelativeBulkRateIntegral S p b w a s t
  have hI1:=actualRelativeBulkCount_integrable S hS ρ hρ hρ1 p hp hpos b w hb hw s t hst
  have hI2:=actualRelativeBulkRateIntegral_integrable S ρ hρ hρ1 p hp b w s t hst
  have hI:Integrable f μ:=hI1.sub hI2
  have hm:=asepFiniteRangeMarkedNaturalPastLE D s
  letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath D):=asepFiniteRangeMarkedNaturalPast D s
  have hmB:MeasurableSet B:=hB
  let G:=B.indicator g
  have hG:StronglyMeasurable G:=hg.indicator hmB
  have hC:0≤C:=(abs_nonneg (g default)).trans (hgC default)
  have hGb:∀a,|G a|≤C:=by intro a;unfold G;by_cases h:a∈B;simp [h,hgC];simp [h,hC]
  have hI' : Integrable (fun a=>G a*f a) μ:=hI.bdd_mul' (hG.mono hm).aestronglyMeasurable (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hGb a)
  have H:=actualPalmIntegrablePastMultiplierZero hm μ f hI
    (fun A hA=>actualRelativeBulk_naturalPast_compensation S hS ρ hρ hρ1 p hp hpos b w hb hw s t hst A hA)
    G hG hI'
  have he:(fun a=>G a*f a)=B.indicator (fun a=>g a*f a):=by funext a;unfold G;by_cases h:a∈B <;> simp [h]
  rw [he,integral_indicator (hm B hB)] at H
  unfold f at H
  simp_rw [mul_sub] at H
  have h1:Integrable (fun a=>g a*actualRelativeBulkCount S b w a s t) μ:=hI1.bdd_mul' (hg.mono hm).aestronglyMeasurable (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hgC a)
  have h2:Integrable (fun a=>g a*actualRelativeBulkRateIntegral S p b w a s t) μ:=hI2.bdd_mul' (hg.mono hm).aestronglyMeasurable (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hgC a)
  rw [integral_sub h1.integrableOn h2.integrableOn] at H
  exact sub_eq_zero.mp H
#print axioms actualRelativeBulkWeightedStep_expectation
end
end ASEP1D

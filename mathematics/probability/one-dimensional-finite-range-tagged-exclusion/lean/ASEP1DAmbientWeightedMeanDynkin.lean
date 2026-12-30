import ASEP1DAmbientStationaryGapLaw
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def ambientWeightedMean (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ) (F:(ℤ→Bool)→ℝ) (t:NNReal):ℝ:=
  ∫a,g a*F (actualAmbientOrderEnvAdapted S t a) ∂pathLaw S ρ hρ hρ1 p hp
theorem ambientWeightedMean_measurable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ) (hg:Measurable g) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    Measurable (ambientWeightedMean S ρ hρ hρ1 p hp g F):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let f:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)=>g a*F (actualAmbientOrderEnvAdapted S t a)
  have hf:Measurable (Function.uncurry f):=(hg.comp measurable_fst).mul (hF.comp (actualAmbientOrderEnvAdapted_jointMeasurable S))
  exact (StronglyMeasurable.integral_prod_left (μ:=pathLaw S ρ hρ hρ1 p hp) hf.stronglyMeasurable).measurable
theorem ambientWeightedMean_bound (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ) (K:ℝ) (hK:0≤K) (hg:∀a,|g a|≤K)
    (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C) (t:NNReal):
    |ambientWeightedMean S ρ hρ hρ1 p hp g F t|≤K*C:=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  unfold ambientWeightedMean
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ:=pathLaw S ρ hρ hρ1 p hp) (f:=fun a=>g a*F (actualAmbientOrderEnvAdapted S t a)) (C:=K*C)
    (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_mul];exact mul_le_mul (hg a) (hC _) (abs_nonneg _) hK)
theorem ambientCylinder_adapted_Dynkin (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    (∫a in B,F (actualAmbientOrderEnvAdapted S t a)-F (actualAmbientOrderEnvAdapted S s a)-(∫v in (s:ℝ)..(t:ℝ),orderEnvGenerator S p R L F (actualAmbientOrderEnvAdapted S v.toNNReal a)) ∂pathLaw S ρ hρ hρ1 p hp)=0:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let G:=orderEnvGenerator S p R L F
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have H:=actualAmbientCylinder_Dynkin S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC s t hst B hB
  have he:(fun a=>actualAmbientCylinder S F a t-actualAmbientCylinder S F a s)=ᵐ[μ](fun a=>F (actualAmbientOrderEnvAdapted S t a)-F (actualAmbientOrderEnvAdapted S s a)):=by
    filter_upwards [actualAmbientOrderEnvAdapted_exactAllAE S hS ρ hρ hρ1 p hp] with a ha
    rw [ha t,ha s];rfl
  have he2:(fun a=>∫v in (s:ℝ)..(t:ℝ),G (actualAmbientOrderEnv S a v.toNNReal))=ᵐ[μ]
      (fun a=>∫v in (s:ℝ)..(t:ℝ),G (actualAmbientOrderEnvAdapted S v.toNNReal a)):=by
    filter_upwards [actualAmbientOrderEnvAdapted_exactAllAE S hS ρ hρ hρ1 p hp] with a ha
    exact intervalIntegral.integral_congr fun v hv=>by rw [ha v.toNNReal]
  rw [integral_congr_ae (ae_restrict_of_ae he),integral_congr_ae (ae_restrict_of_ae he2)] at H
  have hI(v:NNReal):Integrable (fun a=>F (actualAmbientOrderEnvAdapted S v a)) μ:=by
    exact Integrable.of_bound (hM.comp ((actualAmbientOrderEnvAdapted_measurable S v).mono (asepFiniteRangeMarkedNaturalPastLE _ v) le_rfl)).stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hC _)
  let A:ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  have hJ:Integrable (fun a=>∫v in (s:ℝ)..(t:ℝ),G (actualAmbientOrderEnvAdapted S v.toNNReal a)) μ:=by
    apply Integrable.of_bound (jointlyMeasurable_intervalIntegral (fun a v=>G (actualAmbientOrderEnvAdapted S v a)) ((orderEnvGenerator_measurable S p R L F hM).comp (actualAmbientOrderEnvAdapted_jointMeasurable S)) s t hst).stronglyMeasurable.aestronglyMeasurable (A*|(t:ℝ)-(s:ℝ)|)
    exact Eventually.of_forall fun a=>intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv=>by simpa [Real.norm_eq_abs,A,G] using orderEnvGenerator_bound S p hp R L hR hL F C hC (actualAmbientOrderEnvAdapted S v.toNNReal a))
  change (∫a in B,((fun a=>F (actualAmbientOrderEnvAdapted S t a))-(fun a=>F (actualAmbientOrderEnvAdapted S s a))) a-(∫v in (s:ℝ)..(t:ℝ),G (actualAmbientOrderEnvAdapted S v.toNNReal a)) ∂μ)=0
  rw [integral_sub ((hI t).sub (hI s)).integrableOn hJ.integrableOn]
  exact sub_eq_zero.mpr H
#print axioms ambientWeightedMean_measurable
#print axioms ambientWeightedMean_bound
#print axioms ambientCylinder_adapted_Dynkin
end
end ASEP1D

import ASEP1DAnchorReadyCylinder
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
def anchorReadyGeneratorBound (S:Finset ℤ) (p:ℤ→ℝ) (K:ℕ) (L:ℤ):ℝ:=(∑z∈S,p z)*(2*((K:ℤ)+L:ℤ)+1:ℝ)*2
theorem anchorReady_shortHold (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (K:ℕ) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (s t:NNReal) (hst:s≤t)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B)
    (hReady:∀ᵐa∂(pathLaw S ρ hρ hρ1 p hp).restrict B,actualAmbientOrderEnvAdapted S s a∈anchorReadySet K)
    (hsmall:anchorReadyGeneratorBound S p K L*((t:ℝ)-(s:ℝ))≤1/2):
    (1/2:ℝ)*(pathLaw S ρ hρ hρ1 p hp).real B≤
      ∫a in B,anchorReadyIndicator K (actualAmbientOrderEnvAdapted S t a) ∂pathLaw S ρ hρ hρ1 p hp:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let F:=anchorReadyIndicator K
  let G:=orderEnvGenerator S p (K:ℤ) L F
  let M:=anchorReadyGeneratorBound S p K L
  have hI(v:NNReal):Integrable (fun a=>F (actualAmbientOrderEnvAdapted S v a)) μ:=
    Integrable.of_bound ((anchorReadyIndicator_measurable K).comp ((actualAmbientOrderEnvAdapted_measurable S v).mono (asepFiniteRangeMarkedNaturalPastLE _ v) le_rfl)).stronglyMeasurable.aestronglyMeasurable 1 (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact anchorReadyIndicator_bound K _)
  have hB0:MeasurableSet B:=asepFiniteRangeMarkedNaturalPastLE _ s _ hB
  have hG:∀η,|G η|≤M:=by intro η;unfold G M anchorReadyGeneratorBound;simpa using orderEnvGenerator_bound S p hp (K:ℤ) L (by positivity) hL F 1 (anchorReadyIndicator_bound K) η
  have hJ:Integrable (fun a=>∫v in (s:ℝ)..(t:ℝ),G (actualAmbientOrderEnvAdapted S v.toNNReal a)) μ:=by
    apply Integrable.of_bound (jointlyMeasurable_intervalIntegral (fun a v=>G (actualAmbientOrderEnvAdapted S v a)) ((orderEnvGenerator_measurable S p (K:ℤ) L F (anchorReadyIndicator_measurable K)).comp (actualAmbientOrderEnvAdapted_jointMeasurable S)) s t hst).stronglyMeasurable.aestronglyMeasurable (M*|(t:ℝ)-(s:ℝ)|)
    exact Eventually.of_forall fun a=>intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv=>by rw [Real.norm_eq_abs];exact hG _)
  have H:=ambientCylinder_adapted_Dynkin S hS ρ hρ hρ1 p hp hpos (K:ℤ) L (by positivity) hL hZ F (anchorReadyIndicator_support K) (anchorReadyIndicator_measurable K) 1 (anchorReadyIndicator_bound K) s t hst B hB
  change (∫a in B,((fun a=>F (actualAmbientOrderEnvAdapted S t a))-(fun a=>F (actualAmbientOrderEnvAdapted S s a))) a-(∫v in (s:ℝ)..(t:ℝ),G (actualAmbientOrderEnvAdapted S v.toNNReal a)) ∂μ)=0 at H
  rw [integral_sub ((hI t).sub (hI s)).integrableOn hJ.integrableOn] at H
  simp only [Pi.sub_apply] at H
  rw [integral_sub (hI t).integrableOn (hI s).integrableOn] at H
  have hStart:(∫a in B,F (actualAmbientOrderEnvAdapted S s a) ∂μ)=μ.real B:=by
    have he:(fun a=>F (actualAmbientOrderEnvAdapted S s a))=ᵐ[μ.restrict B](fun _=>(1:ℝ)):=hReady.mono fun a ha=>by unfold F anchorReadyIndicator;simp [ha]
    rw [integral_congr_ae he,integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    rfl
  rw [hStart] at H
  have hBnd:(-(1/2:ℝ))*(μ.real B)≤∫a in B,(∫v in (s:ℝ)..(t:ℝ),G (actualAmbientOrderEnvAdapted S v.toNNReal a)) ∂μ:=by
    have hP:∀a,-(1/2:ℝ)≤∫v in (s:ℝ)..(t:ℝ),G (actualAmbientOrderEnvAdapted S v.toNNReal a):=by
      intro a
      have H:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun v=>G (actualAmbientOrderEnvAdapted S v.toNNReal a)) (a:=(s:ℝ)) (b:=(t:ℝ)) (C:=M) (fun v hv=>by rw [Real.norm_eq_abs];exact hG _)
      rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)),Real.norm_eq_abs] at H
      change M*((t:ℝ)-(s:ℝ))≤_ at hsmall
      linarith [neg_le_abs (∫v in (s:ℝ)..(t:ℝ),G (actualAmbientOrderEnvAdapted S v.toNNReal a))]
    have H:=integral_mono (μ:=μ.restrict B) (integrable_const (-(1/2:ℝ))) hJ.integrableOn hP
    rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,mul_comm] at H
    exact H
  change _≤∫a in B,F (actualAmbientOrderEnvAdapted S t a) ∂μ
  linarith
#print axioms anchorReady_shortHold
end
end ASEP1D

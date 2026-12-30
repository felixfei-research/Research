import ASEP1DAmbientWeightedMeanDynkin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem ambientWeightedMean_Dynkin (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t)
    (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hg:@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) g) (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K):
    ambientWeightedMean S ρ hρ hρ1 p hp g F t-ambientWeightedMean S ρ hρ hρ1 p hp g F s=
      ∫v in (s:ℝ)..(t:ℝ),ambientWeightedMean S ρ hρ hρ1 p hp g (orderEnvGenerator S p R L F) v.toNNReal:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let D:=embeddedSupport S
  let G:=orderEnvGenerator S p R L F
  let h:=fun a=>F (actualAmbientOrderEnvAdapted S t a)-F (actualAmbientOrderEnvAdapted S s a)-∫v in (s:ℝ)..(t:ℝ),G (actualAmbientOrderEnvAdapted S v.toNNReal a)
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let A:ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  have hI(v:NNReal):Integrable (fun a=>F (actualAmbientOrderEnvAdapted S v a)) μ:=
    Integrable.of_bound (hM.comp ((actualAmbientOrderEnvAdapted_measurable S v).mono (asepFiniteRangeMarkedNaturalPastLE _ v) le_rfl)).stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hC _)
  have hJ:Integrable (fun a=>∫v in (s:ℝ)..(t:ℝ),G (actualAmbientOrderEnvAdapted S v.toNNReal a)) μ:=by
    apply Integrable.of_bound (jointlyMeasurable_intervalIntegral (fun a v=>G (actualAmbientOrderEnvAdapted S v a)) ((orderEnvGenerator_measurable S p R L F hM).comp (actualAmbientOrderEnvAdapted_jointMeasurable S)) s t hst).stronglyMeasurable.aestronglyMeasurable (A*|(t:ℝ)-(s:ℝ)|)
    exact Eventually.of_forall fun a=>intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv=>by rw [Real.norm_eq_abs]; exact orderEnvGenerator_bound S p hp R L hR hL F C hC (actualAmbientOrderEnvAdapted S v.toNNReal a))
  have hH:Integrable h μ:=((hI t).sub (hI s)).sub hJ
  have hgM:StronglyMeasurable g:=hg.mono (asepFiniteRangeMarkedNaturalPastLE D s)
  have hGb:∀ᵐa∂μ,‖g a‖≤K:=Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hgK a
  have hW:Integrable (fun a=>g a*h a) μ:=hH.bdd_mul' hgM.aestronglyMeasurable hGb
  have H:=actualPalmIntegrablePastMultiplierZero (asepFiniteRangeMarkedNaturalPastLE D s) μ h hH
    (fun B hB=>ambientCylinder_adapted_Dynkin S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC s t hst B hB) g hg hW
  unfold h at H
  simp_rw [mul_sub] at H
  have hF(v:NNReal):Integrable (fun a=>g a*F (actualAmbientOrderEnvAdapted S v a)) μ:=(hI v).bdd_mul' hgM.aestronglyMeasurable hGb
  have hG:Integrable (fun a=>g a*(∫v in (s:ℝ)..(t:ℝ),G (actualAmbientOrderEnvAdapted S v.toNNReal a))) μ:=hJ.bdd_mul' hgM.aestronglyMeasurable hGb
  change (∫a,((fun a=>g a*F (actualAmbientOrderEnvAdapted S t a))-(fun a=>g a*F (actualAmbientOrderEnvAdapted S s a))) a-g a*(∫v in (s:ℝ)..(t:ℝ),G (actualAmbientOrderEnvAdapted S v.toNNReal a)) ∂μ)=0 at H
  rw [integral_sub ((hF t).sub (hF s)) hG] at H
  simp only [Pi.sub_apply] at H
  rw [integral_sub (hF t) (hF s)] at H
  have Heq:=sub_eq_zero.mp H
  have Heq2:(∫a,g a*(∫v in (s:ℝ)..(t:ℝ),G (actualAmbientOrderEnvAdapted S v.toNNReal a)) ∂μ)=
      ∫a,(∫v in (s:ℝ)..(t:ℝ),g a*G (actualAmbientOrderEnvAdapted S v.toNNReal a)) ∂μ:=by
    apply integral_congr_ae
    exact Eventually.of_forall fun a=>(intervalIntegral.integral_const_mul (g a) (fun v=>G (actualAmbientOrderEnvAdapted S v.toNNReal a))).symm
  rw [Heq2] at Heq
  let ν:=volume.restrict (Ioc (s:ℝ) (t:ℝ))
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  let q:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:ℝ)=>g a*G (actualAmbientOrderEnvAdapted S v.toNNReal a)
  have hq:Measurable (Function.uncurry q):=by
    have Hm:Measurable (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>(q.1,q.2.toNNReal)):=measurable_fst.prodMk ((show Measurable Real.toNNReal by fun_prop).comp measurable_snd)
    have hg0:Measurable (fun q:PathTime S=>G (actualAmbientOrderEnvAdapted S q.2 q.1)):=(orderEnvGenerator_measurable S p R L F hM).comp (actualAmbientOrderEnvAdapted_jointMeasurable S)
    change Measurable (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>g q.1*G (actualAmbientOrderEnvAdapted S q.2.toNNReal q.1))
    have h1:Measurable (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>g q.1):=hgM.measurable.comp measurable_fst
    have h2:=hg0.comp Hm
    change Measurable (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>G (actualAmbientOrderEnvAdapted S q.2.toNNReal q.1)) at h2
    exact h1.mul h2
  have hQ:Integrable (Function.uncurry q) (μ.prod ν):=by
    apply Integrable.of_bound hq.stronglyMeasurable.aestronglyMeasurable (K*A)
    apply Eventually.of_forall;intro x
    change ‖g x.1*G (actualAmbientOrderEnvAdapted S x.2.toNNReal x.1)‖≤_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hgK _) (orderEnvGenerator_bound S p hp R L hR hL F C hC _) (abs_nonneg _) hK
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)] at Heq ⊢
  change _ = ∫v,∫a,q a v ∂μ ∂ν
  rw [←integral_integral_swap hQ]
  exact Heq
#print axioms ambientWeightedMean_Dynkin
end
end ASEP1D

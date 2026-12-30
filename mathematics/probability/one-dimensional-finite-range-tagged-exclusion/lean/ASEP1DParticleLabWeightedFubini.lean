import ASEP1DLabFutureEventDynkin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem particleLabTimeIntegral_integrable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t:NNReal) (hst:s≤t) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    Integrable (fun a=>∫v in (s:ℝ)..(t:ℝ),F (actualLabOccupation S a v.toNNReal)) (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  apply Integrable.of_bound (jointlyMeasurable_intervalIntegral (fun a v=>F (actualLabOccupation S a v)) (hF.comp (actualLabOccupation_jointMeasurable S)) s t hst).stronglyMeasurable.aestronglyMeasurable (C*|(t:ℝ)-(s:ℝ)|)
  exact Eventually.of_forall fun a=>intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv=>by rw [Real.norm_eq_abs];exact hC _)
theorem particleLabWeightedMean_fubini (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t:NNReal) (hst:s≤t) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ) (hg:Measurable g) (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K):
    (∫a,g a*(∫v in (s:ℝ)..(t:ℝ),F (actualLabOccupation S a v.toNNReal)) ∂pathLaw S ρ hρ hρ1 p hp)=
      ∫v in (s:ℝ)..(t:ℝ),particleLabWeightedMean S ρ hρ hρ1 p hp g F v.toNNReal:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let ν:=volume.restrict (Ioc (s:ℝ) (t:ℝ))
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  let q:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:ℝ)=>g a*F (actualLabOccupation S a v.toNNReal)
  have hq:Measurable (Function.uncurry q):=by
    have Hm:Measurable (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>(q.1,q.2.toNNReal)):=measurable_fst.prodMk ((show Measurable Real.toNNReal by fun_prop).comp measurable_snd)
    have hg0:Measurable (fun q:PathTime S=>F (actualLabOccupation S q.1 q.2)):=hF.comp (actualLabOccupation_jointMeasurable S)
    change Measurable (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>g q.1*F (actualLabOccupation S q.1 q.2.toNNReal))
    have h1:Measurable (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>g q.1):=hg.comp measurable_fst
    have h2:=hg0.comp Hm
    change Measurable (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>F (actualLabOccupation S q.1 q.2.toNNReal)) at h2
    exact h1.mul h2
  have hQ:Integrable (Function.uncurry q) (μ.prod ν):=by
    apply Integrable.of_bound hq.stronglyMeasurable.aestronglyMeasurable (K*C)
    apply Eventually.of_forall;intro x
    change ‖g x.1*F (actualLabOccupation S x.1 x.2.toNNReal)‖≤_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hgK _) (hC _) (abs_nonneg _) hK
  have Heq:(∫a,g a*(∫v in (s:ℝ)..(t:ℝ),F (actualLabOccupation S a v.toNNReal)) ∂μ)=
      ∫a,(∫v in (s:ℝ)..(t:ℝ),q a v) ∂μ:=by
    apply integral_congr_ae
    exact Eventually.of_forall fun a=>(intervalIntegral.integral_const_mul (g a) (fun v=>F (actualLabOccupation S a v.toNNReal))).symm
  rw [Heq]
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]
  change (∫a,∫v,q a v ∂ν ∂μ)=∫v,∫a,q a v ∂μ ∂ν
  exact integral_integral_swap hQ
#print axioms particleLabTimeIntegral_integrable
#print axioms particleLabWeightedMean_fubini
end
end ASEP1D

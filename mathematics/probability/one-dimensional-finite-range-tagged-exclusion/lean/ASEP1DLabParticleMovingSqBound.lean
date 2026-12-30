import ASEP1DLabParticleStationarySqBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem particleLab_movingSqBound (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (T:NNReal) (G:ℝ→(ℤ→Bool)→ℝ)
    (hG:Measurable (Function.uncurry G)) (C A:ℝ) (hC:∀v η,|G v η|≤C)
    (hA:∀v,∫η,G v η ^ 2 ∂palmMeasure ρ hρ hρ1≤A):
    ρ*(∫a,(∫v in (0:ℝ)..(T:ℝ),G v (actualLabOccupation S a v.toNNReal)^2) ∂pathLaw S ρ hρ hρ1 p hp)≤(T:ℝ)*A:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let ν:=volume.restrict (Ioc (0:ℝ) (T:ℝ))
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  let q:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:ℝ)=>G v (actualLabOccupation S a v.toNNReal)^2
  have hq:Measurable (Function.uncurry q):=by
    have Hm:Measurable (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>(q.1,q.2.toNNReal)):=measurable_fst.prodMk ((show Measurable Real.toNNReal by fun_prop).comp measurable_snd)
    exact (hG.comp (measurable_snd.prodMk ((actualLabOccupation_jointMeasurable S).comp Hm))).pow_const 2
  have hb:∀a v,|q a v|≤C^2:=by
    intro a v
    unfold q
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [hC v (actualLabOccupation S a v.toNNReal),abs_nonneg (G v (actualLabOccupation S a v.toNNReal)),sq_abs (G v (actualLabOccupation S a v.toNNReal))]
  have hQ:Integrable (Function.uncurry q) (μ.prod ν):=by
    apply Integrable.of_bound hq.stronglyMeasurable.aestronglyMeasurable (C^2)
    exact Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hb a.1 a.2
  simp_rw [intervalIntegral.integral_of_le (show (0:ℝ)≤(T:ℝ) by exact NNReal.coe_nonneg T)]
  change ρ*(∫a,∫v,q a v ∂ν ∂μ)≤_
  rw [integral_integral_swap hQ,←integral_const_mul]
  have H:∀v,ρ*(∫a,q a v∂μ)≤A:=by
    intro v
    have hm:Measurable (G v):=hG.comp (measurable_const.prodMk measurable_id)
    exact (particleLab_stationarySqBound S hS hSym ρ hρ hρ1 p hp hpos v.toNNReal (G v) hm C (hC v)).trans (hA v)
  have hb0:Integrable (fun v=>ρ*(∫a,q a v∂μ)) ν:=(hQ.integral_prod_right).const_mul _
  have H0:=integral_mono hb0 (integrable_const A) H
  convert H0 using 1
  rw [integral_const]
  simp [ν,Measure.real,Real.volume_Ioc]
#print axioms particleLab_movingSqBound
end
end ASEP1D

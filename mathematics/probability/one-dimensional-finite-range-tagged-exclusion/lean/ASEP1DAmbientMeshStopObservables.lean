import ASEP1DGapMeshJumpBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 800000
theorem ambientMeshStop_evalMeasurable (S:Finset ℤ) (G:Set (ℤ→Bool)) (hG:MeasurableSet G) (T:NNReal) (n:ℕ):
    Measurable (fun ω=>actualAmbientOrderEnvAdapted S (ambientMeshStopTime S G T n ω) ω):=by
  have H:Measurable (fun q:PathTime S=>actualAmbientOrderEnvAdapted S q.2 q.1):=actualAmbientOrderEnvAdapted_jointMeasurable S
  have hm:Measurable (fun ω=>((ω,ambientMeshStopTime S G T n ω):PathTime S)):=measurable_id.prodMk (ambientMeshStopTime_measurable S G hG T n)
  change Measurable ((fun q:PathTime S=>actualAmbientOrderEnvAdapted S q.2 q.1) ∘ (fun ω=>(ω,ambientMeshStopTime S G T n ω)))
  exact H.comp hm
theorem ambientMeshStop_evalIntegrable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (G:Set (ℤ→Bool)) (hG:MeasurableSet G) (T:NNReal) (n:ℕ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    Integrable (fun ω=>F (actualAmbientOrderEnvAdapted S (ambientMeshStopTime S G T n ω) ω)) (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  exact Integrable.of_bound (hF.comp (ambientMeshStop_evalMeasurable S G hG T n)).stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs];exact hC _)
theorem ambientMeshStop_timeIntegrable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (G:Set (ℤ→Bool)) (hG:MeasurableSet G) (T:NNReal) (n:ℕ):
    Integrable (fun ω=>(ambientMeshStopTime S G T n ω:ℝ)) (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  apply Integrable.of_bound ((show Measurable (fun x:NNReal=>(x:ℝ)) by fun_prop).comp (ambientMeshStopTime_measurable S G hG T n)).stronglyMeasurable.aestronglyMeasurable (T:ℝ)
  exact Eventually.of_forall fun ω=>by change ‖(ambientMeshStopTime S G T n ω:ℝ)‖≤T;rw [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)];exact NNReal.coe_le_coe.mpr (ambientMeshStopTime_le S G T n ω)
theorem ambientMeshStop_integralIntegrable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (G:Set (ℤ→Bool)) (hG:MeasurableSet G) (T:NNReal) (n:ℕ) (J:(ℤ→Bool)→ℝ) (hJ:Measurable J) (M:ℝ) (hM:∀η,|J η|≤M):
    Integrable (fun ω=>∫v in 0..(ambientMeshStopTime S G T n ω:ℝ),J (actualAmbientOrderEnvAdapted S v.toNNReal ω)) (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hM0:0≤M:=(abs_nonneg (J default)).trans (hM _)
  apply Integrable.of_bound (ambientMeshStopIntegral_measurable S G hG T n J hJ M hM).stronglyMeasurable.aestronglyMeasurable (M*(T:ℝ))
  exact Eventually.of_forall fun ω=>by
    have H:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun v=>J (actualAmbientOrderEnvAdapted S v.toNNReal ω)) (a:=0) (b:=(ambientMeshStopTime S G T n ω:ℝ)) (C:=M) (fun v hv=>by rw [Real.norm_eq_abs];exact hM _)
    rw [sub_zero,abs_of_nonneg (by positivity)] at H
    exact H.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (ambientMeshStopTime_le S G T n ω)) hM0)
#print axioms ambientMeshStop_evalMeasurable
#print axioms ambientMeshStop_evalIntegrable
#print axioms ambientMeshStop_timeIntegrable
#print axioms ambientMeshStop_integralIntegrable
end
end ASEP1D

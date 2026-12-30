import ASEP1DInitialRaySecondMoment
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem actualInitialRay_covariance (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (a:ℝ) (s t:NNReal):
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let I:=fun t ω=>initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t)
    (∫ω,I s ω*I t ω∂μ)=ρ*(1-ρ)*(initialRayClock a (min s t):ℝ):=by
  intro μ I
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hM(t:NNReal):MemLp (I t) 2 μ:=(actualInitialRay_memLpFourth S hS ρ hρ hρ1 p hp a t).1.mono_exponent (by norm_num)
  have h2(t:NNReal):(∫ω,(I t ω)^2∂μ)=ρ*(1-ρ)*(initialRayClock a t:ℝ):=actualInitialRay_second S hS ρ hρ hρ1 p hp _ _
  have hD(s t:NNReal)(hst:s≤t):(∫ω,(I t ω-I s ω)^2∂μ)=ρ*(1-ρ)*((initialRayClock a t:ℝ)-(initialRayClock a s:ℝ)):=by
    rw [←Nat.cast_sub (initialRayClock_mono a hst)]
    exact actualInitialRayDifference_second S hS ρ hρ hρ1 p hp _ _ _ (initialRayClock_mono a hst)
  have hC(s t:NNReal)(hst:s≤t):(∫ω,I s ω*I t ω∂μ)=ρ*(1-ρ)*(initialRayClock a s:ℝ):=by
    have hS2:= (memLp_two_iff_integrable_sq (hM s).aestronglyMeasurable).mp (hM s)
    have hT2:= (memLp_two_iff_integrable_sq (hM t).aestronglyMeasurable).mp (hM t)
    have hST:= (hM s).integrable_mul (hM t)
    have H: (∫ω,(I t ω-I s ω)^2∂μ)= (∫ω,(I t ω)^2∂μ)+(∫ω,(I s ω)^2∂μ)-2*(∫ω,I s ω*I t ω∂μ):=by
      have he:(fun ω=>(I t ω-I s ω)^2)=(fun ω=>I t ω^2+I s ω^2-2*(I s ω*I t ω)):=by ext ω;ring
      rw [he]
      have J:=integral_sub (hT2.add hS2) (hST.const_mul 2)
      simp only [Pi.add_apply,Pi.mul_apply] at J
      rw [J,integral_add hT2 hS2,integral_const_mul]
    rw [hD _ _ hst,h2,h2] at H
    linarith
  rcases le_total s t with h|h
  · rw [min_eq_left h];exact hC _ _ h
  · rw [min_eq_right h]
    simp_rw [mul_comm (I s _)]
    exact hC _ _ h
theorem actualInitialRay_mean (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (a:ℝ) (t:NNReal):
    (∫ω,initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t)∂pathLaw S ρ hρ hρ1 p hp)=0:=by
  rw [←integral_map (f:=fun η=>initialRaySum ρ η (decide (0≤a)) (initialRayClock a t)) (envAt_measurable S 0).aemeasurable (initialRaySum_measurable _ _ _).stronglyMeasurable.aestronglyMeasurable,envAt_stationary S hS ρ hρ hρ1 p hp 0]
  have H:=initialRayBlock_mean ρ hρ hρ1 (decide (0≤a)) 0 (initialRayClock a t)
  have hEq(η:ℤ→Bool):initialRaySum ρ η (decide (0≤a)) (initialRayClock a t)=(if decide (0≤a) then -1 else 1)*initialRayBlock ρ (decide (0≤a)) 0 (initialRayClock a t) η:=by
    simpa [initialRaySum_zero] using initialRaySum_difference ρ η (decide (0≤a)) 0 (initialRayClock a t) (zero_le _)
  simp_rw [hEq,integral_const_mul,H,mul_zero]
#print axioms actualInitialRay_covariance
#print axioms actualInitialRay_mean
end
end ASEP1D

import ASEP1DVacancyFrontGenerator
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem ambientCylinder_meshStopGenerator_errorAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (H:Set (ℤ→Bool)) (R:ℤ) (hH:orderPhysicalSupport R (H.indicator (fun _=>(1:ℝ)))) (T:NNReal) (G:(ℤ→Bool)→ℝ) (hG:Measurable G) (M c:ℝ) (hM:0≤M) (hc:0≤c)
    (hB:∀η,|G η|≤M) (hD:∀η,labTwoSided η→η∈H→G η≤ -c):
    ∀ᵐω∂pathLaw S ρ hρ hρ1 p hp,∀ᶠn:ℕ in atTop,
      (∫v in 0..(ambientMeshStopTime S (H) T n ω:ℝ),G (actualAmbientOrderEnvAdapted S v.toNNReal ω))+
        c*(ambientMeshStopTime S (H) T n ω:ℝ)≤(M+c)*(rankMeshWidth 0 T n:ℝ):=by
  let F: (ℤ→Bool)→ℝ:=H.indicator (fun _=>1)
  filter_upwards [actualAmbientCylinder_locallyRegAE S hS ρ hρ hρ1 p hp R F hH,actualAmbientOrderEnvAdapted_exactAllAE S hS ρ hρ hρ1 p hp,actualAmbientOrderEnv_twoSidedAE S hS ρ hρ hρ1 p hp] with ω hr he hTwo
  let f:=fun t=>F (actualAmbientOrderEnvAdapted S t ω)
  let P:=fun x:ℝ=>x=1
  have hL:∀v:NNReal,0<v→∃b,leftConstantAt f v b:=by
    intro t ht
    obtain ⟨l,hl,hh⟩:=hr.1 t ht
    refine ⟨ambientCylinderBefore S F ω t,l,hl,fun v hv hvt=>?_⟩
    unfold f
    rw [he v]
    exact hh v hv hvt
  have hR:∀v:NNReal,∃r:NNReal,v<r∧∀w:NNReal,v≤w→w<r→f w=f v:=by
    intro t
    obtain ⟨r,hr',hh⟩:=hr.2 t
    refine ⟨r,hr',fun w hw hwr=>?_⟩
    unfold f;rw [he w,he t]
    exact hh w hw hwr
  have hP:∀t,P (f t)↔actualAmbientOrderEnvAdapted S t ω∈H:=by
    intro t
    unfold P f F
    by_cases h:actualAmbientOrderEnvAdapted S t ω∈H<;>simp [h]
  have hg:Measurable (fun v:ℝ=>G (actualAmbientOrderEnvAdapted S v.toNNReal ω)):=hG.comp (ambientState_realTimeMeasurable S ω)
  have hgD:∀v:ℝ,0≤v→v≤T→P (f v.toNNReal)→G (actualAmbientOrderEnvAdapted S v.toNNReal ω)≤ -c:=by
    intro v hv hvt hF
    exact hD _ (hTwo _) ((hP _).mp hF)
  have E:=meshStop_generatorBound_eventually f P T hL hR _ hg M c hM hc (fun v=>hB _) hgD
  have e:∀n,meshStopTime (fun (_:Unit) t=>f t) P T n ()=ambientMeshStopTime S H T n ω:=by
    intro n
    unfold ambientMeshStopTime meshStopTime
    unfold gridStop
    simp_rw [hP]
  change ∀ᶠn:ℕ in atTop, _ at E
  filter_upwards [E] with n hn
  rw [←e n]
  exact hn
theorem ambientCylinder_meshStopGenerator_errorIntegral (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (H:Set (ℤ→Bool)) (hHS:MeasurableSet H) (R:ℤ) (hHR:orderPhysicalSupport R (H.indicator (fun _=>(1:ℝ)))) (T:NNReal) (G:(ℤ→Bool)→ℝ) (hG:Measurable G) (M c:ℝ) (hM:0≤M) (hc:0≤c)
    (hB:∀η,|G η|≤M) (hD:∀η,labTwoSided η→η∈H→G η≤ -c)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))):
    Tendsto (fun n=>∫ω in B,max 0 ((∫v in 0..(ambientMeshStopTime S (H) T n ω:ℝ),G (actualAmbientOrderEnvAdapted S v.toNNReal ω))+
        c*(ambientMeshStopTime S (H) T n ω:ℝ)) ∂pathLaw S ρ hρ hρ1 p hp) atTop (𝓝 0):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let τ:=ambientMeshStopTime S H T
  let X:=fun n ω=>(∫v in 0..(τ n ω:ℝ),G (actualAmbientOrderEnvAdapted S v.toNNReal ω))+c*(τ n ω:ℝ)
  have hX(n:ℕ):Measurable (X n):=(ambientMeshStopIntegral_measurable S H hHS T n G hG M hB).add (measurable_const.mul ((show Measurable (fun x:NNReal=>(x:ℝ)) by fun_prop).comp (ambientMeshStopTime_measurable S H hHS T n)))
  have hE:=ambientCylinder_meshStopGenerator_errorAE S hS ρ hρ hρ1 p hp H R hHR T G hG M c hM hc hB hD
  have hR:Tendsto (fun n=>(M+c)*(rankMeshWidth 0 T n:ℝ)) atTop (𝓝 0):=by
    have H:Tendsto (fun n=>(rankMeshWidth 0 T n:ℝ)) atTop (𝓝 0):=by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [rankMeshWidth_small 0 T (zero_le _) ε hε] with n hn
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
      exact hn
    simpa only [mul_zero] using (tendsto_const_nhds (x:=M+c)).mul H
  apply boundedPositiveError_integralZero (μ.restrict B) X (fun n=>(hX n).stronglyMeasurable.aestronglyMeasurable) ((M+c)*(T:ℝ)) (by positivity) _ _ hR (ae_restrict_of_ae hE)
  intro n
  filter_upwards [] with ω
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun v=>G (actualAmbientOrderEnvAdapted S v.toNNReal ω)) (a:=0) (b:=(τ n ω:ℝ)) (C:=M) (fun v hv=>by rw [Real.norm_eq_abs];exact hB _)
  have hτ0:0≤(τ n ω:ℝ):=by positivity
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hτ0] at h
  have ht:((τ n ω:NNReal):ℝ)≤T:=NNReal.coe_le_coe.mpr (ambientMeshStopTime_le S H T n ω)
  unfold X
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (by positivity:c*(τ n ω:ℝ)≥0)]
  nlinarith only [h,mul_le_mul_of_nonneg_left ht (add_nonneg hM hc)]
#print axioms ambientCylinder_meshStopGenerator_errorAE
#print axioms ambientCylinder_meshStopGenerator_errorIntegral
end
end ASEP1D

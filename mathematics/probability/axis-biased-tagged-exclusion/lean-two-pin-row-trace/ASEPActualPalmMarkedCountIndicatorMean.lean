import ASEPActualPalmMarkedStationaryCountMean
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedCountIncreaseTest (i:Fin 4) (c d:ActualPalmCountRegister):ℂ:=
  if c i<d i then 1 else 0

theorem actualPalmMarkedCountIncreaseTestBound (i:Fin 4) (c d:ActualPalmCountRegister):
    ‖actualPalmMarkedCountIncreaseTest i c d‖≤1:=by unfold actualPalmMarkedCountIncreaseTest;split_ifs <;> simp

theorem actualPalmMarkedCountIncreaseGenerator (p:Fin 4→ℝ) (i:Fin 4) (u:ActualPalmMarkedState):
    actualPalmMarkedCountOnlyGenerator p (actualPalmMarkedCountIncreaseTest i u.2) u=
      (actualPalmMarkedRate p i u:ℂ):=by
  unfold actualPalmMarkedCountOnlyGenerator
  rw [Finset.sum_eq_single i]
  · unfold actualPalmMarkedCountIncreaseTest actualPalmMarkedRate
    rw [actualPalmMarkedArrowCount]
    by_cases h:actualPalmArrowGate (i,none) u.1=true <;> simp [h]
  · intro j _ hj
    unfold actualPalmMarkedCountIncreaseTest
    rw [actualPalmMarkedArrowCount]
    simp [hj]
  · simp

theorem actualPalmMarkedCountIncreaseFirstJump (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4)
    (u:ActualPalmMarkedState) (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i:Fin 4,p i))*t≤1/2):
    ‖(∫z,actualPalmMarkedCountIncreaseTest i u.2 z.2 ∂actualPalmMarkedTransitionMeasure p hp t ht u)-(t:ℂ)*(actualPalmMarkedRate p i u:ℂ)‖≤
      2*((8*(∑i:Fin 4,p i))*t)^2:=by
  let F:=actualPalmMarkedCountIncreaseTest i u.2
  let G:=actualPalmMarkedCountSup F 1 (actualPalmMarkedCountIncreaseTestBound i u.2)
  have H:=actualPalmMarkedCountOnlySemigroupTaylorError p hp F 1 (actualPalmMarkedCountIncreaseTestBound i u.2) t ht hsmall u
  have he:actualPalmMarkedCountOnlyGenerator p F u=(actualPalmMarkedRate p i u:ℂ):=actualPalmMarkedCountIncreaseGenerator p i u
  rw [he,show F u.2=0 by simp [F,actualPalmMarkedCountIncreaseTest],sub_zero,mul_one] at H
  have J:=actualPalmMarkedTransitionSupIntegral p hp t ht u G
  change (∫z,F z.2 ∂actualPalmMarkedTransitionMeasure p hp t ht u)=(actualPalmMarkedInfiniteSupSemigroup p hp t ht G).1 u at J
  rw [J];exact H

theorem actualPalmMarkedCountIncreasePairMeasurable (i:Fin 4):
    Measurable (fun z:ActualPalmMarkedState×ActualPalmMarkedState=>(actualPalmMarkedCountIncreaseTest i z.1.2 z.2.2).re):=by
  have h1:Measurable (fun z:ActualPalmMarkedState×ActualPalmMarkedState=>z.1.2 i):=(measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
  have h2:Measurable (fun z:ActualPalmMarkedState×ActualPalmMarkedState=>z.2.2 i):=(measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  have hA:MeasurableSet {z:ActualPalmMarkedState×ActualPalmMarkedState|z.1.2 i<z.2.2 i}:=measurableSet_lt h1 h2
  have he:(fun z:ActualPalmMarkedState×ActualPalmMarkedState=>(actualPalmMarkedCountIncreaseTest i z.1.2 z.2.2).re)=
    {z:ActualPalmMarkedState×ActualPalmMarkedState|z.1.2 i<z.2.2 i}.indicator (fun _=>(1:ℝ)):=by
    funext z;unfold actualPalmMarkedCountIncreaseTest
    by_cases h:z.1.2 i<z.2.2 i <;> simp [h]
  rw [he]
  exact measurable_const.indicator hA

theorem actualPalmMarkedCountIncreasePathMeanError (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (s d:NNReal) (hd:0<d)
    (hsmall:(8*(∑i:Fin 4,p i))*(d:ℝ)≤1/2):
    |(∫a,(actualPalmMarkedCountIncreaseTest i (actualPalmMarkedCountRegularization a s) (actualPalmMarkedCountRegularization a (s+d))).re
       ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)-
      (d:ℝ)*(p i*(1-ρ))|≤2*((8*(∑i:Fin 4,p i))*(d:ℝ))^2:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let ν:=actualPalmMarkedInitialAt ρ hρ hρ1 p hp s s.2
  let K:=actualPalmMarkedMarkovKernel p hp d d.2
  let r:=fun a:ActualPalmMarkedRealTimePath=>(actualPalmMarkedJointRegularization a s,actualPalmMarkedJointRegularization a (s+d))
  let f:=fun z:ActualPalmMarkedState×ActualPalmMarkedState=>(actualPalmMarkedCountIncreaseTest i z.1.2 z.2.2).re
  let g:=fun u:ActualPalmMarkedState=>(d:ℝ)*actualPalmMarkedRate p i u
  let B:=1+(d:ℝ)*p i
  let C:=2*((8*(∑i:Fin 4,p i))*(d:ℝ))^2
  have hB:0≤B:=add_nonneg (by norm_num) (mul_nonneg d.2 (hp i))
  have hC:0≤C:=by positivity
  haveI:IsProbabilityMeasure ν:=actualPalmMarkedInitialAtProbability ρ hρ hρ1 p hp s s.2
  have hf:Measurable f:=actualPalmMarkedCountIncreasePairMeasurable i
  have hg:Measurable g:=measurable_const.mul (actualPalmMarkedRateMeasurable p i)
  have hF':∀z,|f z|≤B:=fun z=>
    ((Complex.abs_re_le_norm _).trans (actualPalmMarkedCountIncreaseTestBound i _ _)).trans (le_add_of_nonneg_right (mul_nonneg d.2 (hp i)))
  have hG':∀u,|g u|≤B:=by
    intro u
    unfold g
    rw [abs_mul,abs_of_nonneg (show 0≤(d:ℝ) from d.2),abs_of_nonneg (actualPalmMarkedRateBounds p hp i _).1]
    exact (mul_le_mul_of_nonneg_left (actualPalmMarkedRateBounds p hp i _).2 d.2).trans (le_add_of_nonneg_left (by norm_num))
  have he:∀u,|(∫z,f (u,z) ∂K u)-g u|≤C:=by
    intro u
    haveI:IsProbabilityMeasure (K u):=inferInstance
    have hI:Integrable (fun z=>actualPalmMarkedCountIncreaseTest i u.2 z.2) (K u):=Integrable.of_bound
      (actualPalmMarkedSupObservableMeasurable (actualPalmMarkedCountSup (actualPalmMarkedCountIncreaseTest i u.2) 1 (actualPalmMarkedCountIncreaseTestBound i u.2))).stronglyMeasurable.aestronglyMeasurable 1
      (Eventually.of_forall fun z=>actualPalmMarkedCountIncreaseTestBound i u.2 z.2)
    change |(∫z,Complex.reCLM (actualPalmMarkedCountIncreaseTest i u.2 z.2) ∂K u)-g u|≤C
    rw [Complex.reCLM.integral_comp_comm hI]
    have H':|((∫z,actualPalmMarkedCountIncreaseTest i u.2 z.2 ∂K u)-(d:ℂ)*(actualPalmMarkedRate p i u:ℂ)).re|≤C:=
      (Complex.abs_re_le_norm _).trans (actualPalmMarkedCountIncreaseFirstJump p hp i u (d:ℝ) d.2 hsmall)
    dsimp [g]
    simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using H'
  have H:=actualPalmKernelBoundedUniformError ν K f g hf hg B C hB hC hF' hG' he
  have hr:Measurable r:=(actualPalmMarkedJointRegularizationMeasurable _).prodMk (actualPalmMarkedJointRegularizationMeasurable _)
  have hr':Measure.map r μ=ν.compProd K:=by
    unfold r
    rw [actualPalmMarkedRegularizedStrictPair ρ hρ hρ1 p hp hpos s (s+d) (lt_add_of_pos_right _ hd)]
    have hD:((s+d:NNReal):ℝ)-(s:ℝ)=(d:ℝ):=by rw [NNReal.coe_add];ring
    simp only [hD];rfl
  have hν:Measure.map Prod.fst ν=actualPalmBernoulliMeasure ρ hρ hρ1:=actualPalmMarkedInitialEnvironment ρ hρ hρ1 p hp s s.2
  change |(∫a,f (r a) ∂μ)-(d:ℝ)*(p i*(1-ρ))|≤C
  rw [←integral_map hr.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable,hr',
    ←actualPalmTagRateEnvStationaryMean ρ hρ hρ1 p hp i,←hν,
    integral_map measurable_fst.aemeasurable (actualPalmTagRateEnvMeasurable p i).stronglyMeasurable.aestronglyMeasurable,←integral_const_mul]
  exact H

#print axioms actualPalmMarkedCountIncreaseTestBound
#print axioms actualPalmMarkedCountIncreaseGenerator
#print axioms actualPalmMarkedCountIncreaseFirstJump
#print axioms actualPalmMarkedCountIncreasePairMeasurable
#print axioms actualPalmMarkedCountIncreasePathMeanError
end
end ASEPTwoPin

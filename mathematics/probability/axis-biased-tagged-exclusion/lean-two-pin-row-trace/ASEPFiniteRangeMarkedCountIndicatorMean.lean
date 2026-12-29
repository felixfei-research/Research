import ASEPFiniteRangeMarkedStationaryCountMean
import ASEPFiniteRangeMarkedMixedTagPathFirstJump
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedCountIncreaseTest (D:Finset Site) (i:{z:Site // z∈D}) (c d:(ASEPFiniteRangeCountRegister D)):ℂ:=
  if c i<d i then 1 else 0

theorem asepFiniteRangeMarkedCountIncreaseTestBound (D:Finset Site) (i:{z:Site // z∈D}) (c d:(ASEPFiniteRangeCountRegister D)):
    ‖asepFiniteRangeMarkedCountIncreaseTest D i c d‖≤1:=by unfold asepFiniteRangeMarkedCountIncreaseTest;split_ifs <;> simp

theorem asepFiniteRangeMarkedCountIncreaseGenerator (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (u:(ASEPFiniteRangeMarkedState D)):
    asepFiniteRangeMarkedCountOnlyGenerator D p (asepFiniteRangeMarkedCountIncreaseTest D i u.2) u=
      (asepFiniteRangeMarkedRate D p i u:ℂ):=by
  unfold asepFiniteRangeMarkedCountOnlyGenerator
  rw [Finset.sum_eq_single i.val]
  · unfold asepFiniteRangeMarkedCountIncreaseTest asepFiniteRangeMarkedRate
    rw [asepFiniteRangeMarkedArrowCount D _ _ i]
    by_cases h:asepFiniteRangeArrowGate (i.val,none) u.1=true <;> simp [h]
  · intro j _ hj
    unfold asepFiniteRangeMarkedCountIncreaseTest
    rw [asepFiniteRangeMarkedArrowCount D _ _ i]
    simp [hj]
  · intro h;exact (h i.2).elim

theorem asepFiniteRangeMarkedCountIncreaseFirstJump (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D})
    (u:(ASEPFiniteRangeMarkedState D)) (t:ℝ) (ht:0≤t) (hsmall:(16*(∑i∈D,p i))*t≤1/2):
    ‖(∫z,asepFiniteRangeMarkedCountIncreaseTest D i u.2 z.2 ∂asepFiniteRangeMarkedTransitionMeasure D p hp t ht u)-(t:ℂ)*(asepFiniteRangeMarkedRate D p i u:ℂ)‖≤
      2*((16*(∑i∈D,p i))*t)^2:=by
  let F:=asepFiniteRangeMarkedCountIncreaseTest D i u.2
  let G:=asepFiniteRangeMarkedCountSup D F 1 (asepFiniteRangeMarkedCountIncreaseTestBound D i u.2)
  have H:=asepFiniteRangeMarkedCountOnlySemigroupTaylorError D p hp F 1 (asepFiniteRangeMarkedCountIncreaseTestBound D i u.2) t ht hsmall u
  have he:asepFiniteRangeMarkedCountOnlyGenerator D p F u=(asepFiniteRangeMarkedRate D p i u:ℂ):=asepFiniteRangeMarkedCountIncreaseGenerator D p i u
  rw [he,show F u.2=0 by simp [F,asepFiniteRangeMarkedCountIncreaseTest],sub_zero,mul_one] at H
  have J:=asepFiniteRangeMarkedTransitionSupIntegral D p hp t ht u G
  change (∫z,F z.2 ∂asepFiniteRangeMarkedTransitionMeasure D p hp t ht u)=(asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht G).1 u at J
  rw [J];exact H

theorem asepFiniteRangeMarkedCountIncreasePairMeasurable (D:Finset Site) (i:{z:Site // z∈D}):
    Measurable (fun z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)=>(asepFiniteRangeMarkedCountIncreaseTest D i z.1.2 z.2.2).re):=by
  have h1:Measurable (fun z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)=>z.1.2 i):=(measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
  have h2:Measurable (fun z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)=>z.2.2 i):=(measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  have hA:MeasurableSet {z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)|z.1.2 i<z.2.2 i}:=measurableSet_lt h1 h2
  have he:(fun z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)=>(asepFiniteRangeMarkedCountIncreaseTest D i z.1.2 z.2.2).re)=
    {z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)|z.1.2 i<z.2.2 i}.indicator (fun _=>(1:ℝ)):=by
    funext z;unfold asepFiniteRangeMarkedCountIncreaseTest
    by_cases h:z.1.2 i<z.2.2 i <;> simp [h]
  rw [he]
  exact measurable_const.indicator hA

theorem asepFiniteRangeMarkedCountIncreasePathMeanError (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hD:∀z∈D,z≠0) (i:{z:Site // z∈D}) (s d:NNReal) (hd:0<d)
    (hsmall:(16*(∑i∈D,p i))*(d:ℝ)≤1/2):
    |(∫a,(asepFiniteRangeMarkedCountIncreaseTest D i (asepFiniteRangeMarkedCountRegularization D a s) (asepFiniteRangeMarkedCountRegularization D a (s+d))).re
       ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)-
      (d:ℝ)*(p i*(1-ρ))|≤2*((16*(∑i∈D,p i))*(d:ℝ))^2:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let ν:=asepFiniteRangeMarkedInitialAt D ρ hρ hρ1 p hp s s.2
  let K:=asepFiniteRangeMarkedMarkovKernel D p hp d d.2
  let r:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(asepFiniteRangeMarkedJointRegularization D a s,asepFiniteRangeMarkedJointRegularization D a (s+d))
  let f:=fun z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)=>(asepFiniteRangeMarkedCountIncreaseTest D i z.1.2 z.2.2).re
  let g:=fun u:(ASEPFiniteRangeMarkedState D)=>(d:ℝ)*asepFiniteRangeMarkedRate D p i u
  let B:=1+(d:ℝ)*p i
  let C:=2*((16*(∑i∈D,p i))*(d:ℝ))^2
  have hB:0≤B:=add_nonneg (by norm_num) (mul_nonneg d.2 (hp i))
  have hC:0≤C:=by positivity
  haveI:IsProbabilityMeasure ν:=asepFiniteRangeMarkedInitialAtProbability D ρ hρ hρ1 p hp s s.2
  have hf:Measurable f:=asepFiniteRangeMarkedCountIncreasePairMeasurable D i
  have hg:Measurable g:=measurable_const.mul (asepFiniteRangeMarkedRateMeasurable D p i)
  have hF':∀z,|f z|≤B:=fun z=>
    ((Complex.abs_re_le_norm _).trans (asepFiniteRangeMarkedCountIncreaseTestBound D i _ _)).trans (le_add_of_nonneg_right (mul_nonneg d.2 (hp i)))
  have hG':∀u,|g u|≤B:=by
    intro u
    unfold g
    rw [abs_mul,abs_of_nonneg (show 0≤(d:ℝ) from d.2),abs_of_nonneg (asepFiniteRangeMarkedRateBounds D p hp i _).1]
    exact (mul_le_mul_of_nonneg_left (asepFiniteRangeMarkedRateBounds D p hp i _).2 d.2).trans (le_add_of_nonneg_left (by norm_num))
  have he:∀u,|(∫z,f (u,z) ∂K u)-g u|≤C:=by
    intro u
    haveI:IsProbabilityMeasure (K u):=inferInstance
    have hI:Integrable (fun z=>asepFiniteRangeMarkedCountIncreaseTest D i u.2 z.2) (K u):=Integrable.of_bound
      (asepFiniteRangeMarkedSupObservableMeasurable D (asepFiniteRangeMarkedCountSup D (asepFiniteRangeMarkedCountIncreaseTest D i u.2) 1 (asepFiniteRangeMarkedCountIncreaseTestBound D i u.2))).stronglyMeasurable.aestronglyMeasurable 1
      (Eventually.of_forall fun z=>asepFiniteRangeMarkedCountIncreaseTestBound D i u.2 z.2)
    change |(∫z,Complex.reCLM (asepFiniteRangeMarkedCountIncreaseTest D i u.2 z.2) ∂K u)-g u|≤C
    rw [Complex.reCLM.integral_comp_comm hI]
    have H':|((∫z,asepFiniteRangeMarkedCountIncreaseTest D i u.2 z.2 ∂K u)-(d:ℂ)*(asepFiniteRangeMarkedRate D p i u:ℂ)).re|≤C:=
      (Complex.abs_re_le_norm _).trans (asepFiniteRangeMarkedCountIncreaseFirstJump D p hp i u (d:ℝ) d.2 hsmall)
    dsimp [g]
    simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using H'
  have H:=actualPalmKernelBoundedUniformError ν K f g hf hg B C hB hC hF' hG' he
  have hr:Measurable r:=(asepFiniteRangeMarkedJointRegularizationMeasurable D _).prodMk (asepFiniteRangeMarkedJointRegularizationMeasurable D _)
  have hr':Measure.map r μ=ν.compProd K:=by
    unfold r
    rw [asepFiniteRangeMarkedRegularizedStrictPair D ρ hρ hρ1 p hp s (s+d) (lt_add_of_pos_right _ hd)]
    have hdifference:((s+d:NNReal):ℝ)-(s:ℝ)=(d:ℝ):=by rw [NNReal.coe_add];ring
    simp only [hdifference];rfl
  have hν:Measure.map Prod.fst ν=actualPalmBernoulliMeasure ρ hρ hρ1:=asepFiniteRangeMarkedInitialStationary ρ hρ hρ1 D hD p hp s s.2
  change |(∫a,f (r a) ∂μ)-(d:ℝ)*(p i*(1-ρ))|≤C
  rw [←integral_map hr.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable,hr',
    ←asepFiniteRangeTagRateEnvStationaryMean D ρ hρ hρ1 p hp i,←hν,
    integral_map measurable_fst.aemeasurable (asepFiniteRangeTagRateEnvMeasurable D p i).stronglyMeasurable.aestronglyMeasurable,←integral_const_mul]
  exact H

#print axioms asepFiniteRangeMarkedCountIncreaseTestBound
#print axioms asepFiniteRangeMarkedCountIncreaseGenerator
#print axioms asepFiniteRangeMarkedCountIncreaseFirstJump
#print axioms asepFiniteRangeMarkedCountIncreasePairMeasurable
#print axioms asepFiniteRangeMarkedCountIncreasePathMeanError
end
end ASEPTwoPin

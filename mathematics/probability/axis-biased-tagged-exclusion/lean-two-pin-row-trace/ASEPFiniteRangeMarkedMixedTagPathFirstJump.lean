import ASEPFiniteRangeMarkedRegularizedPairLaw
import ASEPActualPalmKernelBoundedUniformError
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeTagGradientReal (D:Finset Site) (F:ActualPalmObservable) (p:Site→ℝ) (i:{z:Site // z∈D}) (η:ActualPalmConfig):ℝ:=
  p i*(F (asepFiniteRangeArrowUpdate (i.val,none) η)-F η).re

theorem asepFiniteRangeTagGradientRealMeasurable (D:Finset Site) (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M) (p:Site→ℝ) (i:{z:Site // z∈D}):
    Measurable (asepFiniteRangeTagGradientReal D F p i):=by
  let U:=actualPalmSupLocalObservable V F hF M hM
  let W:=actualPalmSupLocalObservable (asepFiniteRangeArrowUpdateSupport V (i.val,none)) (F∘asepFiniteRangeArrowUpdate (i.val,none))
    (asepFiniteRangeArrowUpdateSupportCorrect V (i.val,none) F hF) M (fun η=>hM _)
  change Measurable (fun η=>p i*(W.1 η-U.1 η).re)
  exact measurable_const.mul (Complex.continuous_re.measurable.comp ((actualPalmSupObservableMeasurable W).sub (actualPalmSupObservableMeasurable U)))

theorem asepFiniteRangeTagGradientRealBound (D:Finset Site) (F:ActualPalmObservable) (M:ℝ) (hM:∀η,‖F η‖≤M) (p:Site→ℝ) (hp:∀i,0≤p i)
    (i:{z:Site // z∈D}) (η:ActualPalmConfig):
    |asepFiniteRangeTagGradientReal D F p i η|≤p i*(2*M):=by
  unfold asepFiniteRangeTagGradientReal
  rw [abs_mul,abs_of_nonneg (hp i)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans (by linarith [hM η,hM (asepFiniteRangeArrowUpdate (i.val,none) η)]))) (hp i)

theorem asepFiniteRangeMarkedMixedTagTestPairMeasurable (D:Finset Site) (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M) (i:{z:Site // z∈D}):
    Measurable (fun z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)=>(asepFiniteRangeMarkedMixedTagTest D F i z.1 z.2).re):=by
  let U:=actualPalmSupLocalObservable V F hF M hM
  have h1:Measurable (fun z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)=>z.1.2 i):=(measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
  have h2:Measurable (fun z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)=>z.2.2 i):=(measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  have hA:MeasurableSet {z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)|z.1.2 i<z.2.2 i}:=measurableSet_lt h1 h2
  have hD:Measurable (fun z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)=>(F z.2.1-F z.1.1).re):=
    Complex.continuous_re.measurable.comp (((actualPalmSupObservableMeasurable U).comp (measurable_fst.comp measurable_snd)).sub
      ((actualPalmSupObservableMeasurable U).comp (measurable_fst.comp measurable_fst)))
  have he:(fun z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)=>(asepFiniteRangeMarkedMixedTagTest D F i z.1 z.2).re)=
    {z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)|z.1.2 i<z.2.2 i}.indicator (fun z=>(F z.2.1-F z.1.1).re):=by
    funext z;unfold asepFiniteRangeMarkedMixedTagTest
    by_cases h:z.1.2 i<z.2.2 i <;> simp [h]
  rw [he]
  exact hD.indicator hA

theorem asepFiniteRangeMarkedMixedTagPathFirstJump (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hD:∀z∈D,z≠0) (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M) (i:{z:Site // z∈D}) (s d:NNReal) (hd:0<d)
    (hsmall:(8*(∑i∈D,p i))*(d:ℝ)≤1/2):
    |(∫a,(asepFiniteRangeMarkedMixedTagTest D F i (asepFiniteRangeMarkedJointRegularization D a s) (asepFiniteRangeMarkedJointRegularization D a (s+d))).re
       ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)-
      (d:ℝ)*(∫η,asepFiniteRangeTagGradientReal D F p i η ∂actualPalmBernoulliMeasure ρ hρ hρ1)|≤
        (2*M)*((8*(∑i∈D,p i))*(d:ℝ))^2*actualPalmMarkedTaylorTailConstant V.card:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let ν:=asepFiniteRangeMarkedInitialAt D ρ hρ hρ1 p hp s s.2
  let K:=asepFiniteRangeMarkedMarkovKernel D p hp d d.2
  let r:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(asepFiniteRangeMarkedJointRegularization D a s,asepFiniteRangeMarkedJointRegularization D a (s+d))
  let f:=fun z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)=>(asepFiniteRangeMarkedMixedTagTest D F i z.1 z.2).re
  let g:=fun u:(ASEPFiniteRangeMarkedState D)=>(d:ℝ)*asepFiniteRangeTagGradientReal D F p i u.1
  let B:=2*M+(d:ℝ)*(p i*(2*M))
  let C:=(2*M)*((8*(∑i∈D,p i))*(d:ℝ))^2*actualPalmMarkedTaylorTailConstant V.card
  have hM0:0≤M:=(norm_nonneg _).trans (hM (fun _=>false))
  have hB:0≤B:=add_nonneg (by positivity) (mul_nonneg d.2 (mul_nonneg (hp i) (by positivity)))
  have hC:0≤C:=mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (actualPalmMarkedTaylorTailConstantNonneg _)
  haveI:IsProbabilityMeasure ν:=asepFiniteRangeMarkedInitialAtProbability D ρ hρ hρ1 p hp s s.2
  have hf:Measurable f:=asepFiniteRangeMarkedMixedTagTestPairMeasurable D V F hF M hM i
  have hg:Measurable g:=measurable_const.mul ((asepFiniteRangeTagGradientRealMeasurable D V F hF M hM p i).comp measurable_fst)
  have hF':∀z,|f z|≤B:=fun z=>
    ((Complex.abs_re_le_norm _).trans (asepFiniteRangeMarkedMixedTagTestBound D F M hM i _ _)).trans (le_add_of_nonneg_right (mul_nonneg d.2 (mul_nonneg (hp i) (by positivity))))
  have hG':∀u,|g u|≤B:=by
    intro u
    unfold g
    rw [abs_mul,abs_of_nonneg (show 0≤(d:ℝ) from d.2)]
    exact (mul_le_mul_of_nonneg_left (asepFiniteRangeTagGradientRealBound D F M hM p hp i _) d.2).trans (le_add_of_nonneg_left (by positivity))
  have he:∀u,|(∫z,f (u,z) ∂K u)-g u|≤C:=by
    intro u
    haveI:IsProbabilityMeasure (K u):=inferInstance
    have hI:Integrable (asepFiniteRangeMarkedMixedTagTest D F i u) (K u):=Integrable.of_bound
      (asepFiniteRangeMarkedSupObservableMeasurable D (asepFiniteRangeMarkedMixedTagTestSup D V F hF M hM i u)).stronglyMeasurable.aestronglyMeasurable (2*M)
      (Eventually.of_forall fun z=>asepFiniteRangeMarkedMixedTagTestBound D F M hM i u z)
    have H:=asepFiniteRangeMarkedMixedTagTransitionFirstJump D p hp V F hF M hM i u (d:ℝ) d.2 hsmall
    have hE:((if asepFiniteRangeArrowGate (i.val,none) u.1=true then (p i:ℂ)*(F (asepFiniteRangeArrowUpdate (i.val,none) u.1)-F u.1) else 0):ℂ).re=asepFiniteRangeTagGradientReal D F p i u.1:=by
      unfold asepFiniteRangeTagGradientReal
      by_cases h:asepFiniteRangeArrowGate (i.val,none) u.1=true
      · simp [h,Complex.mul_re]
      · have he:u.1 (squeezeSite i.val)=true:=by
          simpa [asepFiniteRangeArrowGate] using h
        simp [h,asepFiniteRangeArrowUpdate,he]
    change |(∫z,Complex.reCLM (asepFiniteRangeMarkedMixedTagTest D F i u z) ∂K u)-g u|≤C
    rw [Complex.reCLM.integral_comp_comm hI]
    have H':|((∫z,asepFiniteRangeMarkedMixedTagTest D F i u z ∂K u)-
      (d:ℂ)*(if asepFiniteRangeArrowGate (i.val,none) u.1=true then (p i:ℂ)*(F (asepFiniteRangeArrowUpdate (i.val,none) u.1)-F u.1) else 0)).re|≤C:=
      (Complex.abs_re_le_norm _).trans H
    dsimp [g]
    simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hE] using H'
  have H:=actualPalmKernelBoundedUniformError ν K f g hf hg B C hB hC hF' hG' he
  have hr:Measurable r:=(asepFiniteRangeMarkedJointRegularizationMeasurable D _).prodMk (asepFiniteRangeMarkedJointRegularizationMeasurable D _)
  have hr':Measure.map r μ=ν.compProd K:=by
    unfold r
    rw [asepFiniteRangeMarkedRegularizedStrictPair D ρ hρ hρ1 p hp s (s+d) (lt_add_of_pos_right _ hd)]
    have hdifference:((s+d:NNReal):ℝ)-(s:ℝ)=(d:ℝ):=by rw [NNReal.coe_add];ring
    simp only [hdifference];rfl
  have hG':Measurable (asepFiniteRangeTagGradientReal D F p i):=asepFiniteRangeTagGradientRealMeasurable D V F hF M hM p i
  have hν:Measure.map Prod.fst ν=actualPalmBernoulliMeasure ρ hρ hρ1:=asepFiniteRangeMarkedInitialStationary ρ hρ hρ1 D hD p hp s s.2
  change |(∫a,f (r a) ∂μ)-(d:ℝ)*(∫η,asepFiniteRangeTagGradientReal D F p i η ∂actualPalmBernoulliMeasure ρ hρ hρ1)|≤C
  rw [←integral_map hr.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable,hr',←hν,integral_map measurable_fst.aemeasurable hG'.stronglyMeasurable.aestronglyMeasurable,
    ←integral_const_mul]
  exact H

#print axioms asepFiniteRangeTagGradientRealMeasurable
#print axioms asepFiniteRangeTagGradientRealBound
#print axioms asepFiniteRangeMarkedMixedTagTestPairMeasurable
#print axioms asepFiniteRangeMarkedMixedTagPathFirstJump
end
end ASEPTwoPin

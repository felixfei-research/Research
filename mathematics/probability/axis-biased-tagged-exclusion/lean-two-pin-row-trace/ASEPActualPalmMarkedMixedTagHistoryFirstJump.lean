import ASEPActualPalmMarkedHistoryPairUniformError
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem actualPalmMarkedMixedTagHistoryFirstJump (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M) (i:Fin 4) (s d:NNReal) (hd:0<d)
    (hsmall:(8*(∑i:Fin 4,p i))*(d:ℝ)≤1/2)
    (B0:Set ActualPalmMarkedRealTimePath) (hB0:B0∈actualPalmMarkedPastEvents s):
    |(∫a in B0,(actualPalmMarkedMixedTagTest F i (actualPalmMarkedJointRegularization a s) (actualPalmMarkedJointRegularization a (s+d))).re
       ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)-
      (∫a in B0,(d:ℝ)*actualPalmTagGradientReal F p i (actualPalmMarkedEnvRegularization a s) ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)|≤
        (2*M)*((8*(∑i:Fin 4,p i))*(d:ℝ))^2*actualPalmMarkedTaylorTailConstant V.card:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let ν:=actualPalmMarkedInitialAt ρ hρ hρ1 p hp s s.2
  let K:=actualPalmMarkedMarkovKernel p hp d d.2
  let r:=fun a:ActualPalmMarkedRealTimePath=>(actualPalmMarkedJointRegularization a s,actualPalmMarkedJointRegularization a (s+d))
  let f:=fun z:ActualPalmMarkedState×ActualPalmMarkedState=>(actualPalmMarkedMixedTagTest F i z.1 z.2).re
  let g:=fun u:ActualPalmMarkedState=>(d:ℝ)*actualPalmTagGradientReal F p i u.1
  let B:=2*M+(d:ℝ)*(p i*(2*M))
  let C:=(2*M)*((8*(∑i:Fin 4,p i))*(d:ℝ))^2*actualPalmMarkedTaylorTailConstant V.card
  have hM0:0≤M:=(norm_nonneg _).trans (hM (fun _=>false))
  have hB:0≤B:=add_nonneg (by positivity) (mul_nonneg d.2 (mul_nonneg (hp i) (by positivity)))
  have hC:0≤C:=mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (actualPalmMarkedTaylorTailConstantNonneg _)
  haveI:IsProbabilityMeasure ν:=actualPalmMarkedInitialAtProbability ρ hρ hρ1 p hp s s.2
  have hf:Measurable f:=actualPalmMarkedMixedTagTestPairMeasurable V F hF M hM i
  have hg:Measurable g:=measurable_const.mul ((actualPalmTagGradientRealMeasurable V F hF M hM p i).comp measurable_fst)
  have hF':∀z,|f z|≤B:=fun z=>
    ((Complex.abs_re_le_norm _).trans (actualPalmMarkedMixedTagTestBound F M hM i _ _)).trans (le_add_of_nonneg_right (mul_nonneg d.2 (mul_nonneg (hp i) (by positivity))))
  have hG':∀u,|g u|≤B:=by
    intro u
    unfold g
    rw [abs_mul,abs_of_nonneg (show 0≤(d:ℝ) from d.2)]
    exact (mul_le_mul_of_nonneg_left (actualPalmTagGradientRealBound F M hM p hp i _) d.2).trans (le_add_of_nonneg_left (by positivity))
  have he:∀u,|(∫z,f (u,z) ∂K u)-g u|≤C:=by
    intro u
    haveI:IsProbabilityMeasure (K u):=inferInstance
    have hI:Integrable (actualPalmMarkedMixedTagTest F i u) (K u):=Integrable.of_bound
      (actualPalmMarkedSupObservableMeasurable (actualPalmMarkedMixedTagTestSup V F hF M hM i u)).stronglyMeasurable.aestronglyMeasurable (2*M)
      (Eventually.of_forall fun z=>actualPalmMarkedMixedTagTestBound F M hM i u z)
    have H:=actualPalmMarkedMixedTagTransitionFirstJump p hp V F hF M hM i u (d:ℝ) d.2 hsmall
    have hE:((if actualPalmArrowGate (i,none) u.1=true then (p i:ℂ)*(F (actualPalmArrowUpdate (i,none) u.1)-F u.1) else 0):ℂ).re=actualPalmTagGradientReal F p i u.1:=by
      unfold actualPalmTagGradientReal
      by_cases h:actualPalmArrowGate (i,none) u.1=true
      · simp [h,Complex.mul_re]
      · have he:u.1 (squeezeSite (actualPalmDirection (actualNearestTagKind i)))=true:=by
          simpa [actualPalmArrowGate,actualPalmTagGate] using h
        simp [h,actualPalmArrowUpdate,he]
    change |(∫z,Complex.reCLM (actualPalmMarkedMixedTagTest F i u z) ∂K u)-g u|≤C
    rw [Complex.reCLM.integral_comp_comm hI]
    have H':|((∫z,actualPalmMarkedMixedTagTest F i u z ∂K u)-
      (d:ℂ)*(if actualPalmArrowGate (i,none) u.1=true then (p i:ℂ)*(F (actualPalmArrowUpdate (i,none) u.1)-F u.1) else 0)).re|≤C:=
      (Complex.abs_re_le_norm _).trans H
    dsimp [g]
    simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hE] using H'
  exact actualPalmMarkedHistoryPairUniformError ρ hρ hρ1 p hp hpos s d hd B0 hB0 f g hf hg B C hB hC hF' hG' he

#print axioms actualPalmMarkedMixedTagHistoryFirstJump
end
end ASEPTwoPin

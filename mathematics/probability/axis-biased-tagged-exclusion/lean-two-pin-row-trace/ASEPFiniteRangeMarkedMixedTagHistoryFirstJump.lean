import ASEPFiniteRangeMarkedHistoryPairUniformError
import ASEPActualPalmMarkedMixedTagHistoryFirstJump
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepFiniteRangeMarkedMixedTagHistoryFirstJump (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M) (i:{z:Site // z∈D}) (s d:NNReal) (hd:0<d)
    (hsmall:(8*(∑i∈D,p i))*(d:ℝ)≤1/2)
    (B0:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hB0:B0∈asepFiniteRangeMarkedPastEvents D s):
    |(∫a in B0,(asepFiniteRangeMarkedMixedTagTest D F i (asepFiniteRangeMarkedJointRegularization D a s) (asepFiniteRangeMarkedJointRegularization D a (s+d))).re
       ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)-
      (∫a in B0,(d:ℝ)*asepFiniteRangeTagGradientReal D F p i (asepFiniteRangeMarkedEnvRegularization D a s) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)|≤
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
  exact asepFiniteRangeMarkedHistoryPairUniformError D ρ hρ hρ1 p hp hpos s d hd B0 hB0 f g hf hg B C hB hC hF' hG' he

#print axioms asepFiniteRangeMarkedMixedTagHistoryFirstJump
end
end ASEPTwoPin

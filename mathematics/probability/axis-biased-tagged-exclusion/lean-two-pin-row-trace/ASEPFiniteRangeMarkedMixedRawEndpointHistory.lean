import ASEPFiniteRangeMarkedMixedTagHistoryFirstJump
import ASEPActualPalmMarkedMixedRawEndpointHistory
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepFiniteRangeMarkedMixedRawEndpointHistoryFirstJump (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i) (hD:∀z∈D,z≠0)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M) (i:{z:Site // z∈D}) (s d:NNReal) (hd:0<d)
    (hsmall:(16*(∑i∈D,p i))*(d:ℝ)≤1/2)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hB:B∈asepFiniteRangeMarkedPastEvents D s):
    |(∫a in B,asepFiniteRangeMarkedRawInc D i s d a*(F (asepFiniteRangeMarkedEnvRegularization D a (s+d))-F (asepFiniteRangeMarkedEnvRegularization D a s)).re
        ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)-
      (∫a in B,(d:ℝ)*asepFiniteRangeTagGradientReal D F p i (asepFiniteRangeMarkedEnvRegularization D a s) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)|≤
      (2*M)*(actualPalmMarkedTaylorTailConstant V.card+2)*((16*(∑i∈D,p i))*(d:ℝ))^2:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let R:=asepFiniteRangeMarkedRawInc D i s d
  let C:=asepFiniteRangeMarkedCountIncIndicator D i s d
  let X:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(F (asepFiniteRangeMarkedEnvRegularization D a (s+d))-F (asepFiniteRangeMarkedEnvRegularization D a s)).re
  let U:=actualPalmSupLocalObservable V F hF M hM
  have hM0:0≤M:=(norm_nonneg _).trans (hM (fun _=>false))
  have hX:Measurable X:=Complex.continuous_re.measurable.comp
    (((actualPalmSupObservableMeasurable U).comp (asepFiniteRangeMarkedEnvRegularizationMeasurable D _)).sub
       ((actualPalmSupObservableMeasurable U).comp (asepFiniteRangeMarkedEnvRegularizationMeasurable D _)))
  have hXB:∀a,|X a|≤2*M:=fun a=>
    (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans (by linarith [hM (asepFiniteRangeMarkedEnvRegularization D a (s+d)),hM (asepFiniteRangeMarkedEnvRegularization D a s)]))
  have hIraw:Integrable R μ:=asepFiniteRangeMarkedRawIncIntegrable D ρ hρ hρ1 p hp i s d
  have hC:Integrable C μ:=asepFiniteRangeMarkedCountIncIndicatorIntegrable D μ i s d
  have hDX:Integrable (fun a=>R a*X a) μ:=by
    apply (hIraw.norm.mul_const (2*M)).mono'
    · exact hIraw.aestronglyMeasurable.mul hX.stronglyMeasurable.aestronglyMeasurable
    · exact Eventually.of_forall fun a=>by rw [norm_mul,Real.norm_eq_abs (X a)];exact mul_le_mul_of_nonneg_left (hXB a) (norm_nonneg _)
  have hCX:Integrable (fun a=>C a*X a) μ:=by
    apply (hC.norm.mul_const (2*M)).mono'
    · exact hC.aestronglyMeasurable.mul hX.stronglyMeasurable.aestronglyMeasurable
    · exact Eventually.of_forall fun a=>by rw [norm_mul,Real.norm_eq_abs (X a)];exact mul_le_mul_of_nonneg_left (hXB a) (norm_nonneg _)
  have H1:|(∫a in B,R a*X a ∂μ)-(∫a in B,C a*X a ∂μ)|≤(2*M)*(∫a,R a-C a ∂μ):=by
    rw [←integral_sub hDX.integrableOn hCX.integrableOn,←Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have hI:Integrable (fun a=>(2*M)*(R a-C a)) μ:=(hIraw.sub hC).const_mul _
    calc
      _≤∫a in B,(2*M)*(R a-C a) ∂μ:=integral_mono_ae (hDX.sub hCX).integrableOn.norm hI.integrableOn (Eventually.of_forall fun a=>by
        change ‖R a*X a-C a*X a‖≤_
        rw [←sub_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (asepFiniteRangeMarkedRawIncIndicatorLe D i s d a).2),Real.norm_eq_abs (X a)]
        exact (mul_le_mul_of_nonneg_left (hXB a) (sub_nonneg.mpr (asepFiniteRangeMarkedRawIncIndicatorLe D i s d a).2)).trans_eq (mul_comm _ _))
      _≤∫a,(2*M)*(R a-C a) ∂μ:=setIntegral_le_integral hI (Eventually.of_forall fun a=>mul_nonneg (by positivity) (sub_nonneg.mpr (asepFiniteRangeMarkedRawIncIndicatorLe D i s d a).2))
      _=_:=integral_const_mul _ _
  have H2:|(∫a in B,C a*X a ∂μ)-(∫a in B,(d:ℝ)*asepFiniteRangeTagGradientReal D F p i (asepFiniteRangeMarkedEnvRegularization D a s) ∂μ)|≤
      (2*M)*((16*(∑i∈D,p i))*(d:ℝ))^2*actualPalmMarkedTaylorTailConstant V.card:=by
    have H:=asepFiniteRangeMarkedMixedTagHistoryFirstJump D ρ hρ hρ1 p hp hpos V F hF M hM i s d hd (by nlinarith) B hB
    have he:∀a,C a*X a=(asepFiniteRangeMarkedMixedTagTest D F i (asepFiniteRangeMarkedJointRegularization D a s) (asepFiniteRangeMarkedJointRegularization D a (s+d))).re:=by
      intro a
      unfold C asepFiniteRangeMarkedCountIncIndicator asepFiniteRangeMarkedCountIncreaseTest X asepFiniteRangeMarkedMixedTagTest asepFiniteRangeMarkedJointRegularization
      dsimp only
      by_cases h:asepFiniteRangeMarkedCountRegularization D a s i<asepFiniteRangeMarkedCountRegularization D a (s+d) i <;> simp [h]
    simp_rw [he]
    have hp0:0≤∑i∈D,p i:=Finset.sum_nonneg fun i _=>hp i
    have hC:=actualPalmMarkedTaylorTailConstantNonneg V.card
    apply H.trans
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hM0 hC) (sq_nonneg (∑i∈D,p i))) (sq_nonneg (d:ℝ))]
  change |(∫a in B,R a*X a ∂μ)-_|≤_
  calc
    _≤|(∫a in B,R a*X a ∂μ)-(∫a in B,C a*X a ∂μ)|+|(∫a in B,C a*X a ∂μ)-_|:=abs_sub_le _ _ _
    _≤ (2*M)*(∫a,R a-C a ∂μ)+(2*M)*((16*(∑i∈D,p i))*(d:ℝ))^2*actualPalmMarkedTaylorTailConstant V.card:=add_le_add H1 H2
    _≤_:=by
      have H:=mul_le_mul_of_nonneg_left (asepFiniteRangeMarkedRawIncExcessMeanBound D ρ hρ hρ1 p hp hD i s d hd hsmall) (by positivity:0≤2*M)
      change (2*M)*(∫a,R a-C a ∂μ)≤_ at H
      nlinarith


#print axioms asepFiniteRangeMarkedMixedRawEndpointHistoryFirstJump
end
end ASEPTwoPin

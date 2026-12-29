import ASEPFiniteRangeMarkedCountIndicatorMean
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 300000

def asepFiniteRangeMarkedRawInc (D:Finset Site) (i:{z:Site // z∈D}) (s d:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  (asepFiniteRangeMarkedCountRegularization D a (s+d) i:ℝ)-(asepFiniteRangeMarkedCountRegularization D a s i:ℝ)

def asepFiniteRangeMarkedCountIncIndicator (D:Finset Site) (i:{z:Site // z∈D}) (s d:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  (asepFiniteRangeMarkedCountIncreaseTest D i (asepFiniteRangeMarkedCountRegularization D a s) (asepFiniteRangeMarkedCountRegularization D a (s+d))).re

theorem asepFiniteRangeMarkedRawIncIndicatorLe (D:Finset Site) (i:{z:Site // z∈D}) (s d:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    0≤asepFiniteRangeMarkedCountIncIndicator D i s d a∧asepFiniteRangeMarkedCountIncIndicator D i s d a≤asepFiniteRangeMarkedRawInc D i s d a:=by
  have H:=asepFiniteRangeMarkedCountRegularizationMono D a (show s≤s+d from le_add_of_nonneg_right (zero_le d)) i
  unfold asepFiniteRangeMarkedCountIncIndicator asepFiniteRangeMarkedRawInc asepFiniteRangeMarkedCountIncreaseTest
  split_ifs with h
  · simp only [Complex.one_re]
    constructor
    · norm_num
    · have H':asepFiniteRangeMarkedCountRegularization D a s i+1≤asepFiniteRangeMarkedCountRegularization D a (s+d) i:=h
      have H'':(asepFiniteRangeMarkedCountRegularization D a s i:ℝ)+1≤(asepFiniteRangeMarkedCountRegularization D a (s+d) i:ℝ):=by exact_mod_cast H'
      linarith
  · simp only [Complex.zero_re]
    exact ⟨le_rfl,sub_nonneg.mpr (by exact_mod_cast H)⟩

theorem asepFiniteRangeMarkedCountIncIndicatorIntegrable (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D)) [IsFiniteMeasure μ] (i:{z:Site // z∈D}) (s d:NNReal):
    Integrable (asepFiniteRangeMarkedCountIncIndicator D i s d) μ:=by
  have hm:Measurable (asepFiniteRangeMarkedCountIncIndicator D i s d):=
    (asepFiniteRangeMarkedCountIncreasePairMeasurable D i).comp ((asepFiniteRangeMarkedJointRegularizationMeasurable D s).prodMk (asepFiniteRangeMarkedJointRegularizationMeasurable D (s+d)))
  exact Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable 1 (Eventually.of_forall fun a=>
    (Complex.abs_re_le_norm _).trans (asepFiniteRangeMarkedCountIncreaseTestBound D i _ _))

theorem asepFiniteRangeMarkedRawIncIntegrable (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
     (i:{z:Site // z∈D}) (s d:NNReal):
    Integrable (asepFiniteRangeMarkedRawInc D i s d) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=
  (asepFiniteRangeMarkedCountIntegrable D ρ hρ hρ1 p hp i _).sub (asepFiniteRangeMarkedCountIntegrable D ρ hρ hρ1 p hp i _)

theorem asepFiniteRangeMarkedRawIncExcessMeanBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hD:∀z∈D,z≠0) (i:{z:Site // z∈D}) (s d:NNReal) (hd:0<d)
    (hsmall:(16*(∑i∈D,p i))*(d:ℝ)≤1/2):
    (∫a,asepFiniteRangeMarkedRawInc D i s d a-asepFiniteRangeMarkedCountIncIndicator D i s d a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)≤
      2*((16*(∑i∈D,p i))*(d:ℝ))^2:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  rw [integral_sub (asepFiniteRangeMarkedRawIncIntegrable D ρ hρ hρ1 p hp i s d) (asepFiniteRangeMarkedCountIncIndicatorIntegrable D μ i s d)]
  unfold asepFiniteRangeMarkedRawInc
  rw [asepFiniteRangeMarkedCountIncrementMean D hD ρ hρ hρ1 p hp i s d]
  have H:=asepFiniteRangeMarkedCountIncreasePathMeanError D ρ hρ hρ1 p hp hD i s d hd hsmall
  change |(∫a,asepFiniteRangeMarkedCountIncIndicator D i s d a ∂μ)-(d:ℝ)*(p i*(1-ρ))|≤_ at H
  linarith [(abs_le.mp H).1]

theorem asepFiniteRangeMarkedMixedRawEndpointFirstJump (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hD:∀z∈D,z≠0) (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M) (i:{z:Site // z∈D}) (s d:NNReal) (hd:0<d)
    (hsmall:(16*(∑i∈D,p i))*(d:ℝ)≤1/2):
    |(∫a,asepFiniteRangeMarkedRawInc D i s d a*(F (asepFiniteRangeMarkedEnvRegularization D a (s+d))-F (asepFiniteRangeMarkedEnvRegularization D a s)).re
        ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)-
      (d:ℝ)*(∫η,asepFiniteRangeTagGradientReal D F p i η ∂actualPalmBernoulliMeasure ρ hρ hρ1)|≤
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
  have hR:Integrable R μ:=asepFiniteRangeMarkedRawIncIntegrable D ρ hρ hρ1 p hp i s d
  have hC:Integrable C μ:=asepFiniteRangeMarkedCountIncIndicatorIntegrable D μ i s d
  have hDX:Integrable (fun a=>R a*X a) μ:=by
    apply (hR.norm.mul_const (2*M)).mono'
    · exact hR.aestronglyMeasurable.mul hX.stronglyMeasurable.aestronglyMeasurable
    · exact Eventually.of_forall fun a=>by rw [norm_mul,Real.norm_eq_abs (X a)];exact mul_le_mul_of_nonneg_left (hXB a) (norm_nonneg _)
  have hCX:Integrable (fun a=>C a*X a) μ:=by
    apply (hC.norm.mul_const (2*M)).mono'
    · exact hC.aestronglyMeasurable.mul hX.stronglyMeasurable.aestronglyMeasurable
    · exact Eventually.of_forall fun a=>by rw [norm_mul,Real.norm_eq_abs (X a)];exact mul_le_mul_of_nonneg_left (hXB a) (norm_nonneg _)
  have H1:|(∫a,R a*X a ∂μ)-(∫a,C a*X a ∂μ)|≤(2*M)*(∫a,R a-C a ∂μ):=by
    rw [←integral_sub hDX hCX,←Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have hI:Integrable (fun a=>(2*M)*(R a-C a)) μ:=(hR.sub hC).const_mul _
    calc
      _≤∫a,(2*M)*(R a-C a) ∂μ:=integral_mono_ae (hDX.sub hCX).norm hI (Eventually.of_forall fun a=>by
        change ‖R a*X a-C a*X a‖≤_
        rw [←sub_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (asepFiniteRangeMarkedRawIncIndicatorLe D i s d a).2),Real.norm_eq_abs (X a)]
        exact (mul_le_mul_of_nonneg_left (hXB a) (sub_nonneg.mpr (asepFiniteRangeMarkedRawIncIndicatorLe D i s d a).2)).trans_eq (mul_comm _ _))
      _=_:=integral_const_mul _ _
  have H2:|(∫a,C a*X a ∂μ)-(d:ℝ)*(∫η,asepFiniteRangeTagGradientReal D F p i η ∂actualPalmBernoulliMeasure ρ hρ hρ1)|≤
      (2*M)*((16*(∑i∈D,p i))*(d:ℝ))^2*actualPalmMarkedTaylorTailConstant V.card:=by
    have hsmall8:(8*(∑i∈D,p i))*(d:ℝ)≤1/2:=by
      have hNon:0≤(∑i∈D,p i):=Finset.sum_nonneg fun i _=>hp i
      nlinarith [mul_nonneg hNon d.2]
    have H:=asepFiniteRangeMarkedMixedTagPathFirstJump D ρ hρ hρ1 p hp hD V F hF M hM i s d hd hsmall8
    have he:∀a,C a*X a=(asepFiniteRangeMarkedMixedTagTest D F i (asepFiniteRangeMarkedJointRegularization D a s) (asepFiniteRangeMarkedJointRegularization D a (s+d))).re:=by
      intro a
      unfold C asepFiniteRangeMarkedCountIncIndicator asepFiniteRangeMarkedCountIncreaseTest X asepFiniteRangeMarkedMixedTagTest asepFiniteRangeMarkedJointRegularization
      dsimp only
      by_cases h:asepFiniteRangeMarkedCountRegularization D a s i<asepFiniteRangeMarkedCountRegularization D a (s+d) i <;> simp [h]
    simp_rw [he]
    apply H.trans
    have hS:0≤(∑i∈D,p i):=Finset.sum_nonneg fun i _=>hp i
    have h8:0≤(8*(∑i∈D,p i))*(d:ℝ):=by positivity
    have h16:(8*(∑i∈D,p i))*(d:ℝ)≤(16*(∑i∈D,p i))*(d:ℝ):=by nlinarith [mul_nonneg hS d.2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h8 h16 2) (by positivity)) (actualPalmMarkedTaylorTailConstantNonneg _)
  change |(∫a,R a*X a ∂μ)-_|≤_
  calc
    _≤|(∫a,R a*X a ∂μ)-(∫a,C a*X a ∂μ)|+|(∫a,C a*X a ∂μ)-_|:=abs_sub_le _ _ _
    _≤ (2*M)*(∫a,R a-C a ∂μ)+(2*M)*((16*(∑i∈D,p i))*(d:ℝ))^2*actualPalmMarkedTaylorTailConstant V.card:=add_le_add H1 H2
    _≤_:=by
      have H:=mul_le_mul_of_nonneg_left (asepFiniteRangeMarkedRawIncExcessMeanBound D ρ hρ hρ1 p hp hD i s d hd hsmall) (by positivity:0≤2*M)
      change (2*M)*(∫a,R a-C a ∂μ)≤_ at H
      nlinarith

#print axioms asepFiniteRangeMarkedRawIncIndicatorLe
#print axioms asepFiniteRangeMarkedCountIncIndicatorIntegrable
#print axioms asepFiniteRangeMarkedRawIncIntegrable
#print axioms asepFiniteRangeMarkedRawIncExcessMeanBound
#print axioms asepFiniteRangeMarkedMixedRawEndpointFirstJump
end
end ASEPTwoPin

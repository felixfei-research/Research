import ASEPActualPalmMarkedCountIndicatorMean
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 300000

def actualPalmMarkedRawInc (i:Fin 4) (s d:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  (actualPalmMarkedCountRegularization a (s+d) i:ℝ)-(actualPalmMarkedCountRegularization a s i:ℝ)

def actualPalmMarkedCountIncIndicator (i:Fin 4) (s d:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  (actualPalmMarkedCountIncreaseTest i (actualPalmMarkedCountRegularization a s) (actualPalmMarkedCountRegularization a (s+d))).re

theorem actualPalmMarkedRawIncIndicatorLe (i:Fin 4) (s d:NNReal) (a:ActualPalmMarkedRealTimePath):
    0≤actualPalmMarkedCountIncIndicator i s d a∧actualPalmMarkedCountIncIndicator i s d a≤actualPalmMarkedRawInc i s d a:=by
  have H:=actualPalmMarkedCountRegularizationMono a (show s≤s+d from le_add_of_nonneg_right (zero_le d)) i
  unfold actualPalmMarkedCountIncIndicator actualPalmMarkedRawInc actualPalmMarkedCountIncreaseTest
  split_ifs with h
  · simp only [Complex.one_re]
    constructor
    · norm_num
    · have H':actualPalmMarkedCountRegularization a s i+1≤actualPalmMarkedCountRegularization a (s+d) i:=h
      have H'':(actualPalmMarkedCountRegularization a s i:ℝ)+1≤(actualPalmMarkedCountRegularization a (s+d) i:ℝ):=by exact_mod_cast H'
      linarith
  · simp only [Complex.zero_re]
    exact ⟨le_rfl,sub_nonneg.mpr (by exact_mod_cast H)⟩

theorem actualPalmMarkedCountIncIndicatorIntegrable (μ:Measure ActualPalmMarkedRealTimePath) [IsFiniteMeasure μ] (i:Fin 4) (s d:NNReal):
    Integrable (actualPalmMarkedCountIncIndicator i s d) μ:=by
  have hm:Measurable (actualPalmMarkedCountIncIndicator i s d):=
    (actualPalmMarkedCountIncreasePairMeasurable i).comp ((actualPalmMarkedJointRegularizationMeasurable s).prodMk (actualPalmMarkedJointRegularizationMeasurable (s+d)))
  exact Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable 1 (Eventually.of_forall fun a=>
    (Complex.abs_re_le_norm _).trans (actualPalmMarkedCountIncreaseTestBound i _ _))

theorem actualPalmMarkedRawIncIntegrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (s d:NNReal):
    Integrable (actualPalmMarkedRawInc i s d) (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=
  (actualPalmMarkedCountIntegrable ρ hρ hρ1 p hp hpos i _).sub (actualPalmMarkedCountIntegrable ρ hρ hρ1 p hp hpos i _)

theorem actualPalmMarkedRawIncExcessMeanBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (s d:NNReal) (hd:0<d)
    (hsmall:(8*(∑i:Fin 4,p i))*(d:ℝ)≤1/2):
    (∫a,actualPalmMarkedRawInc i s d a-actualPalmMarkedCountIncIndicator i s d a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)≤
      2*((8*(∑i:Fin 4,p i))*(d:ℝ))^2:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  rw [integral_sub (actualPalmMarkedRawIncIntegrable ρ hρ hρ1 p hp hpos i s d) (actualPalmMarkedCountIncIndicatorIntegrable μ i s d)]
  unfold actualPalmMarkedRawInc
  rw [actualPalmMarkedCountIncrementMean ρ hρ hρ1 p hp hpos i s d]
  have H:=actualPalmMarkedCountIncreasePathMeanError ρ hρ hρ1 p hp hpos i s d hd hsmall
  change |(∫a,actualPalmMarkedCountIncIndicator i s d a ∂μ)-(d:ℝ)*(p i*(1-ρ))|≤_ at H
  linarith [(abs_le.mp H).1]

theorem actualPalmMarkedMixedRawEndpointFirstJump (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M) (i:Fin 4) (s d:NNReal) (hd:0<d)
    (hsmall:(8*(∑i:Fin 4,p i))*(d:ℝ)≤1/2):
    |(∫a,actualPalmMarkedRawInc i s d a*(F (actualPalmMarkedEnvRegularization a (s+d))-F (actualPalmMarkedEnvRegularization a s)).re
        ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)-
      (d:ℝ)*(∫η,actualPalmTagGradientReal F p i η ∂actualPalmBernoulliMeasure ρ hρ hρ1)|≤
      (2*M)*(actualPalmMarkedTaylorTailConstant V.card+2)*((8*(∑i:Fin 4,p i))*(d:ℝ))^2:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let D:=actualPalmMarkedRawInc i s d
  let C:=actualPalmMarkedCountIncIndicator i s d
  let X:=fun a:ActualPalmMarkedRealTimePath=>(F (actualPalmMarkedEnvRegularization a (s+d))-F (actualPalmMarkedEnvRegularization a s)).re
  let U:=actualPalmSupLocalObservable V F hF M hM
  have hM0:0≤M:=(norm_nonneg _).trans (hM (fun _=>false))
  have hX:Measurable X:=Complex.continuous_re.measurable.comp
    (((actualPalmSupObservableMeasurable U).comp (actualPalmMarkedEnvRegularizationMeasurable _)).sub
       ((actualPalmSupObservableMeasurable U).comp (actualPalmMarkedEnvRegularizationMeasurable _)))
  have hXB:∀a,|X a|≤2*M:=fun a=>
    (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans (by linarith [hM (actualPalmMarkedEnvRegularization a (s+d)),hM (actualPalmMarkedEnvRegularization a s)]))
  have hD:Integrable D μ:=actualPalmMarkedRawIncIntegrable ρ hρ hρ1 p hp hpos i s d
  have hC:Integrable C μ:=actualPalmMarkedCountIncIndicatorIntegrable μ i s d
  have hDX:Integrable (fun a=>D a*X a) μ:=by
    apply (hD.norm.mul_const (2*M)).mono'
    · exact hD.aestronglyMeasurable.mul hX.stronglyMeasurable.aestronglyMeasurable
    · exact Eventually.of_forall fun a=>by rw [norm_mul,Real.norm_eq_abs (X a)];exact mul_le_mul_of_nonneg_left (hXB a) (norm_nonneg _)
  have hCX:Integrable (fun a=>C a*X a) μ:=by
    apply (hC.norm.mul_const (2*M)).mono'
    · exact hC.aestronglyMeasurable.mul hX.stronglyMeasurable.aestronglyMeasurable
    · exact Eventually.of_forall fun a=>by rw [norm_mul,Real.norm_eq_abs (X a)];exact mul_le_mul_of_nonneg_left (hXB a) (norm_nonneg _)
  have H1:|(∫a,D a*X a ∂μ)-(∫a,C a*X a ∂μ)|≤(2*M)*(∫a,D a-C a ∂μ):=by
    rw [←integral_sub hDX hCX,←Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have hI:Integrable (fun a=>(2*M)*(D a-C a)) μ:=(hD.sub hC).const_mul _
    calc
      _≤∫a,(2*M)*(D a-C a) ∂μ:=integral_mono_ae (hDX.sub hCX).norm hI (Eventually.of_forall fun a=>by
        change ‖D a*X a-C a*X a‖≤_
        rw [←sub_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (actualPalmMarkedRawIncIndicatorLe i s d a).2),Real.norm_eq_abs (X a)]
        exact (mul_le_mul_of_nonneg_left (hXB a) (sub_nonneg.mpr (actualPalmMarkedRawIncIndicatorLe i s d a).2)).trans_eq (mul_comm _ _))
      _=_:=integral_const_mul _ _
  have H2:|(∫a,C a*X a ∂μ)-(d:ℝ)*(∫η,actualPalmTagGradientReal F p i η ∂actualPalmBernoulliMeasure ρ hρ hρ1)|≤
      (2*M)*((8*(∑i:Fin 4,p i))*(d:ℝ))^2*actualPalmMarkedTaylorTailConstant V.card:=by
    have H:=actualPalmMarkedMixedTagPathFirstJump ρ hρ hρ1 p hp hpos V F hF M hM i s d hd hsmall
    have he:∀a,C a*X a=(actualPalmMarkedMixedTagTest F i (actualPalmMarkedJointRegularization a s) (actualPalmMarkedJointRegularization a (s+d))).re:=by
      intro a
      unfold C actualPalmMarkedCountIncIndicator actualPalmMarkedCountIncreaseTest X actualPalmMarkedMixedTagTest actualPalmMarkedJointRegularization
      dsimp only
      by_cases h:actualPalmMarkedCountRegularization a s i<actualPalmMarkedCountRegularization a (s+d) i <;> simp [h]
    simp_rw [he]
    exact H
  change |(∫a,D a*X a ∂μ)-_|≤_
  calc
    _≤|(∫a,D a*X a ∂μ)-(∫a,C a*X a ∂μ)|+|(∫a,C a*X a ∂μ)-_|:=abs_sub_le _ _ _
    _≤ (2*M)*(∫a,D a-C a ∂μ)+(2*M)*((8*(∑i:Fin 4,p i))*(d:ℝ))^2*actualPalmMarkedTaylorTailConstant V.card:=add_le_add H1 H2
    _≤_:=by
      have H:=mul_le_mul_of_nonneg_left (actualPalmMarkedRawIncExcessMeanBound ρ hρ hρ1 p hp hpos i s d hd hsmall) (by positivity:0≤2*M)
      change (2*M)*(∫a,D a-C a ∂μ)≤_ at H
      nlinarith

#print axioms actualPalmMarkedRawIncIndicatorLe
#print axioms actualPalmMarkedCountIncIndicatorIntegrable
#print axioms actualPalmMarkedRawIncIntegrable
#print axioms actualPalmMarkedRawIncExcessMeanBound
#print axioms actualPalmMarkedMixedRawEndpointFirstJump
end
end ASEPTwoPin

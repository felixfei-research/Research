import ASEPFiniteRangeMarkedRawBracketProductMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeTagRateEnv (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (η:ActualPalmConfig):ℝ:=
  asepFiniteRangeMarkedRate D p i (η,fun _=>0)

theorem asepFiniteRangeTagRateEnvMeasurable (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}):Measurable (asepFiniteRangeTagRateEnv D p i):=
  (asepFiniteRangeMarkedRateMeasurable D p i).comp (measurable_id.prodMk measurable_const)

theorem asepFiniteRangeTagRateEnvStationaryMean (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}):
    (∫η,asepFiniteRangeTagRateEnv D p i η ∂actualPalmBernoulliMeasure ρ hρ hρ1)=p i*(1-ρ):=by
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  let F:=asepFiniteRangeCenteredVacancySup ρ p i
  haveI:IsProbabilityMeasure μ:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  have hI:Integrable (fun η=>F.1 η) μ:=Integrable.of_bound (actualPalmSupObservableMeasurable F).stronglyMeasurable.aestronglyMeasurable ‖F‖
    (Eventually.of_forall fun η=>lp.norm_apply_le_norm (by simp) F.1 η)
  have hE:(∫η,F.1 η ∂μ)=0:=by
    rw [actualPalmSupObservableIntegral]
    change actualPalmSupClosureL2Map ρ hρ hρ1 F ∅=0
    exact asepFiniteRangeCenteredVacancyCoeffZero ρ hρ hρ1 p i
  have H:∫η,(F.1 η).re ∂μ=0:=by
    change (∫η,Complex.reCLM (F.1 η) ∂μ)=0
    rw [Complex.reCLM.integral_comp_comm hI,hE,map_zero]
  have hR:Integrable (asepFiniteRangeTagRateEnv D p i) μ:=Integrable.of_bound (asepFiniteRangeTagRateEnvMeasurable D p i).stronglyMeasurable.aestronglyMeasurable (p i)
    (Eventually.of_forall fun η=>by
      unfold asepFiniteRangeTagRateEnv
      rw [Real.norm_eq_abs,abs_of_nonneg (asepFiniteRangeMarkedRateBounds D p hp i _).1]
      exact (asepFiniteRangeMarkedRateBounds D p hp i _).2)
  have he:∀η,(F.1 η).re=asepFiniteRangeTagRateEnv D p i η-p i*(1-ρ):=by
    intro η
    change ((asepFiniteRangeCenteredVacancySup ρ p i).1 η).re=_
    rw [asepFiniteRangeCenteredVacancySupEval ρ hρ hρ1 p i,Complex.ofReal_re];rfl
  simp_rw [he] at H
  rw [integral_sub hR (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul] at H
  exact sub_eq_zero.mp H

theorem asepFiniteRangeMarkedStationaryRateMean (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
     (i:{z:Site // z∈D}) (t:NNReal):
    (∫a,asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D a t) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=p i*(1-ρ):=by
  change (∫a,asepFiniteRangeTagRateEnv D p i (asepFiniteRangeMarkedEnvRegularization D a t) ∂_)=_
  rw [←integral_map (asepFiniteRangeMarkedEnvRegularizationMeasurable D t).aemeasurable (asepFiniteRangeTagRateEnvMeasurable D p i).stronglyMeasurable.aestronglyMeasurable,
    asepFiniteRangeMarkedEnvRegularizedStationary ρ hρ hρ1 D hD p hp t]
  exact asepFiniteRangeTagRateEnvStationaryMean D ρ hρ hρ1 p hp i

theorem asepFiniteRangeMarkedIntegratedRateMean (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
     (i:{z:Site // z∈D}) (s d:NNReal):
    (∫a,asepFiniteRangeMarkedIntegratedRate D p i s d a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=(d:ℝ)*(p i*(1-ρ)):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let f:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun v:ℝ=>asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))
  have hf:Measurable (Function.uncurry f):=asepFiniteRangeMarkedRateJointTimeMeasurable D p i s
  have hd:0≤(d:ℝ):=d.2
  haveI:IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) (d:ℝ))):=by infer_instance
  have hJ:Integrable (Function.uncurry f) (μ.prod (volume.restrict (Ioc (0:ℝ) (d:ℝ)))):=Integrable.of_bound
    hf.stronglyMeasurable.aestronglyMeasurable (p i) (Eventually.of_forall fun z=>by
      change ‖asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D z.1 (s+z.2.toNNReal))‖≤_
      rw [Real.norm_eq_abs,abs_of_nonneg (asepFiniteRangeMarkedRateBounds D p hp i _).1]
      exact (asepFiniteRangeMarkedRateBounds D p hp i _).2)
  unfold asepFiniteRangeMarkedIntegratedRate
  simp only [intervalIntegral.integral_of_le hd]
  change (∫a,∫v in Ioc (0:ℝ) (d:ℝ),f a v ∂volume ∂μ)=_
  rw [integral_integral_swap hJ]
  calc
    _=∫v in Ioc (0:ℝ) (d:ℝ),p i*(1-ρ) ∂volume:=by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro v hv
      change (∫a,asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal)) ∂μ)=_
      exact asepFiniteRangeMarkedStationaryRateMean D hD ρ hρ hρ1 p hp i _
    _=_:=by rw [←intervalIntegral.integral_of_le hd,intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem asepFiniteRangeMarkedCountIncrementMean (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
     (i:{z:Site // z∈D}) (s d:NNReal):
    (∫a,(asepFiniteRangeMarkedCountRegularization D a (s+d) i:ℝ)-(asepFiniteRangeMarkedCountRegularization D a s i:ℝ)
      ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=(d:ℝ)*(p i*(1-ρ)):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  have H:=asepFiniteRangeMarkedNaturalPastCompensation D ρ hρ hρ1 p hp i s d univ MeasurableSet.univ
  rw [Measure.restrict_univ] at H
  unfold asepFiniteRangeMarkedCompensatedIncrement at H
  have hI:Integrable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(asepFiniteRangeMarkedCountRegularization D a (s+d) i:ℝ)-(asepFiniteRangeMarkedCountRegularization D a s i:ℝ)) μ:=
    (asepFiniteRangeMarkedCountIntegrable D ρ hρ hρ1 p hp i _).sub (asepFiniteRangeMarkedCountIntegrable D ρ hρ hρ1 p hp i _)
  rw [integral_sub hI (asepFiniteRangeMarkedIntegratedRateIntegrable D μ p hp i s d)] at H
  exact (sub_eq_zero.mp H).trans (asepFiniteRangeMarkedIntegratedRateMean D hD ρ hρ hρ1 p hp i s d)

#print axioms asepFiniteRangeTagRateEnvMeasurable
#print axioms asepFiniteRangeTagRateEnvStationaryMean
#print axioms asepFiniteRangeMarkedStationaryRateMean
#print axioms asepFiniteRangeMarkedIntegratedRateMean
#print axioms asepFiniteRangeMarkedCountIncrementMean
end
end ASEPTwoPin

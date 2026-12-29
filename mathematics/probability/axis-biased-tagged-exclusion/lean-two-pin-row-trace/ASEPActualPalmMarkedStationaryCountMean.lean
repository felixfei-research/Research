import ASEPActualPalmMarkedMixedTagPathFirstJump
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmTagRateEnv (p:Fin 4→ℝ) (i:Fin 4) (η:ActualPalmConfig):ℝ:=
  actualPalmMarkedRate p i (η,fun _=>0)

theorem actualPalmTagRateEnvMeasurable (p:Fin 4→ℝ) (i:Fin 4):Measurable (actualPalmTagRateEnv p i):=
  (actualPalmMarkedRateMeasurable p i).comp (measurable_id.prodMk measurable_const)

theorem actualPalmTagRateEnvStationaryMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4):
    (∫η,actualPalmTagRateEnv p i η ∂actualPalmBernoulliMeasure ρ hρ hρ1)=p i*(1-ρ):=by
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  let F:=actualPalmCenteredVacancySup ρ p i
  haveI:IsProbabilityMeasure μ:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  have hI:Integrable (fun η=>F.1 η) μ:=Integrable.of_bound (actualPalmSupObservableMeasurable F).stronglyMeasurable.aestronglyMeasurable ‖F‖
    (Eventually.of_forall fun η=>lp.norm_apply_le_norm (by simp) F.1 η)
  have hE:(∫η,F.1 η ∂μ)=0:=by
    rw [actualPalmSupObservableIntegral]
    change actualPalmSupClosureL2Map ρ hρ hρ1 F ∅=0
    exact actualPalmCenteredVacancyCoeffZero ρ hρ hρ1 p i
  have H:∫η,(F.1 η).re ∂μ=0:=by
    change (∫η,Complex.reCLM (F.1 η) ∂μ)=0
    rw [Complex.reCLM.integral_comp_comm hI,hE,map_zero]
  have hR:Integrable (actualPalmTagRateEnv p i) μ:=Integrable.of_bound (actualPalmTagRateEnvMeasurable p i).stronglyMeasurable.aestronglyMeasurable (p i)
    (Eventually.of_forall fun η=>by
      unfold actualPalmTagRateEnv
      rw [Real.norm_eq_abs,abs_of_nonneg (actualPalmMarkedRateBounds p hp i _).1]
      exact (actualPalmMarkedRateBounds p hp i _).2)
  have he:∀η,(F.1 η).re=actualPalmTagRateEnv p i η-p i*(1-ρ):=by
    intro η
    change ((actualPalmCenteredVacancySup ρ p i).1 η).re=_
    rw [actualPalmCenteredVacancySupEval ρ hρ hρ1 p i,Complex.ofReal_re];rfl
  simp_rw [he] at H
  rw [integral_sub hR (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul] at H
  exact sub_eq_zero.mp H

theorem actualPalmMarkedStationaryRateMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (t:NNReal):
    (∫a,actualPalmMarkedRate p i (actualPalmMarkedJointRegularization a t) ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=p i*(1-ρ):=by
  change (∫a,actualPalmTagRateEnv p i (actualPalmMarkedEnvRegularization a t) ∂_)=_
  rw [←integral_map (actualPalmMarkedEnvRegularizationMeasurable t).aemeasurable (actualPalmTagRateEnvMeasurable p i).stronglyMeasurable.aestronglyMeasurable,
    actualPalmMarkedEnvRegularizedStationary ρ hρ hρ1 p hp hpos t]
  exact actualPalmTagRateEnvStationaryMean ρ hρ hρ1 p hp i

theorem actualPalmMarkedIntegratedRateMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (s d:NNReal):
    (∫a,actualPalmMarkedIntegratedRate p i s d a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=(d:ℝ)*(p i*(1-ρ)):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let f:=fun a:ActualPalmMarkedRealTimePath=>fun v:ℝ=>actualPalmMarkedRate p i (actualPalmMarkedJointRegularization a (s+v.toNNReal))
  have hf:Measurable (Function.uncurry f):=actualPalmMarkedRateJointTimeMeasurable p i s
  have hd:0≤(d:ℝ):=d.2
  haveI:IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) (d:ℝ))):=by infer_instance
  have hJ:Integrable (Function.uncurry f) (μ.prod (volume.restrict (Ioc (0:ℝ) (d:ℝ)))):=Integrable.of_bound
    hf.stronglyMeasurable.aestronglyMeasurable (p i) (Eventually.of_forall fun z=>by
      change ‖actualPalmMarkedRate p i (actualPalmMarkedJointRegularization z.1 (s+z.2.toNNReal))‖≤_
      rw [Real.norm_eq_abs,abs_of_nonneg (actualPalmMarkedRateBounds p hp i _).1]
      exact (actualPalmMarkedRateBounds p hp i _).2)
  unfold actualPalmMarkedIntegratedRate
  simp only [intervalIntegral.integral_of_le hd]
  change (∫a,∫v in Ioc (0:ℝ) (d:ℝ),f a v ∂volume ∂μ)=_
  rw [integral_integral_swap hJ]
  calc
    _=∫v in Ioc (0:ℝ) (d:ℝ),p i*(1-ρ) ∂volume:=by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro v hv
      change (∫a,actualPalmMarkedRate p i (actualPalmMarkedJointRegularization a (s+v.toNNReal)) ∂μ)=_
      exact actualPalmMarkedStationaryRateMean ρ hρ hρ1 p hp hpos i _
    _=_:=by rw [←intervalIntegral.integral_of_le hd,intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem actualPalmMarkedCountIncrementMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (s d:NNReal):
    (∫a,(actualPalmMarkedCountRegularization a (s+d) i:ℝ)-(actualPalmMarkedCountRegularization a s i:ℝ)
      ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=(d:ℝ)*(p i*(1-ρ)):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  have H:=actualPalmMarkedNaturalPastCompensation ρ hρ hρ1 p hp hpos i s d univ MeasurableSet.univ
  rw [Measure.restrict_univ] at H
  unfold actualPalmMarkedCompensatedIncrement at H
  have hI:Integrable (fun a:ActualPalmMarkedRealTimePath=>(actualPalmMarkedCountRegularization a (s+d) i:ℝ)-(actualPalmMarkedCountRegularization a s i:ℝ)) μ:=
    (actualPalmMarkedCountIntegrable ρ hρ hρ1 p hp hpos i _).sub (actualPalmMarkedCountIntegrable ρ hρ hρ1 p hp hpos i _)
  rw [integral_sub hI (actualPalmMarkedIntegratedRateIntegrable μ p hp i s d)] at H
  exact (sub_eq_zero.mp H).trans (actualPalmMarkedIntegratedRateMean ρ hρ hρ1 p hp hpos i s d)

#print axioms actualPalmTagRateEnvMeasurable
#print axioms actualPalmTagRateEnvStationaryMean
#print axioms actualPalmMarkedStationaryRateMean
#print axioms actualPalmMarkedIntegratedRateMean
#print axioms actualPalmMarkedCountIncrementMean
end
end ASEPTwoPin

import ASEPActualPalmMarkedCylinderBracketPath
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedEnvCylinderStationaryMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (t:NNReal):
    (∫a,((actualPalmMarkedEnvCylinder ρ V g).1 (actualPalmMarkedJointRegularization a t)).re ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=(g ∅).re:=by
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  haveI:IsProbabilityMeasure (actualPalmBernoulliMeasure ρ hρ hρ1):=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  have hI:Integrable (fun η=>F.1 η) (actualPalmBernoulliMeasure ρ hρ hρ1):=
    Integrable.of_bound (actualPalmSupObservableMeasurable F).stronglyMeasurable.aestronglyMeasurable ‖F‖
      (Eventually.of_forall fun η=>lp.norm_apply_le_norm (by simp) F.1 η)
  have he:∀a:ActualPalmMarkedRealTimePath,((actualPalmMarkedEnvCylinder ρ V g).1 (actualPalmMarkedJointRegularization a t)).re=
      (F.1 (actualPalmMarkedEnvRegularization a t)).re:=by
    intro a
    rw [actualPalmMarkedEnvCylinderEval]
    rfl
  simp_rw [he]
  have hm:Measurable (fun η:ActualPalmConfig=>(F.1 η).re):=Complex.continuous_re.measurable.comp (actualPalmSupObservableMeasurable F)
  rw [←integral_map (actualPalmMarkedEnvRegularizationMeasurable t).aemeasurable hm.stronglyMeasurable.aestronglyMeasurable]
  rw [actualPalmMarkedEnvRegularizedStationary ρ hρ hρ1 p hp hpos t]
  change (∫η,Complex.reCLM (F.1 η) ∂actualPalmBernoulliMeasure ρ hρ hρ1)=_
  rw [Complex.reCLM.integral_comp_comm hI,actualPalmSupObservableIntegral]
  change (actualPalmSupMean ρ hρ hρ1 F).re=_
  exact congrArg Complex.re (actualPalmSupMeanCylinder ρ hρ hρ1 V g hg)

theorem actualPalmMarkedEnvCylinderIntegratedMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (s d:NNReal):
    (∫a,actualPalmMarkedSupIntegrated (actualPalmMarkedEnvCylinder ρ V g) s d a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=(d:ℝ)*(g ∅).re:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let f:=fun (a:ActualPalmMarkedRealTimePath) (v:ℝ)=>(F.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re
  change (∫a,(∫v in 0..(d:ℝ),f a v) ∂μ)=_
  rw [←Measure.restrict_univ (μ:=μ),actualPalmMarkedBoundedTimeFubini μ univ (d:ℝ) d.2 f
    (actualPalmMarkedJointSupTimeEvalMeasurable s F) ‖F‖ (fun a v=>(Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)),Measure.restrict_univ]
  have he:∀v:ℝ,(∫a,f a v ∂μ)=(g ∅).re:=fun v=>actualPalmMarkedEnvCylinderStationaryMean ρ hρ hρ1 p hp hpos V g hg (s+v.toNNReal)
  simp_rw [he]
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

#print axioms actualPalmMarkedEnvCylinderStationaryMean
#print axioms actualPalmMarkedEnvCylinderIntegratedMean
end
end ASEPTwoPin

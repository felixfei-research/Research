import ASEPFiniteRangeMarkedCylinderBracketPath
import ASEPActualPalmMarkedCylinderStationaryMean
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedEnvCylinderStationaryMean (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (t:NNReal):
    (∫a,((asepFiniteRangeMarkedEnvCylinder D ρ V g).1 (asepFiniteRangeMarkedJointRegularization D a t)).re ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=(g ∅).re:=by
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  haveI:IsProbabilityMeasure (actualPalmBernoulliMeasure ρ hρ hρ1):=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  have hI:Integrable (fun η=>F.1 η) (actualPalmBernoulliMeasure ρ hρ hρ1):=
    Integrable.of_bound (actualPalmSupObservableMeasurable F).stronglyMeasurable.aestronglyMeasurable ‖F‖
      (Eventually.of_forall fun η=>lp.norm_apply_le_norm (by simp) F.1 η)
  have he:∀a:(ASEPFiniteRangeMarkedRealTimePath D),((asepFiniteRangeMarkedEnvCylinder D ρ V g).1 (asepFiniteRangeMarkedJointRegularization D a t)).re=
      (F.1 (asepFiniteRangeMarkedEnvRegularization D a t)).re:=by
    intro a
    rw [asepFiniteRangeMarkedEnvCylinderEval]
    rfl
  simp_rw [he]
  have hm:Measurable (fun η:ActualPalmConfig=>(F.1 η).re):=Complex.continuous_re.measurable.comp (actualPalmSupObservableMeasurable F)
  rw [←integral_map (asepFiniteRangeMarkedEnvRegularizationMeasurable D t).aemeasurable hm.stronglyMeasurable.aestronglyMeasurable]
  rw [asepFiniteRangeMarkedEnvRegularizedStationary ρ hρ hρ1 D hD p hp t]
  change (∫η,Complex.reCLM (F.1 η) ∂actualPalmBernoulliMeasure ρ hρ hρ1)=_
  rw [Complex.reCLM.integral_comp_comm hI,actualPalmSupObservableIntegral]
  change (actualPalmSupMean ρ hρ hρ1 F).re=_
  exact congrArg Complex.re (actualPalmSupMeanCylinder ρ hρ hρ1 V g hg)

theorem asepFiniteRangeMarkedEnvCylinderIntegratedMean (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (s d:NNReal):
    (∫a,asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedEnvCylinder D ρ V g) s d a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=(d:ℝ)*(g ∅).re:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let f:=fun (a:(ASEPFiniteRangeMarkedRealTimePath D)) (v:ℝ)=>(F.1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re
  change (∫a,(∫v in 0..(d:ℝ),f a v) ∂μ)=_
  rw [←Measure.restrict_univ (μ:=μ),actualPalmMarkedBoundedTimeFubini μ univ (d:ℝ) d.2 f
    (asepFiniteRangeMarkedJointSupTimeEvalMeasurable D s F) ‖F‖ (fun a v=>(Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)),Measure.restrict_univ]
  have he:∀v:ℝ,(∫a,f a v ∂μ)=(g ∅).re:=fun v=>asepFiniteRangeMarkedEnvCylinderStationaryMean D hD ρ hρ hρ1 p hp hpos V g hg (s+v.toNNReal)
  simp_rw [he]
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

#print axioms asepFiniteRangeMarkedEnvCylinderStationaryMean
#print axioms asepFiniteRangeMarkedEnvCylinderIntegratedMean
end
end ASEPTwoPin

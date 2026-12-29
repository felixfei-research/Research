import ASEPActualPalmCloudEnvAdditive
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmCloudEnvAdditiveSubAllAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f g:GlobalCloudL2):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,
      actualPalmCloudEnvAdditive ρ hρ hρ1 (f-g) t a=
      actualPalmCloudEnvAdditive ρ hρ hρ1 f t a-actualPalmCloudEnvAdditive ρ hρ hρ1 g t a:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let E:=fun a:ActualPalmMarkedRealTimePath=>fun v:ℝ=>actualPalmCloudEnvObs ρ hρ hρ1 (f-g) a v.toNNReal=
    actualPalmCloudEnvObs ρ hρ hρ1 f a v.toNNReal-actualPalmCloudEnvObs ρ hρ hρ1 g a v.toNNReal
  have hE:MeasurableSet {z:ActualPalmMarkedRealTimePath×ℝ|E z.1 z.2}:=measurableSet_eq_fun
    (actualPalmCloudEnvObsJointMeasurable ρ hρ hρ1 (f-g))
    ((actualPalmCloudEnvObsJointMeasurable ρ hρ hρ1 f).sub (actualPalmCloudEnvObsJointMeasurable ρ hρ hρ1 g))
  have H:∀ᵐv:ℝ,∀ᵐa ∂μ,E a v:=Eventually.of_forall fun v=>actualPalmCloudEnvObsSubFixedAE ρ hρ hρ1 p hp hpos f g v.toNNReal
  have H':∀ᵐa ∂μ,∀ᵐv:ℝ,E a v:=(Measure.ae_ae_comm hE).mpr H
  filter_upwards [H',actualPalmCloudEnvIntegralAllAE ρ hρ hρ1 p hp hpos f,actualPalmCloudEnvIntegralAllAE ρ hρ hρ1 p hp hpos g] with a ha hf hg
  intro t
  unfold actualPalmCloudEnvAdditive
  rw [←intervalIntegral.integral_sub (hf t) (hg t)]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ha] with v hv _
  exact hv

theorem actualPalmCloudEnvAdditiveSupAllAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (F:actualPalmCylinderSupClosure):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,
      actualPalmCloudEnvAdditive ρ hρ hρ1 (actualPalmSupClosureL2Map ρ hρ hρ1 F) t a=actualPalmEnvObsAdditive F t a:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let f:=actualPalmSupClosureL2Map ρ hρ hρ1 F
  let E:=fun a:ActualPalmMarkedRealTimePath=>fun v:ℝ=>actualPalmCloudEnvObs ρ hρ hρ1 f a v.toNNReal=
    actualPalmMarkedEnvRealObs F a v.toNNReal
  have hE:MeasurableSet {z:ActualPalmMarkedRealTimePath×ℝ|E z.1 z.2}:=measurableSet_eq_fun
    (actualPalmCloudEnvObsJointMeasurable ρ hρ hρ1 f) (actualPalmMarkedEnvRealObsJointMeasurable F)
  have H:∀ᵐv:ℝ,∀ᵐa ∂μ,E a v:=Eventually.of_forall fun v=>actualPalmCloudEnvObsSupFixedAE ρ hρ hρ1 p hp hpos F v.toNNReal
  have H':∀ᵐa ∂μ,∀ᵐv:ℝ,E a v:=(Measure.ae_ae_comm hE).mpr H
  filter_upwards [H'] with a ha
  intro t
  unfold actualPalmCloudEnvAdditive actualPalmEnvObsAdditive
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ha] with v hv _
  exact hv

theorem actualPalmCloudEnvAdditiveZeroAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,actualPalmCloudEnvAdditive ρ hρ hρ1 0 t a=0:=by
  have H:=actualPalmCloudEnvAdditiveSubAllAE ρ hρ hρ1 p hp hpos 0 0
  filter_upwards [H] with a ha
  intro t
  simpa only [sub_self] using ha t

#print axioms actualPalmCloudEnvAdditiveSubAllAE
#print axioms actualPalmCloudEnvAdditiveSupAllAE
#print axioms actualPalmCloudEnvAdditiveZeroAE
end
end ASEPTwoPin

import ASEPFiniteRangeCloudEnvAdditive
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem asepFiniteRangeCloudEnvAdditiveSubAllAE (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (f g:GlobalCloudL2):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,
      asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 (f-g) t a=
      asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 f t a-asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 g t a:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let E:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun v:ℝ=>asepFiniteRangeCloudEnvObs D ρ hρ hρ1 (f-g) a v.toNNReal=
    asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a v.toNNReal-asepFiniteRangeCloudEnvObs D ρ hρ hρ1 g a v.toNNReal
  have hE:MeasurableSet {z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ|E z.1 z.2}:=measurableSet_eq_fun
    (asepFiniteRangeCloudEnvObsJointMeasurable D ρ hρ hρ1 (f-g))
    ((asepFiniteRangeCloudEnvObsJointMeasurable D ρ hρ hρ1 f).sub (asepFiniteRangeCloudEnvObsJointMeasurable D ρ hρ hρ1 g))
  have H:∀ᵐv:ℝ,∀ᵐa ∂μ,E a v:=Eventually.of_forall fun v=>asepFiniteRangeCloudEnvObsSubFixedAE D hD ρ hρ hρ1 p hp hpos f g v.toNNReal
  have H':∀ᵐa ∂μ,∀ᵐv:ℝ,E a v:=(Measure.ae_ae_comm hE).mpr H
  filter_upwards [H',asepFiniteRangeCloudEnvIntegralAllAE D hD ρ hρ hρ1 p hp hpos f,asepFiniteRangeCloudEnvIntegralAllAE D hD ρ hρ hρ1 p hp hpos g] with a ha hf hg
  intro t
  unfold asepFiniteRangeCloudEnvAdditive
  rw [←intervalIntegral.integral_sub (hf t) (hg t)]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ha] with v hv _
  exact hv

theorem asepFiniteRangeCloudEnvAdditiveSupAllAE (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (F:actualPalmCylinderSupClosure):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,
      asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 (actualPalmSupClosureL2Map ρ hρ hρ1 F) t a=asepFiniteRangeEnvObsAdditive D F t a:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let f:=actualPalmSupClosureL2Map ρ hρ hρ1 F
  let E:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun v:ℝ=>asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a v.toNNReal=
    asepFiniteRangeMarkedEnvRealObs D F a v.toNNReal
  have hE:MeasurableSet {z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ|E z.1 z.2}:=measurableSet_eq_fun
    (asepFiniteRangeCloudEnvObsJointMeasurable D ρ hρ hρ1 f) (asepFiniteRangeMarkedEnvRealObsJointMeasurable D F)
  have H:∀ᵐv:ℝ,∀ᵐa ∂μ,E a v:=Eventually.of_forall fun v=>asepFiniteRangeCloudEnvObsSupFixedAE D hD ρ hρ hρ1 p hp hpos F v.toNNReal
  have H':∀ᵐa ∂μ,∀ᵐv:ℝ,E a v:=(Measure.ae_ae_comm hE).mpr H
  filter_upwards [H'] with a ha
  intro t
  unfold asepFiniteRangeCloudEnvAdditive asepFiniteRangeEnvObsAdditive
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ha] with v hv _
  exact hv

theorem asepFiniteRangeCloudEnvAdditiveZeroAE (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 0 t a=0:=by
  have H:=asepFiniteRangeCloudEnvAdditiveSubAllAE D hD ρ hρ hρ1 p hp hpos 0 0
  filter_upwards [H] with a ha
  intro t
  simpa only [sub_self] using ha t

#print axioms asepFiniteRangeCloudEnvAdditiveSubAllAE
#print axioms asepFiniteRangeCloudEnvAdditiveSupAllAE
#print axioms asepFiniteRangeCloudEnvAdditiveZeroAE
end
end ASEPTwoPin

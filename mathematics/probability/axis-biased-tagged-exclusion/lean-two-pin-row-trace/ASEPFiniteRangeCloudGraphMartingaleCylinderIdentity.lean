import ASEPFiniteRangeCloudGraphMartingaleLinear
import ASEPActualPalmCloudRealObservableProjection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeCloudGraphMartingaleCylinderIdentity (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    let q:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,asepFiniteRangeCylinderGeneratorLp ρ D p V g hg)
    let hq:=(asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg).2
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,
      asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos q hq t a=asepFiniteRangeMarkedEnvMartingale D ρ p V g t a:=by
  intro q hq
  apply actualPalmRightContinuousFixedAEAllAE _ _ _
    (asepFiniteRangeCloudGraphMRightContinuousAE D hD ρ hρ hρ1 p hp hpos q hq)
    (asepFiniteRangeMarkedEnvMartingaleRightContinuousAE D ρ hρ hρ1 p hp hpos V g)
  intro t
  have H:∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
    asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos q hq t a=asepFiniteRangeCloudEnvObs D ρ hρ hρ1 q.1 a t-
    asepFiniteRangeCloudEnvObs D ρ hρ hρ1 q.1 a 0-asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 q.2 t a:=
    (asepFiniteRangeCloudGraphDynkinMartingale D hD ρ hρ hρ1 p hp hpos q hq).choose_spec.2.2.2.1 t
  filter_upwards [H,asepFiniteRangeCloudCylinderDynkinFixedAE D hD ρ hρ hρ1 p hp hpos V g hg t] with a ha hb
  exact ha.trans hb.symm

theorem asepFiniteRangeCloudGraphMartingaleProjectionAE (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (q:GlobalCloudL2×GlobalCloudL2)
    (hq:q∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    let r:=actualPalmRealGraphPair q
    let hr:=asepFiniteRangeRealGraphPairClosed D hD ρ hρ hρ1 p hp hpos q hq
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,
      asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos r hr t a=asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos q hq t a:=by
  intro r hr
  apply actualPalmRightContinuousFixedAEAllAE _ _ _
    (asepFiniteRangeCloudGraphMRightContinuousAE D hD ρ hρ hρ1 p hp hpos r hr)
    (asepFiniteRangeCloudGraphMRightContinuousAE D hD ρ hρ hρ1 p hp hpos q hq)
  intro t
  filter_upwards [(asepFiniteRangeCloudGraphDynkinMartingale D hD ρ hρ hρ1 p hp hpos q hq).choose_spec.2.2.2.1 t,
    (asepFiniteRangeCloudGraphDynkinMartingale D hD ρ hρ hρ1 p hp hpos r hr).choose_spec.2.2.2.1 t] with a hq' hr'
  change asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos r hr t a=asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos q hq t a
  rw [show asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos r hr t a=_ from hr',
    show asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos q hq t a=_ from hq']
  change asepFiniteRangeCloudEnvObs D ρ hρ hρ1 (actualPalmRealLp q.1) a t-
    asepFiniteRangeCloudEnvObs D ρ hρ hρ1 (actualPalmRealLp q.1) a 0-
    asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 (actualPalmRealLp q.2) t a=_
  rw [asepFiniteRangeCloudEnvAdditiveRealProjection]
  unfold asepFiniteRangeCloudEnvObs
  simp only [actualPalmCloudBernoulliRealLpProjection]

#print axioms asepFiniteRangeCloudGraphMartingaleCylinderIdentity
#print axioms asepFiniteRangeCloudGraphMartingaleProjectionAE
end
end ASEPTwoPin

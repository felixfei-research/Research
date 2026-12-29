import ASEPActualPalmCloudGraphMartingaleLinear
import ASEPActualPalmCloudRealObservableProjection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmCloudGraphMartingaleCylinderIdentity (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    let q:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ p V g hg)
    let hq:=(actualPalmMarkedCylinderGraphVector ρ p V g hg).2
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,
      actualPalmCloudGraphM ρ hρ hρ1 p hp hpos q hq t a=actualPalmMarkedEnvMartingale ρ p V g t a:=by
  intro q hq
  apply actualPalmRightContinuousFixedAEAllAE _ _ _
    (actualPalmCloudGraphMRightContinuousAE ρ hρ hρ1 p hp hpos q hq)
    (actualPalmMarkedEnvMartingaleRightContinuousAE ρ hρ hρ1 p hp hpos V g)
  intro t
  have H:∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
    actualPalmCloudGraphM ρ hρ hρ1 p hp hpos q hq t a=actualPalmCloudEnvObs ρ hρ hρ1 q.1 a t-
    actualPalmCloudEnvObs ρ hρ hρ1 q.1 a 0-actualPalmCloudEnvAdditive ρ hρ hρ1 q.2 t a:=
    (actualPalmCloudGraphDynkinMartingale ρ hρ hρ1 p hp hpos q hq).choose_spec.2.2.2.1 t
  filter_upwards [H,actualPalmCloudCylinderDynkinFixedAE ρ hρ hρ1 p hp hpos V g hg t] with a ha hb
  exact ha.trans hb.symm

theorem actualPalmCloudGraphMartingaleProjectionAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (q:GlobalCloudL2×GlobalCloudL2)
    (hq:q∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    let r:=actualPalmRealGraphPair q
    let hr:=actualPalmRealGraphPairClosed ρ hρ hρ1 p hp hpos q hq
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,
      actualPalmCloudGraphM ρ hρ hρ1 p hp hpos r hr t a=actualPalmCloudGraphM ρ hρ hρ1 p hp hpos q hq t a:=by
  intro r hr
  apply actualPalmRightContinuousFixedAEAllAE _ _ _
    (actualPalmCloudGraphMRightContinuousAE ρ hρ hρ1 p hp hpos r hr)
    (actualPalmCloudGraphMRightContinuousAE ρ hρ hρ1 p hp hpos q hq)
  intro t
  filter_upwards [(actualPalmCloudGraphDynkinMartingale ρ hρ hρ1 p hp hpos q hq).choose_spec.2.2.2.1 t,
    (actualPalmCloudGraphDynkinMartingale ρ hρ hρ1 p hp hpos r hr).choose_spec.2.2.2.1 t] with a hq' hr'
  change actualPalmCloudGraphM ρ hρ hρ1 p hp hpos r hr t a=actualPalmCloudGraphM ρ hρ hρ1 p hp hpos q hq t a
  rw [show actualPalmCloudGraphM ρ hρ hρ1 p hp hpos r hr t a=_ from hr',
    show actualPalmCloudGraphM ρ hρ hρ1 p hp hpos q hq t a=_ from hq']
  change actualPalmCloudEnvObs ρ hρ hρ1 (actualPalmRealLp q.1) a t-
    actualPalmCloudEnvObs ρ hρ hρ1 (actualPalmRealLp q.1) a 0-
    actualPalmCloudEnvAdditive ρ hρ hρ1 (actualPalmRealLp q.2) t a=_
  rw [actualPalmCloudEnvAdditiveRealProjection]
  unfold actualPalmCloudEnvObs
  simp only [actualPalmCloudBernoulliRealLpProjection]

#print axioms actualPalmCloudGraphMartingaleCylinderIdentity
#print axioms actualPalmCloudGraphMartingaleProjectionAE
end
end ASEPTwoPin

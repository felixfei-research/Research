import ASEPActualPalmTaggedCorrectorGridGraph
import ASEPActualPalmMarkedPhysicalDisplacementIdentity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmCloudEnvAdditiveAddAllAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (f g:GlobalCloudL2):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,
      actualPalmCloudEnvAdditive ρ hρ hρ1 (f+g) t a=
      actualPalmCloudEnvAdditive ρ hρ hρ1 f t a+actualPalmCloudEnvAdditive ρ hρ hρ1 g t a:=by
  filter_upwards [actualPalmCloudEnvAdditiveSubAllAE ρ hρ hρ1 p hp hpos (f+g) g] with a ha
  rw [add_sub_cancel_right] at ha
  intro t
  linarith [ha t]

theorem actualPalmTaggedDriftCloudAdditiveIdentity (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,
      actualPalmMarkedCenteredAxisDisplacement ρ p k t a-actualPalmMarkedAxisRawMartingale p k t a=
      actualPalmCloudEnvAdditive ρ hρ hρ1 (actualPalmTaggedDriftCloud ρ p k) t a:=by
  let V:=actualPalmTaggedDriftSupport
  let g:=actualPalmTaggedDriftCoeff ρ p k
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  have hCL:actualPalmSupClosureL2Map ρ hρ hρ1 F=actualPalmTaggedDriftCloud ρ p k:=by
    rw [actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g (actualPalmTaggedDriftCoeffSupport ρ p k)]
    apply lp.ext
    funext B
    rw [actualPalmTaggedDriftCloudExact]
    rfl
  have hF:=actualPalmCloudEnvAdditiveSupAllAE ρ hρ hρ1 p hp hpos F
  rw [hCL] at hF
  filter_upwards [actualPalmMarkedCenteredAxisDisplacementRawDriftAE ρ hρ hρ1 p hp hpos k,hF] with a ha hf
  intro t
  rw [ha t,hf t]
  rw [add_sub_cancel_left]
  unfold actualPalmMarkedSupIntegrated actualPalmEnvObsAdditive
  apply intervalIntegral.integral_congr
  intro v hv
  simp only [zero_add,actualPalmMarkedEnvCylinderEval]
  rfl

theorem actualPalmTaggedProxyDisplacementIdentity (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (n:ℕ):
    let q:=actualPalmTaggedCorrectorGridPair ρ hρ hρ1 p hp hpos k n
    let hq:=actualPalmTaggedCorrectorGridPairClosed ρ hρ hρ1 p hp hpos k n
    let M:=actualPalmCloudGraphM ρ hρ hρ1 p hp hpos q hq
    let X:=actualPalmCloudGraphEndpoint ρ hρ hρ1 p hp hpos q hq
    let f:=(actualPalmCorrectorGridMass n:ℂ) • q.1
    let b:=actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos (actualPalmCorrectorGridMass n) k
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,
      actualPalmMarkedCenteredAxisDisplacement ρ p k t a-actualPalmMarkedAxisRawMartingale p k t a=
      M t a+actualPalmCloudEnvAdditive ρ hρ hρ1 b t a+
      actualPalmCloudEnvAdditive ρ hρ hρ1 f t a-X t a+
      actualPalmCloudEnvObs ρ hρ hρ1 q.1 a 0:=by
  intro q hq M X f b
  have h:=actualPalmTaggedResidualEquation ρ hρ hρ1 p hp hpos (actualPalmCorrectorGridMass n) (actualPalmCorrectorGridMassPositive n) k
  change actualPalmTaggedDriftCloud ρ p k+q.2=f+b at h
  have he:f+b-q.2=actualPalmTaggedDriftCloud ρ p k:=by rw [←h];abel
  have H:=actualPalmCloudEnvAdditiveSubAllAE ρ hρ hρ1 p hp hpos (f+b) q.2
  rw [he] at H
  filter_upwards [actualPalmTaggedDriftCloudAdditiveIdentity ρ hρ hρ1 p hp hpos k,H,
    actualPalmCloudEnvAdditiveAddAllAE ρ hρ hρ1 p hp hpos f b] with a hD hS hA
  intro t
  rw [hD t,hS t,hA t]
  unfold X actualPalmCloudGraphEndpoint M
  ring

#print axioms actualPalmCloudEnvAdditiveAddAllAE
#print axioms actualPalmTaggedDriftCloudAdditiveIdentity
#print axioms actualPalmTaggedProxyDisplacementIdentity
end
end ASEPTwoPin

import ASEPFiniteRangeCloudGraphEndpointVersion
import ASEPFiniteRangeMarkedPhysicalDisplacementIdentity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem asepFiniteRangeCloudEnvAdditiveAddAllAE (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (f g:GlobalCloudL2):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,
      asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 (f+g) t a=
      asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 f t a+asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 g t a:=by
  filter_upwards [asepFiniteRangeCloudEnvAdditiveSubAllAE D hD ρ hρ hρ1 p hp hpos (f+g) g] with a ha
  rw [add_sub_cancel_right] at ha
  intro t
  linarith [ha t]

theorem asepFiniteRangeTaggedDriftCloudAdditiveIdentity (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,
      asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k t a-asepFiniteRangeMarkedAxisRawMartingale D p k t a=
      asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 (asepFiniteRangeDriftCloud ρ D p k) t a:=by
  let V:=D.image squeezeSite
  let g:=asepFiniteRangeDriftCloud ρ D p k
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  have hCL:actualPalmSupClosureL2Map ρ hρ hρ1 F=g:=by
    rw [actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g (asepFiniteRangeDriftCloudSupport ρ D p k)]
    apply lp.ext
    funext B
    rfl
  have hF:=asepFiniteRangeCloudEnvAdditiveSupAllAE D hD ρ hρ hρ1 p hp hpos F
  rw [hCL] at hF
  filter_upwards [asepFiniteRangeMarkedCenteredAxisDisplacementRawDriftAE D ρ hρ hρ1 p hp hpos k,hF] with a ha hf
  intro t
  rw [ha t,hf t]
  rw [add_sub_cancel_left]
  unfold asepFiniteRangeMarkedSupIntegrated asepFiniteRangeEnvObsAdditive
  apply intervalIntegral.integral_congr
  intro v hv
  simp only [zero_add,asepFiniteRangeMarkedEnvCylinderEval]
  rfl

theorem asepFiniteRangeTaggedProxyDisplacementIdentity (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2) (n:ℕ)
    (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    let M:=asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos q hq
    let X:=asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos q hq
    let f:=(actualPalmCorrectorGridMass n:ℂ) • q.1
    let b:=asepFiniteRangeDriftCloud ρ D p k+q.2-f
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,
      asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k t a-asepFiniteRangeMarkedAxisRawMartingale D p k t a=
      M t a+asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 b t a+
      asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 f t a-X t a+
      asepFiniteRangeCloudEnvObs D ρ hρ hρ1 q.1 a 0:=by
  intro M X f b
  have he:f+b-q.2=asepFiniteRangeDriftCloud ρ D p k:=by unfold b;abel
  have H:=asepFiniteRangeCloudEnvAdditiveSubAllAE D hD ρ hρ hρ1 p hp hpos (f+b) q.2
  rw [he] at H
  filter_upwards [asepFiniteRangeTaggedDriftCloudAdditiveIdentity D hD ρ hρ hρ1 p hp hpos k,H,
    asepFiniteRangeCloudEnvAdditiveAddAllAE D hD ρ hρ hρ1 p hp hpos f b] with a hD hS hA
  intro t
  rw [hD t,hS t,hA t]
  unfold X asepFiniteRangeCloudGraphEndpoint M
  ring

#print axioms asepFiniteRangeCloudEnvAdditiveAddAllAE
#print axioms asepFiniteRangeTaggedDriftCloudAdditiveIdentity
#print axioms asepFiniteRangeTaggedProxyDisplacementIdentity
end
end ASEPTwoPin

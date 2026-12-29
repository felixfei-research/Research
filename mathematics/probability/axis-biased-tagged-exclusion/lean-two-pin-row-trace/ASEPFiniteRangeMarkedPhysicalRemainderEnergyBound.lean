import ASEPFiniteRangeMarkedPhysicalDisplacementRemainder
import ASEPActualPalmMarkedPhysicalRemainderEnergyBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeMarkedCylinderEndpointSquareNorm (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal):
    (∫a,(((asepFiniteRangeMarkedEnvCylinder D ρ V g).1 (asepFiniteRangeMarkedJointRegularization D a T)).re)^2
      ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=‖actualPalmCylinderLp V g hg‖^2:=by
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  have H:=asepFiniteRangeMarkedEnvRealObsSquareNorm D hD ρ hρ hρ1 p hp hpos F hReal T
  rw [actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g hg] at H
  unfold asepFiniteRangeMarkedEnvRealObs at H
  simp_rw [asepFiniteRangeMarkedEnvCylinderEval]
  exact H

theorem asepFiniteRangeMarkedPhysicalRemainderEnergyBound (D:Finset Site) (hD:∀z∈D,z≠0) (lam ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal):
    (∫a,(asepFiniteRangeMarkedPhysicalCylinderRemainder D lam ρ p k V g T a)^2
      ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)≤
      4*(lam^2*(T:ℝ)^2*‖actualPalmCylinderLp V g hg‖^2+2*‖actualPalmCylinderLp V g hg‖^2+
       (T:ℝ)^2*‖(lam:ℂ)•actualPalmCylinderLp V g hg-asepFiniteRangeCylinderGeneratorLp ρ D p V g hg-asepFiniteRangeDriftCloud ρ D p k‖^2):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let U:=asepFiniteRangeTaggedCylinderResidualSupport D V
  let d:=asepFiniteRangeTaggedCylinderResidualCoeff D lam ρ p k V g
  let G:=asepFiniteRangeMarkedEnvCylinder D ρ U d
  let f:=fun a=>lam*asepFiniteRangeMarkedSupIntegrated D F 0 T a
  let b:=fun a=>(F.1 (asepFiniteRangeMarkedJointRegularization D a 0)).re
  let c:=fun a=>(F.1 (asepFiniteRangeMarkedJointRegularization D a T)).re
  let e:=asepFiniteRangeMarkedSupIntegrated D G 0 T
  have H:=actualPalmL2FourTermSquareBound μ f b c e ((asepFiniteRangeMarkedSupIntegratedL2 D μ F 0 T).const_mul lam)
    (asepFiniteRangeMarkedCylinderEndpointL2 D μ F 0) (asepFiniteRangeMarkedCylinderEndpointL2 D μ F T) (asepFiniteRangeMarkedSupIntegratedL2 D μ G 0 T)
  have hB:=asepFiniteRangeMarkedCylinderEndpointSquareNorm D hD ρ hρ hρ1 p hp hpos V g hg hReal 0
  have hC:=asepFiniteRangeMarkedCylinderEndpointSquareNorm D hD ρ hρ hρ1 p hp hpos V g hg hReal T
  have hRes:=asepFiniteRangeMarkedSupIntegratedCylinderSquareBound D hD ρ hρ hρ1 p hp hpos U d
    (asepFiniteRangeTaggedCylinderResidualSupportExact D lam ρ p k V g hg) (asepFiniteRangeTaggedCylinderResidualRealEval D lam ρ hρ hρ1 p k V g hg hReal) T
  rw [asepFiniteRangeTaggedCylinderResidualLp D lam ρ p k V g hg] at hRes
  have hF:=asepFiniteRangeMarkedSupIntegratedCylinderSquareBound D hD ρ hρ hρ1 p hp hpos V g hg hReal T
  have hf':(∫a,(f a)^2 ∂μ)≤lam^2*(T:ℝ)^2*‖actualPalmCylinderLp V g hg‖^2:=by
    unfold f
    simp_rw [mul_pow]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hF (sq_nonneg _)).trans_eq (by ring)
  change (∫a,(asepFiniteRangeMarkedPhysicalCylinderRemainder D lam ρ p k V g T a)^2 ∂μ)≤_
  have H':(∫a,(asepFiniteRangeMarkedPhysicalCylinderRemainder D lam ρ p k V g T a)^2 ∂μ)≤
    4*((∫a,(f a)^2 ∂μ)+(∫a,(b a)^2 ∂μ)+(∫a,(c a)^2 ∂μ)+(∫a,(e a)^2 ∂μ)):=H
  apply H'.trans
  change (∫a,(b a)^2 ∂μ)=_ at hB
  change (∫a,(c a)^2 ∂μ)=_ at hC
  change (∫a,(e a)^2 ∂μ)≤_ at hRes
  rw [hB,hC]
  linarith

#print axioms asepFiniteRangeMarkedCylinderEndpointSquareNorm
#print axioms asepFiniteRangeMarkedPhysicalRemainderEnergyBound
end
end ASEPTwoPin

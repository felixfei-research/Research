import ASEPFiniteRangeCloudEnvConvergenceInMeasure
import ASEPFiniteRangeMarkedEnvironmentMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem asepFiniteRangeCloudCylinderDynkinFixedAE (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (t:NNReal):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      asepFiniteRangeMarkedEnvMartingale D ρ p V g t a=
      asepFiniteRangeCloudEnvObs D ρ hρ hρ1 (actualPalmCylinderLp V g hg) a t-
      asepFiniteRangeCloudEnvObs D ρ hρ hρ1 (actualPalmCylinderLp V g hg) a 0-
      asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 (asepFiniteRangeCylinderGeneratorLp ρ D p V g hg) t a:=by
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  let G:=asepFiniteRangeEnvGeneratorObs D ρ p V g
  have hF:actualPalmSupClosureL2Map ρ hρ hρ1 F=actualPalmCylinderLp V g hg:=actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g hg
  have hG:=asepFiniteRangeEnvGeneratorObsL2 D ρ hρ hρ1 p V g hg
  have h1:=asepFiniteRangeCloudEnvObsSupFixedAE D hD ρ hρ hρ1 p hp hpos F t
  have h0:=asepFiniteRangeCloudEnvObsSupFixedAE D hD ρ hρ hρ1 p hp hpos F 0
  have hA:=asepFiniteRangeCloudEnvAdditiveSupAllAE D hD ρ hρ hρ1 p hp hpos G
  rw [hF] at h1 h0
  change actualPalmSupClosureL2Map ρ hρ hρ1 G=asepFiniteRangeCylinderGeneratorLp ρ D p V g hg at hG
  rw [hG] at hA
  filter_upwards [h1,h0,hA,asepFiniteRangeMarkedAdaptedEnvCylinderIntegralExactAllAE D ρ hρ hρ1 p hp hpos (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)] with a h1 h0 hA hI
  unfold asepFiniteRangeMarkedEnvMartingale
  dsimp only
  rw [h1,h0,hA t,hI t]
  unfold asepFiniteRangeEnvObsAdditive asepFiniteRangeMarkedSupIntegrated
  simp only [zero_add]
  rw [asepFiniteRangeMarkedEnvCylinderEval,asepFiniteRangeMarkedEnvCylinderEval]
  change (actualCylinderEval ρ _ V g (asepFiniteRangeMarkedEnvRegularization D a t)).re-
    (actualCylinderEval ρ _ V g (asepFiniteRangeMarkedEnvRegularization D a 0)).re-
    (∫v in 0..(t:ℝ),((asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)).1 (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)).re)=_
  unfold asepFiniteRangeMarkedEnvRealObs F G asepFiniteRangeEnvGeneratorObs
  rw [actualPalmSupCylinderClosedVectorEval,actualPalmSupCylinderClosedVectorEval]
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  dsimp only
  rw [asepFiniteRangeMarkedEnvCylinderEval,actualPalmSupCylinderClosedVectorEval]
  rfl

#print axioms asepFiniteRangeCloudCylinderDynkinFixedAE
end
end ASEPTwoPin

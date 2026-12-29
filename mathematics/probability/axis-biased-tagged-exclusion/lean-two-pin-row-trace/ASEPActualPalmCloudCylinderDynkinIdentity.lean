import ASEPActualPalmCloudEnvConvergenceInMeasure
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmCloudCylinderDynkinFixedAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (t:NNReal):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      actualPalmMarkedEnvMartingale ρ p V g t a=
      actualPalmCloudEnvObs ρ hρ hρ1 (actualPalmCylinderLp V g hg) a t-
      actualPalmCloudEnvObs ρ hρ hρ1 (actualPalmCylinderLp V g hg) a 0-
      actualPalmCloudEnvAdditive ρ hρ hρ1 (actualPalmCylinderGeneratorLp ρ p V g hg) t a:=by
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  let G:=actualPalmEnvGeneratorObs ρ p V g
  have hF:actualPalmSupClosureL2Map ρ hρ hρ1 F=actualPalmCylinderLp V g hg:=actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g hg
  have hG:=actualPalmEnvGeneratorObsL2 ρ hρ hρ1 p V g hg
  have h1:=actualPalmCloudEnvObsSupFixedAE ρ hρ hρ1 p hp hpos F t
  have h0:=actualPalmCloudEnvObsSupFixedAE ρ hρ hρ1 p hp hpos F 0
  have hA:=actualPalmCloudEnvAdditiveSupAllAE ρ hρ hρ1 p hp hpos G
  rw [hF] at h1 h0
  change actualPalmSupClosureL2Map ρ hρ hρ1 G=actualPalmCylinderGeneratorLp ρ p V g hg at hG
  rw [hG] at hA
  filter_upwards [h1,h0,hA,actualPalmMarkedAdaptedEnvCylinderIntegralExactAllAE ρ hρ hρ1 p hp hpos (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)] with a h1 h0 hA hI
  unfold actualPalmMarkedEnvMartingale
  dsimp only
  rw [h1,h0,hA t,hI t]
  unfold actualPalmEnvObsAdditive actualPalmMarkedSupIntegrated
  simp only [zero_add]
  rw [actualPalmMarkedEnvCylinderEval,actualPalmMarkedEnvCylinderEval]
  change (actualCylinderEval ρ _ V g (actualPalmMarkedEnvRegularization a t)).re-
    (actualCylinderEval ρ _ V g (actualPalmMarkedEnvRegularization a 0)).re-
    (∫v in 0..(t:ℝ),((actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)).1 (actualPalmMarkedJointRegularization a v.toNNReal)).re)=_
  unfold actualPalmMarkedEnvRealObs F G actualPalmEnvGeneratorObs
  rw [actualPalmSupCylinderClosedVectorEval,actualPalmSupCylinderClosedVectorEval]
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  dsimp only
  rw [actualPalmMarkedEnvCylinderEval,actualPalmSupCylinderClosedVectorEval]
  rfl

#print axioms actualPalmCloudCylinderDynkinFixedAE
end
end ASEPTwoPin

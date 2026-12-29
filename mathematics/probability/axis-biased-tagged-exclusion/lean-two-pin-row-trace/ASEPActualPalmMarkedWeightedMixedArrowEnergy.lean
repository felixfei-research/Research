import ASEPActualPalmMarkedWeightedMixedArrowCovariance
import ASEPActualPalmMarkedWeightedCorrectedCylinderBracketMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section

theorem actualPalmMarkedWeightedMixedArrowEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let q:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hG,actualPalmCylinderGeneratorLp ρ p V g hG)
    let hq:q∈(actualPalmCylinderGraph ρ p).topologicalClosure:=
      (actualPalmCylinderGraph ρ p).le_topologicalClosure (Submodule.subset_span ⟨V,g,hG,rfl⟩)
    (∫a,actualPalmMarkedWeightedRawMartingale p k T a*actualPalmMarkedEnvMartingale ρ p V g T a ∂μ)=
      (T:ℝ)*(inner ℂ (actualPalmWeightedRawTagArrowField ρ p k) (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos q hq)).re:=by
  dsimp only
  rw [actualPalmWeightedRawTagGradientInner ρ hρ hρ1 p hp hpos k V g hG]
  unfold actualPalmMarkedWeightedRawMartingale
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [integral_finset_sum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul,actualPalmMarkedMixedMartingaleExactEnergy ρ hρ hρ1 p hp hpos i V g hG hReal T]
    ring
  · intro i _
    exact ((actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i T).integrable_mul
      (actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g T)).const_mul _

#print axioms actualPalmMarkedWeightedMixedArrowEnergy
end
end ASEPTwoPin

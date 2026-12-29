import ASEPActualPalmMarkedWeightedCorrectedDensitySameSupport
import ASEPActualPalmMarkedCorrectedDensityEnlarge
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedWeightedCorrectedDensityEnlarge (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (k:Fin 4→ℝ)
    (V W:Finset Site) (hVW:V⊆W) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (η:Site→Bool):
    actualPalmMarkedWeightedCorrectedCylinderDensity ρ p k V g η=actualPalmMarkedWeightedCorrectedCylinderDensity ρ p k W g η:=by
  unfold actualPalmMarkedWeightedCorrectedCylinderDensity
  apply Finset.sum_congr rfl
  intro i _
  rw [actualPalmMarkedBulkSquareEnlarge ρ hρ hρ1 V W hVW g hg η i]
  rw [actualCylinderEvalEnlarge _ _ V W hVW g hg,actualCylinderEvalEnlarge _ _ V W hVW g hg]

theorem actualPalmMarkedWeightedCorrectedDensityDifference (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Fin 4→ℝ) (hp:∀i,0≤p i) (k:Fin 4→ℝ) (V W:Finset Site) (g h:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0)
    (hgR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)
    (hhR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W h η).im=0)
    (η:Site→Bool) (e:ℝ) (he:0<e):
    |actualPalmMarkedWeightedCorrectedCylinderDensity ρ p k V g η-actualPalmMarkedWeightedCorrectedCylinderDensity ρ p k W h η|≤
      e*(actualPalmMarkedWeightedCorrectedCylinderDensity ρ p k V g η+actualPalmMarkedWeightedCorrectedCylinderDensity ρ p k W h η)+
      e⁻¹*actualPalmMarkedCylinderBracketDensity ρ p (V∪W) (fun B=>g B-h B) η:=by
  rw [actualPalmMarkedWeightedCorrectedDensityEnlarge ρ hρ hρ1 p k V (V∪W) Finset.subset_union_left g hg η,
    actualPalmMarkedWeightedCorrectedDensityEnlarge ρ hρ hρ1 p k W (V∪W) Finset.subset_union_right h hh η]
  apply actualPalmMarkedWeightedCorrectedDensitySameSupport ρ p hp k _ g h _ _ η e he
  · intro ζ;rw [←actualCylinderEvalEnlarge _ _ V (V∪W) Finset.subset_union_left g hg];exact hgR ζ
  · intro ζ;rw [←actualCylinderEvalEnlarge _ _ W (V∪W) Finset.subset_union_right h hh];exact hhR ζ

#print axioms actualPalmMarkedWeightedCorrectedDensityEnlarge
#print axioms actualPalmMarkedWeightedCorrectedDensityDifference
end
end ASEPTwoPin

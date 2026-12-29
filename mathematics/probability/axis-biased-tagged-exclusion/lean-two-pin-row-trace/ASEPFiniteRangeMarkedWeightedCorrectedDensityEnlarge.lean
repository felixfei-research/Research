import ASEPFiniteRangeMarkedWeightedCorrectedDensitySameSupport
import ASEPActualPalmMarkedCorrectedDensityEnlarge
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedWeightedBulkSquareEnlarge (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (V W:Finset Site) (hVW:V⊆W) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (η:Site→Bool) (i:{z:Site // z∈D}):
    (∑x∈actualPalmBulkAffectedSites V i.val,
      ‖actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g (asepFiniteRangeArrowUpdate (i.val,some x) η)-actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η‖^2)=
    (∑x∈actualPalmBulkAffectedSites W i.val,
      ‖actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W g (asepFiniteRangeArrowUpdate (i.val,some x) η)-actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W g η‖^2):=by
  have hsub:actualPalmBulkAffectedSites V i.val⊆actualPalmBulkAffectedSites W i.val:=by
    unfold actualPalmBulkAffectedSites
    exact Finset.union_subset_union (Finset.image_subset_image hVW) (Finset.map_subset_map.2 (Finset.image_subset_image hVW))
  simp_rw [←actualCylinderEvalEnlarge ρ (Real.sqrt (ρ*(1-ρ))) V W hVW g hg]
  apply Finset.sum_subset hsub
  intro x hx hnot
  rw [asepFiniteRangeArrowBulkUpdateIncrement,actualPalmBulkPhysicalIncrementOutside ρ hρ hρ1 V _ x g hg η hnot,norm_zero,zero_pow (by norm_num)]

theorem asepFiniteRangeMarkedWeightedCorrectedDensityEnlarge (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (k:{z:Site // z∈D}→ℝ)
    (V W:Finset Site) (hVW:V⊆W) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (η:Site→Bool):
    asepFiniteRangeMarkedWeightedCorrectedCylinderDensity D ρ p k V g η=asepFiniteRangeMarkedWeightedCorrectedCylinderDensity D ρ p k W g η:=by
  unfold asepFiniteRangeMarkedWeightedCorrectedCylinderDensity
  apply Finset.sum_congr rfl
  intro i _
  rw [asepFiniteRangeMarkedWeightedBulkSquareEnlarge D ρ hρ hρ1 V W hVW g hg η i]
  rw [actualCylinderEvalEnlarge _ _ V W hVW g hg,actualCylinderEvalEnlarge _ _ V W hVW g hg]

theorem asepFiniteRangeMarkedWeightedCorrectedDensityDifference (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (hp:∀i,0≤p i) (k:{z:Site // z∈D}→ℝ) (V W:Finset Site) (g h:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0)
    (hgR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)
    (hhR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W h η).im=0)
    (η:Site→Bool) (e:ℝ) (he:0<e):
    |asepFiniteRangeMarkedWeightedCorrectedCylinderDensity D ρ p k V g η-asepFiniteRangeMarkedWeightedCorrectedCylinderDensity D ρ p k W h η|≤
      e*(asepFiniteRangeMarkedWeightedCorrectedCylinderDensity D ρ p k V g η+asepFiniteRangeMarkedWeightedCorrectedCylinderDensity D ρ p k W h η)+
      e⁻¹*asepFiniteRangeMarkedCylinderBracketDensity D ρ p (V∪W) (fun B=>g B-h B) η:=by
  rw [asepFiniteRangeMarkedWeightedCorrectedDensityEnlarge D ρ hρ hρ1 p k V (V∪W) Finset.subset_union_left g hg η,
    asepFiniteRangeMarkedWeightedCorrectedDensityEnlarge D ρ hρ hρ1 p k W (V∪W) Finset.subset_union_right h hh η]
  apply asepFiniteRangeMarkedWeightedCorrectedDensitySameSupport D ρ p hp k _ g h _ _ η e he
  · intro ζ;rw [←actualCylinderEvalEnlarge _ _ V (V∪W) Finset.subset_union_left g hg];exact hgR ζ
  · intro ζ;rw [←actualCylinderEvalEnlarge _ _ W (V∪W) Finset.subset_union_right h hh];exact hhR ζ

#print axioms asepFiniteRangeMarkedWeightedBulkSquareEnlarge
#print axioms asepFiniteRangeMarkedWeightedCorrectedDensityEnlarge
#print axioms asepFiniteRangeMarkedWeightedCorrectedDensityDifference
end
end ASEPTwoPin

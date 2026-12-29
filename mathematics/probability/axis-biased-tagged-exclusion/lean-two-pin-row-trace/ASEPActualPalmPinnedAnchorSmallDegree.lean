import ASEPActualPalmPinnedAnchorFormExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPinSliceDegreeOneInvariant (a:Site) (e d:Site≃Site) (u:GlobalCloudL2)
    (hU:∀B,B.card≠1→u B=0):
    actualPinnedShiftFormCLM a e d u=0:=by
  apply lp.ext;funext B
  rw [actualPinnedShiftFormCLMCoe]
  unfold actualCloudPermutation
  have h (C:Finset Site) (hc:C.card≠0):pinSlice a u C=0:=pinSlice_card 0 u a hU C hc
  by_cases hB:B.card=0
  · have hb:B=∅:=Finset.card_eq_zero.mp hB
    simp [hb]
  · rw [h _ (by rwa [Finset.card_map]),h _ (by rwa [Finset.card_map]),sub_zero]
    rfl

theorem actualPhysicalPinnedAnchorFormDegreeOneZero (ρ:ℝ) (j:TaggedShiftKind) (u v:GlobalCloudL2)
    (hU:∀B,B.card≠1→u B=0):
    actualPhysicalPinnedAnchorForm ρ j u v=0:=by
  unfold actualPhysicalPinnedAnchorForm
  dsimp only
  rw [actualPinSliceDegreeOneInvariant _ _ _ u hU,actualPinSliceDegreeOneInvariant _ _ _ u hU]
  simp

theorem actualPhysicalPinnedAnchorFormDegreeZeroZero (ρ:ℝ) (j:TaggedShiftKind) (u v:GlobalCloudL2)
    (hU:∀B,B.card≠0→u B=0):
    actualPhysicalPinnedAnchorForm ρ j u v=0:=by
  have h (a:Site):actualPinSliceCLM a u=0:=by
    apply lp.ext;funext B
    change pinSlice a u B=0
    unfold pinSlice
    by_cases hb:a∈B
    · rw [if_pos hb]
    · rw [if_neg hb]
      exact hU _ (by rw [Finset.card_insert_of_notMem hb];omega)
  unfold actualPhysicalPinnedAnchorForm actualPinnedShiftFormCLM
  dsimp only [ContinuousLinearMap.comp_apply]
  simp [h]

#print axioms actualPhysicalPinnedAnchorFormDegreeOneZero
#print axioms actualPhysicalPinnedAnchorFormDegreeZeroZero
end
end ASEPTwoPin

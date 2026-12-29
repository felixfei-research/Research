import ASEPActualPalmMarkedTaggedKVVectorFCLTData
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmBulkDirectedEmptyTransport (ρ:ℝ) (a b:Site) (hab:a≠b) (g:Finset Site→ℂ):
    actualBulkDirectedMarkOperator ρ a b g ∅=(Real.sqrt (ρ*(1-ρ)):ℂ)*(g {b}-g {a}):=by
  unfold actualBulkDirectedMarkOperator actualBulkDirectedRateBlock actualOccupiedBlock actualVacancyBlock
  simp [actualPinCreation,pinSlice,actualCloudPermutation,Equiv.symm_swap,Equiv.swap_apply_left,Equiv.swap_apply_right,hab,hab.symm,Finset.pair_comm]
  <;> ring

theorem actualPalmTagEmptyTransport (ρ:ℝ) (j:TaggedShiftKind) (g:Finset Site→ℂ):
    actualPalmTaggedMarkOperator ρ j g ∅=(Real.sqrt (ρ*(1-ρ)):ℂ)*
      (g {squeezeSite (actualPalmDirection j)}-g {squeezeSite (-actualPalmDirection j)}):=by
  let a:=squeezeSite (actualPalmDirection j)
  let b:=squeezeSite (-actualPalmDirection j)
  let e:=actualPalmSiteEquiv j
  have hba:e.symm a=b:=(Equiv.symm_apply_eq e).2 (actualPalmSiteReverseLanding j).symm
  unfold actualPalmTaggedMarkOperator actualVacancyBlock
  simp [actualPinCreation,pinSlice,actualPalmTaggedDifferenceExact,actualCloudPermutation,hba,a,b,e]
  <;> ring
#print axioms actualPalmBulkDirectedEmptyTransport
#print axioms actualPalmTagEmptyTransport
end
end ASEPTwoPin

import ASEPActualPalmOrdinaryLowShiftSummable
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1200000

def actualOrdinaryPinDeltaCLM (a b:Site):GlobalCloudL2→L[ℂ]GlobalCloudL2:=
  actualPinSliceCLM a-actualPinSliceCLM b

def actualOrdinaryShiftDeltaCLM (p:Fin 2→ℤ):GlobalCloudL2→L[ℂ]GlobalCloudL2:=
  actualCloudPermutationCLM (jointSiteShiftEquiv p)-ContinuousLinearMap.id ℂ GlobalCloudL2

theorem actualOrdinaryShiftDeltaCLMVal (p:Fin 2→ℤ) (u:GlobalCloudL2) (B:Finset Site):
    actualOrdinaryShiftDeltaCLM p u B=actualDiagonalCloudDifference p u B:=by
  unfold actualOrdinaryShiftDeltaCLM
  rw [ContinuousLinearMap.sub_apply,lp.coeFn_sub]
  change actualCloudPermutation (jointSiteShiftEquiv p) u B-u B=_
  unfold actualDiagonalCloudDifference
  have h:=actualDiagonalCloudTranslatePermutation p u B
  rw [actualJointSiteShiftSymmNeg] at h
  exact congrArg (fun v:ℂ=>v-u B) h.symm

theorem actualOrdinaryPinDeltaPairInner (a b:Site) (p:Fin 2→ℤ) (u v:GlobalCloudL2):
    actualOrdinaryPinDeltaPair a b p u v=inner ℂ (actualOrdinaryPinDeltaCLM a b v) (actualOrdinaryShiftDeltaCLM p u):=by
  rw [actualOrdinaryPinDeltaPairExact,actualGlobalCloudInnerExact]
  unfold actualCylinderCoefficientInner actualOrdinaryPinDeltaCLM
  rw [ContinuousLinearMap.sub_apply,lp.coeFn_sub]
  apply tsum_congr;intro B
  change star (pinDifference a b v B)*actualDiagonalCloudDifference p u B=
      star (pinSlice a v B-pinSlice b v B)*actualOrdinaryShiftDeltaCLM p u B
  rw [actualOrdinaryShiftDeltaCLMVal];rfl

theorem actualOrdinaryPinDeltaPairContinuous (a b:Site) (p:Fin 2→ℤ):
    Continuous (fun q:GlobalCloudL2×GlobalCloudL2=>actualOrdinaryPinDeltaPair a b p q.1 q.2):=by
  simp_rw [actualOrdinaryPinDeltaPairInner]
  exact ((actualOrdinaryPinDeltaCLM a b).continuous.comp continuous_snd).inner
    ((actualOrdinaryShiftDeltaCLM p).continuous.comp continuous_fst)

theorem actualOrdinaryPinDeltaPlateauIdentity (a b:Site) (p:Fin 2→ℤ) (u v U V:GlobalCloudL2) (s t:ℝ):
    actualOrdinaryPinDeltaPair a b p u V-actualOrdinaryPinDeltaPair a b p U v=
      ((t:ℂ)-(s:ℂ))*actualOrdinaryPinDeltaPair a b p u v+
        actualOrdinaryPinDeltaPair a b p u (V-(t:ℂ) • v)-actualOrdinaryPinDeltaPair a b p (U-(s:ℂ) • u) v:=by
  simp only [actualOrdinaryPinDeltaPairInner,map_sub,map_smul,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  ring

#print axioms actualOrdinaryPinDeltaPairInner
#print axioms actualOrdinaryPinDeltaPairContinuous
#print axioms actualOrdinaryPinDeltaPlateauIdentity
end
end ASEPTwoPin

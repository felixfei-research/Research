import ASEPActualPalmMarkedSupExpectationFunctional
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedCountTruncSupNonneg (i:Fin 4) (m:ℕ) (u:ActualPalmMarkedState):
    0≤((actualPalmMarkedCountTruncSup i m).1 u).re:=by
  change 0≤((actualPalmMarkedCountTrunc i m u.2)).re
  simp [actualPalmMarkedCountTrunc]

theorem actualPalmMarkedCountRateSupNonneg (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4) (m:ℕ) (u:ActualPalmMarkedState):
    0≤((actualPalmMarkedCountRateSup p i m).1 u).re:=by
  rw [actualPalmMarkedCountRateSupApply]
  split_ifs <;> simp [hp]

theorem actualPalmMarkedCountTruncDynkinExpectation (μ:Measure ActualPalmMarkedState) [IsFiniteMeasure μ]
    (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4) (m:ℕ) (t:ℝ) (ht:0≤t):
    (∫v in 0..t,∫u,((actualPalmMarkedSupTime p hp v (actualPalmMarkedCountRateSup p i m)).1 u).re ∂μ)=
      (∫u,((actualPalmMarkedSupTime p hp t (actualPalmMarkedCountTruncSup i m)).1 u).re ∂μ)-
      ∫u,((actualPalmMarkedCountTruncSup i m).1 u).re ∂μ:=by
  letI : CompleteSpace ↥actualPalmMarkedSupClosure := by
    letI : IsClosed (↑actualPalmMarkedSupClosure : Set ActualPalmMarkedBoundedObservable) := Submodule.isClosed_topologicalClosure actualPalmMarkedSubmodule
    exact IsClosed.completeSpace_coe (s := (↑actualPalmMarkedSupClosure : Set ActualPalmMarkedBoundedObservable))
  let E:actualPalmMarkedSupClosure→L[ℝ]ℝ:=Complex.reCLM.comp ((actualPalmMarkedSupExpectationFunctional μ).restrictScalars ℝ)
  have hG:=actualPalmMarkedSmallSupportTimeContinuousOn p hp {squeezeSite (actualPalmDirection (actualNearestTagKind i))} (by simp) (actualPalmMarkedCountRateSup p i m) (actualPalmMarkedCountRateSupport p i m)
  have hI:IntervalIntegrable (fun v=>actualPalmMarkedSupTime p hp v (actualPalmMarkedCountRateSup p i m)) volume 0 t:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact hG.mono (fun x hx=>hx.1)
  have hE:∀F:actualPalmMarkedSupClosure,E F=∫u,(F.1 u).re ∂μ:=actualPalmMarkedSupExpectationFunctionalReal μ
  simp_rw [←hE]
  rw [E.intervalIntegral_comp_comm hI,actualPalmMarkedCountTruncDynkinSemigroup p hp i m 0 t le_rfl ht,map_sub]
  rw [actualPalmMarkedSupTimeNonneg p hp 0 le_rfl,actualPalmMarkedInfiniteSupZero,ContinuousLinearMap.one_apply]

#print axioms actualPalmMarkedCountTruncSupNonneg
#print axioms actualPalmMarkedCountRateSupNonneg
#print axioms actualPalmMarkedCountTruncDynkinExpectation
end
end ASEPTwoPin

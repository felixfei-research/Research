import ASEPActualPalmMarkedCountDynkinSemigroup
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedCountTruncDynkinPointwise (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4) (m:ℕ)
    (s t:ℝ) (hs:0≤s) (hst:s≤t) (u:ActualPalmMarkedState):
    (∫v in s..t,(actualPalmMarkedSupTime p hp v (actualPalmMarkedCountRateSup p i m)).1 u)=
      (actualPalmMarkedSupTime p hp t (actualPalmMarkedCountTruncSup i m)).1 u-
      (actualPalmMarkedSupTime p hp s (actualPalmMarkedCountTruncSup i m)).1 u:=by
  letI : CompleteSpace ↥actualPalmMarkedSupClosure := by
    letI : IsClosed (↑actualPalmMarkedSupClosure : Set ActualPalmMarkedBoundedObservable) := Submodule.isClosed_topologicalClosure actualPalmMarkedSubmodule
    exact IsClosed.completeSpace_coe (s := (↑actualPalmMarkedSupClosure : Set ActualPalmMarkedBoundedObservable))
  let E:actualPalmMarkedSupClosure→L[ℂ]ℂ:=(actualPalmMarkedBoundedEval u).comp actualPalmMarkedSupClosure.subtypeL
  have hG:=actualPalmMarkedSmallSupportTimeContinuousOn p hp {squeezeSite (actualPalmDirection (actualNearestTagKind i))} (by simp) (actualPalmMarkedCountRateSup p i m) (actualPalmMarkedCountRateSupport p i m)
  have hI:IntervalIntegrable (fun v=>actualPalmMarkedSupTime p hp v (actualPalmMarkedCountRateSup p i m)) volume s t:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact hG.mono (fun x hx=>hs.trans hx.1)
  change (∫v in s..t,E (actualPalmMarkedSupTime p hp v (actualPalmMarkedCountRateSup p i m)))= E (actualPalmMarkedSupTime p hp t (actualPalmMarkedCountTruncSup i m))-E (actualPalmMarkedSupTime p hp s (actualPalmMarkedCountTruncSup i m))
  rw [E.intervalIntegral_comp_comm hI,actualPalmMarkedCountTruncDynkinSemigroup p hp i m s t hs hst,map_sub]

#print axioms actualPalmMarkedCountTruncDynkinPointwise
end
end ASEPTwoPin

import ASEPFiniteRangeMarkedCountDynkinSemigroup
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedCountTruncDynkinPointwise (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (m:ℕ)
    (s t:ℝ) (hs:0≤s) (hst:s≤t) (u:(ASEPFiniteRangeMarkedState D)):
    (∫v in s..t,(asepFiniteRangeMarkedSupTime D p hp v (asepFiniteRangeMarkedCountRateSup D p i m)).1 u)=
      (asepFiniteRangeMarkedSupTime D p hp t (asepFiniteRangeMarkedCountTruncSup D i m)).1 u-
      (asepFiniteRangeMarkedSupTime D p hp s (asepFiniteRangeMarkedCountTruncSup D i m)).1 u:=by
  letI : CompleteSpace ↥(asepFiniteRangeMarkedSupClosure D) := by
    letI : IsClosed (↑(asepFiniteRangeMarkedSupClosure D) : Set (ASEPFiniteRangeMarkedBoundedObservable D)) := Submodule.isClosed_topologicalClosure (asepFiniteRangeMarkedSubmodule D)
    exact IsClosed.completeSpace_coe (s := (↑(asepFiniteRangeMarkedSupClosure D) : Set (ASEPFiniteRangeMarkedBoundedObservable D)))
  let E:(asepFiniteRangeMarkedSupClosure D)→L[ℂ]ℂ:=(asepFiniteRangeMarkedBoundedEval D u).comp (asepFiniteRangeMarkedSupClosure D).subtypeL
  have hG:=asepFiniteRangeMarkedSmallSupportTimeContinuousOn D p hp {squeezeSite (i.val)} (by simp) (asepFiniteRangeMarkedCountRateSup D p i m) (asepFiniteRangeMarkedCountRateSupport D p i m)
  have hI:IntervalIntegrable (fun v=>asepFiniteRangeMarkedSupTime D p hp v (asepFiniteRangeMarkedCountRateSup D p i m)) volume s t:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact hG.mono (fun x hx=>hs.trans hx.1)
  change (∫v in s..t,E (asepFiniteRangeMarkedSupTime D p hp v (asepFiniteRangeMarkedCountRateSup D p i m)))= E (asepFiniteRangeMarkedSupTime D p hp t (asepFiniteRangeMarkedCountTruncSup D i m))-E (asepFiniteRangeMarkedSupTime D p hp s (asepFiniteRangeMarkedCountTruncSup D i m))
  rw [E.intervalIntegral_comp_comm hI,asepFiniteRangeMarkedCountTruncDynkinSemigroup D p hp i m s t hs hst,map_sub]

#print axioms asepFiniteRangeMarkedCountTruncDynkinPointwise
end
end ASEPTwoPin

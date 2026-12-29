import ASEPFiniteRangeMarkedSupExpectationFunctional
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedCountTruncSupNonneg (D:Finset Site) (i:{z:Site // z∈D}) (m:ℕ) (u:(ASEPFiniteRangeMarkedState D)):
    0≤((asepFiniteRangeMarkedCountTruncSup D i m).1 u).re:=by
  change 0≤((asepFiniteRangeMarkedCountTrunc D i m u.2)).re
  simp [asepFiniteRangeMarkedCountTrunc]

theorem asepFiniteRangeMarkedCountRateSupNonneg (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (m:ℕ) (u:(ASEPFiniteRangeMarkedState D)):
    0≤((asepFiniteRangeMarkedCountRateSup D p i m).1 u).re:=by
  rw [asepFiniteRangeMarkedCountRateSupApply]
  split_ifs <;> simp [hp]

theorem asepFiniteRangeMarkedCountTruncDynkinExpectation (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedState D)) [IsFiniteMeasure μ]
    (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (m:ℕ) (t:ℝ) (ht:0≤t):
    (∫v in 0..t,∫u,((asepFiniteRangeMarkedSupTime D p hp v (asepFiniteRangeMarkedCountRateSup D p i m)).1 u).re ∂μ)=
      (∫u,((asepFiniteRangeMarkedSupTime D p hp t (asepFiniteRangeMarkedCountTruncSup D i m)).1 u).re ∂μ)-
      ∫u,((asepFiniteRangeMarkedCountTruncSup D i m).1 u).re ∂μ:=by
  letI : CompleteSpace ↥(asepFiniteRangeMarkedSupClosure D) := by
    letI : IsClosed (↑(asepFiniteRangeMarkedSupClosure D) : Set (ASEPFiniteRangeMarkedBoundedObservable D)) := Submodule.isClosed_topologicalClosure (asepFiniteRangeMarkedSubmodule D)
    exact IsClosed.completeSpace_coe (s := (↑(asepFiniteRangeMarkedSupClosure D) : Set (ASEPFiniteRangeMarkedBoundedObservable D)))
  let E:(asepFiniteRangeMarkedSupClosure D)→L[ℝ]ℝ:=Complex.reCLM.comp ((asepFiniteRangeMarkedSupExpectationFunctional D μ).restrictScalars ℝ)
  have hG:=asepFiniteRangeMarkedSmallSupportTimeContinuousOn D p hp {squeezeSite (i.val)} (by simp) (asepFiniteRangeMarkedCountRateSup D p i m) (asepFiniteRangeMarkedCountRateSupport D p i m)
  have hI:IntervalIntegrable (fun v=>asepFiniteRangeMarkedSupTime D p hp v (asepFiniteRangeMarkedCountRateSup D p i m)) volume 0 t:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact hG.mono (fun x hx=>hx.1)
  have hE:∀F:asepFiniteRangeMarkedSupClosure D,E F=∫u,(F.1 u).re ∂μ:=asepFiniteRangeMarkedSupExpectationFunctionalReal D μ
  simp_rw [←hE]
  rw [E.intervalIntegral_comp_comm hI,asepFiniteRangeMarkedCountTruncDynkinSemigroup D p hp i m 0 t le_rfl ht,map_sub]
  rw [asepFiniteRangeMarkedSupTimeNonneg D p hp 0 le_rfl,asepFiniteRangeMarkedInfiniteSupZero D,ContinuousLinearMap.one_apply]

#print axioms asepFiniteRangeMarkedCountTruncSupNonneg
#print axioms asepFiniteRangeMarkedCountRateSupNonneg
#print axioms asepFiniteRangeMarkedCountTruncDynkinExpectation
end
end ASEPTwoPin

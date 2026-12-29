import ASEPActualPalmMarkedHistoryCountExpectation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedCountRateEvent (i:Fin 4) (m:ℕ):Set ActualPalmMarkedState:=
  {u|u.2 i<m∧actualPalmArrowGate (i,none) u.1=true}

theorem actualPalmMarkedCountRateEventCylinder (i:Fin 4) (m:ℕ):
    ActualPalmMarkedCylinderSet (actualPalmMarkedCountRateEvent i m):=by
  refine ⟨actualPalmArrowGateSupport (i,none),fun η ξ c h=>?_⟩
  change (c i<m∧actualPalmArrowGate (i,none) η=true)↔(c i<m∧actualPalmArrowGate (i,none) ξ=true)
  rw [actualPalmArrowGateSupportCongr (i,none) η ξ h]

def actualPalmMarkedCountRateSup (p:Fin 4→ℝ) (i:Fin 4) (m:ℕ):actualPalmMarkedSupClosure:=
  (p i:ℂ) • actualPalmMarkedSetIndicator (actualPalmMarkedCountRateEvent i m) (actualPalmMarkedCountRateEventCylinder i m)

theorem actualPalmMarkedCountRateSupApply (p:Fin 4→ℝ) (i:Fin 4) (m:ℕ) (u:ActualPalmMarkedState):
    (actualPalmMarkedCountRateSup p i m).1 u=
      if u.2 i<m∧actualPalmArrowGate (i,none) u.1=true then (p i:ℂ) else 0:=by
  unfold actualPalmMarkedCountRateSup
  change (p i:ℂ)*(actualPalmMarkedSetIndicator _ _).1 u=_
  rw [actualPalmMarkedSetIndicatorApply]
  by_cases h:u.2 i<m∧actualPalmArrowGate (i,none) u.1=true <;> simp [actualPalmMarkedCountRateEvent,h]

theorem actualPalmMarkedCountTruncGeneratorSup (p:Fin 4→ℝ) (i:Fin 4) (m:ℕ) (u:ActualPalmMarkedState):
    actualPalmMarkedCountOnlyGenerator p (actualPalmMarkedCountTrunc i m) u=(actualPalmMarkedCountRateSup p i m).1 u:=by
  rw [actualPalmMarkedCountTruncGenerator,actualPalmMarkedCountRateSupApply]

#print axioms actualPalmMarkedCountRateEventCylinder
#print axioms actualPalmMarkedCountRateSupApply
#print axioms actualPalmMarkedCountTruncGeneratorSup
end
end ASEPTwoPin

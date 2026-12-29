import ASEPFiniteRangeMarkedCountSemigroupTaylor
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedCountRateEvent (D:Finset Site) (i:{z:Site // z∈D}) (m:ℕ):Set (ASEPFiniteRangeMarkedState D):=
  {u|u.2 i<m∧asepFiniteRangeArrowGate (i.val,none) u.1=true}

theorem asepFiniteRangeMarkedCountRateEventCylinder (D:Finset Site) (i:{z:Site // z∈D}) (m:ℕ):
    ASEPFiniteRangeMarkedCylinderSet D (asepFiniteRangeMarkedCountRateEvent D i m):=by
  refine ⟨asepFiniteRangeArrowGateSupport (i.val,none),fun η ξ c h=>?_⟩
  change (c i<m∧asepFiniteRangeArrowGate (i.val,none) η=true)↔(c i<m∧asepFiniteRangeArrowGate (i.val,none) ξ=true)
  rw [asepFiniteRangeArrowGateSupportCongr (i.val,none) η ξ h]

def asepFiniteRangeMarkedCountRateSup (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (m:ℕ):asepFiniteRangeMarkedSupClosure D:=
  (p i.val:ℂ) • asepFiniteRangeMarkedSetIndicator D (asepFiniteRangeMarkedCountRateEvent D i m) (asepFiniteRangeMarkedCountRateEventCylinder D i m)

theorem asepFiniteRangeMarkedCountRateSupApply (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (m:ℕ) (u:(ASEPFiniteRangeMarkedState D)):
    (asepFiniteRangeMarkedCountRateSup D p i m).1 u=
      if u.2 i<m∧asepFiniteRangeArrowGate (i.val,none) u.1=true then (p i.val:ℂ) else 0:=by
  unfold asepFiniteRangeMarkedCountRateSup
  change (p i.val:ℂ)*(asepFiniteRangeMarkedSetIndicator D _ _).1 u=_
  rw [asepFiniteRangeMarkedSetIndicatorApply]
  by_cases h:u.2 i<m∧asepFiniteRangeArrowGate (i.val,none) u.1=true <;> simp [asepFiniteRangeMarkedCountRateEvent,h]

theorem asepFiniteRangeMarkedCountTruncGeneratorSup (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (m:ℕ) (u:(ASEPFiniteRangeMarkedState D)):
    asepFiniteRangeMarkedCountOnlyGenerator D p (asepFiniteRangeMarkedCountTrunc D i m) u=(asepFiniteRangeMarkedCountRateSup D p i m).1 u:=by
  rw [asepFiniteRangeMarkedCountTruncGenerator,asepFiniteRangeMarkedCountRateSupApply]

#print axioms asepFiniteRangeMarkedCountRateEventCylinder
#print axioms asepFiniteRangeMarkedCountRateSupApply
#print axioms asepFiniteRangeMarkedCountTruncGeneratorSup
end
end ASEPTwoPin

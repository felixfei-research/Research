import ASEPActualPalmMarkedCountTail
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

def actualPalmMarkedSliceBounded (A:Set ActualPalmCountRegister) :
    ActualPalmBoundedObservable→L[ℂ]ActualPalmMarkedBoundedObservable:=
  (LinearMap.mkContinuous {
    toFun:=fun F=>actualPalmMarkedBoundedOf (fun u=>if u.2∈A then F u.1 else 0) ‖F‖ (fun u=>by
      change ‖if u.2∈A then F u.1 else 0‖≤‖F‖
      split_ifs
      · exact lp.norm_apply_le_norm (by simp) F u.1
      · rw [norm_zero];exact norm_nonneg _)
    map_add':=by
      intro F G;apply lp.ext;funext u
      change (if u.2∈A then F u.1+G u.1 else 0)=(if u.2∈A then F u.1 else 0)+(if u.2∈A then G u.1 else 0)
      split_ifs <;> simp
    map_smul':=by
      intro c F;apply lp.ext;funext u
      change (if u.2∈A then c*F u.1 else 0)=c*(if u.2∈A then F u.1 else 0)
      split_ifs <;> simp
  } 1 (fun F=>by
    rw [one_mul]
    apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro u
    change ‖if u.2∈A then F u.1 else 0‖≤‖F‖
    split_ifs
    · exact lp.norm_apply_le_norm (by simp) F u.1
    · simp))

theorem actualPalmMarkedSliceBoundedApply (A:Set ActualPalmCountRegister) (F:ActualPalmBoundedObservable) (u:ActualPalmMarkedState):
    actualPalmMarkedSliceBounded A F u=if u.2∈A then F u.1 else 0:=rfl

theorem actualPalmMarkedSliceBoundedCylinder (A:Set ActualPalmCountRegister) (F:ActualPalmBoundedObservable)
    (hF:F∈actualPalmCylinderSubmodule):actualPalmMarkedSliceBounded A F∈actualPalmMarkedSubmodule:=by
  obtain ⟨V,hV⟩:=hF
  refine ⟨V,fun η ξ c h=>?_⟩
  rw [actualPalmMarkedSliceBoundedApply,actualPalmMarkedSliceBoundedApply]
  change (if c∈A then F η else 0)=(if c∈A then F ξ else 0)
  rw [hV η ξ h]

theorem actualPalmMarkedSliceClosure (A:Set ActualPalmCountRegister) (F:ActualPalmBoundedObservable)
    (hF:F∈actualPalmCylinderSupClosure):actualPalmMarkedSliceBounded A F∈actualPalmMarkedSupClosure:=by
  have hc:IsClosed ((actualPalmMarkedSliceBounded A) ⁻¹' (↑actualPalmMarkedSupClosure:Set ActualPalmMarkedBoundedObservable)):=
    actualPalmMarkedSubmodule.isClosed_topologicalClosure.preimage (actualPalmMarkedSliceBounded A).continuous
  have hs:(↑actualPalmCylinderSubmodule:Set ActualPalmBoundedObservable)⊆(actualPalmMarkedSliceBounded A) ⁻¹'
      (↑actualPalmMarkedSupClosure:Set ActualPalmMarkedBoundedObservable):=
    fun G hG=>actualPalmMarkedSubmodule.le_topologicalClosure (actualPalmMarkedSliceBoundedCylinder A G hG)
  exact closure_minimal hs hc (by simpa only [actualPalmCylinderSupClosure,Submodule.topologicalClosure_coe] using hF)

def actualPalmMarkedSlice (A:Set ActualPalmCountRegister):actualPalmCylinderSupClosure→L[ℂ]actualPalmMarkedSupClosure:=
  (((actualPalmMarkedSliceBounded A).comp actualPalmCylinderSupClosure.subtypeL).codRestrict actualPalmMarkedSupClosure
    (fun F=>actualPalmMarkedSliceClosure A F F.property))

def actualPalmMarkedSliceFunctional (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (u:ActualPalmMarkedState) (A:Set ActualPalmCountRegister):actualPalmCylinderSupClosure→L[ℂ]ℂ:=
  (actualPalmMarkedBoundedEval u).comp (actualPalmMarkedSupClosure.subtypeL.comp
    ((actualPalmMarkedInfiniteSupSemigroup p hp t ht).comp (actualPalmMarkedSlice A)))

theorem actualPalmMarkedSliceFunctionalPositive (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (u:ActualPalmMarkedState) (A:Set ActualPalmCountRegister)
    (F:actualPalmCylinderSupClosure) (hF:∀η,0≤(F.1 η).re):
    0≤(actualPalmMarkedSliceFunctional p hp t ht u A F).re:=by
  change 0≤((actualPalmMarkedInfiniteSupSemigroup p hp t ht (actualPalmMarkedSlice A F)).1 u).re
  apply actualPalmMarkedInfinitePositive p hp t ht _ _ u
  intro z
  change 0≤(actualPalmMarkedSliceBounded A F.1 z).re
  rw [actualPalmMarkedSliceBoundedApply]
  split_ifs
  · exact hF _
  · simp

def actualPalmMarkedSliceMeasure (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (u:ActualPalmMarkedState) (A:Set ActualPalmCountRegister):Measure ActualPalmConfig:=
  actualPalmPositiveMeasure (actualPalmMarkedSliceFunctional p hp t ht u A)
    (actualPalmMarkedSliceFunctionalPositive p hp t ht u A)

#print axioms actualPalmMarkedSliceBounded
#print axioms actualPalmMarkedSliceBoundedCylinder
#print axioms actualPalmMarkedSliceClosure
#print axioms actualPalmMarkedSliceFunctionalPositive
#print axioms actualPalmMarkedSliceMeasure
end
end ASEPTwoPin

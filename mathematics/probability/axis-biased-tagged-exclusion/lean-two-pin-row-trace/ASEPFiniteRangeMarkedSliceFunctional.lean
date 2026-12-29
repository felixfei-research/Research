import ASEPFiniteRangeMarkedCountTail
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

def asepFiniteRangeMarkedSliceBounded (D:Finset Site) (A:Set (ASEPFiniteRangeCountRegister D)) :
    ActualPalmBoundedObservable→L[ℂ]ASEPFiniteRangeMarkedBoundedObservable D:=
  (LinearMap.mkContinuous {
    toFun:=fun F=>asepFiniteRangeMarkedBoundedOf D (fun u=>if u.2∈A then F u.1 else 0) ‖F‖ (fun u=>by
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

theorem asepFiniteRangeMarkedSliceBoundedApply (D:Finset Site) (A:Set (ASEPFiniteRangeCountRegister D)) (F:ActualPalmBoundedObservable) (u:ASEPFiniteRangeMarkedState D):
    asepFiniteRangeMarkedSliceBounded D A F u=if u.2∈A then F u.1 else 0:=rfl

theorem asepFiniteRangeMarkedSliceBoundedCylinder (D:Finset Site) (A:Set (ASEPFiniteRangeCountRegister D)) (F:ActualPalmBoundedObservable)
    (hF:F∈actualPalmCylinderSubmodule):asepFiniteRangeMarkedSliceBounded D A F∈(asepFiniteRangeMarkedSubmodule D):=by
  obtain ⟨V,hV⟩:=hF
  refine ⟨V,fun η ξ c h=>?_⟩
  rw [asepFiniteRangeMarkedSliceBoundedApply,asepFiniteRangeMarkedSliceBoundedApply]
  change (if c∈A then F η else 0)=(if c∈A then F ξ else 0)
  rw [hV η ξ h]

theorem asepFiniteRangeMarkedSliceClosure (D:Finset Site) (A:Set (ASEPFiniteRangeCountRegister D)) (F:ActualPalmBoundedObservable)
    (hF:F∈actualPalmCylinderSupClosure):asepFiniteRangeMarkedSliceBounded D A F∈(asepFiniteRangeMarkedSupClosure D):=by
  have hc:IsClosed ((asepFiniteRangeMarkedSliceBounded D A) ⁻¹' (↑(asepFiniteRangeMarkedSupClosure D):Set (ASEPFiniteRangeMarkedBoundedObservable D))):=
    (asepFiniteRangeMarkedSubmodule D).isClosed_topologicalClosure.preimage (asepFiniteRangeMarkedSliceBounded D A).continuous
  have hs:(↑actualPalmCylinderSubmodule:Set ActualPalmBoundedObservable)⊆(asepFiniteRangeMarkedSliceBounded D A) ⁻¹'
      (↑(asepFiniteRangeMarkedSupClosure D):Set (ASEPFiniteRangeMarkedBoundedObservable D)):=
    fun G hG=>(asepFiniteRangeMarkedSubmodule D).le_topologicalClosure (asepFiniteRangeMarkedSliceBoundedCylinder D A G hG)
  exact closure_minimal hs hc (by simpa only [actualPalmCylinderSupClosure,Submodule.topologicalClosure_coe] using hF)

def asepFiniteRangeMarkedSlice (D:Finset Site) (A:Set (ASEPFiniteRangeCountRegister D)):actualPalmCylinderSupClosure→L[ℂ](asepFiniteRangeMarkedSupClosure D):=
  (((asepFiniteRangeMarkedSliceBounded D A).comp actualPalmCylinderSupClosure.subtypeL).codRestrict (asepFiniteRangeMarkedSupClosure D)
    (fun F=>asepFiniteRangeMarkedSliceClosure D A F F.property))

def asepFiniteRangeMarkedSliceFunctional (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (u:ASEPFiniteRangeMarkedState D) (A:Set (ASEPFiniteRangeCountRegister D)):actualPalmCylinderSupClosure→L[ℂ]ℂ:=
  (asepFiniteRangeMarkedBoundedEval D u).comp ((asepFiniteRangeMarkedSupClosure D).subtypeL.comp
    ((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht).comp (asepFiniteRangeMarkedSlice D A)))

theorem asepFiniteRangeMarkedSliceFunctionalPositive (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (u:ASEPFiniteRangeMarkedState D) (A:Set (ASEPFiniteRangeCountRegister D))
    (F:actualPalmCylinderSupClosure) (hF:∀η,0≤(F.1 η).re):
    0≤(asepFiniteRangeMarkedSliceFunctional D p hp t ht u A F).re:=by
  change 0≤((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (asepFiniteRangeMarkedSlice D A F)).1 u).re
  apply asepFiniteRangeMarkedInfinitePositive D p hp t ht _ _ u
  intro z
  change 0≤(asepFiniteRangeMarkedSliceBounded D A F.1 z).re
  rw [asepFiniteRangeMarkedSliceBoundedApply]
  split_ifs
  · exact hF _
  · simp

def asepFiniteRangeMarkedSliceMeasure (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (u:ASEPFiniteRangeMarkedState D) (A:Set (ASEPFiniteRangeCountRegister D)):Measure ActualPalmConfig:=
  actualPalmPositiveMeasure (asepFiniteRangeMarkedSliceFunctional D p hp t ht u A)
    (asepFiniteRangeMarkedSliceFunctionalPositive D p hp t ht u A)

#print axioms asepFiniteRangeMarkedSliceBounded
#print axioms asepFiniteRangeMarkedSliceBoundedCylinder
#print axioms asepFiniteRangeMarkedSliceClosure
#print axioms asepFiniteRangeMarkedSliceFunctionalPositive
#print axioms asepFiniteRangeMarkedSliceMeasure
end
end ASEPTwoPin

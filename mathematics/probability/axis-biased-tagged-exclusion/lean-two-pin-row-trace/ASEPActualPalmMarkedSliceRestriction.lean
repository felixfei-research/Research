import ASEPActualPalmMarkedSupMeasurable
import ASEPActualPalmMarkedSliceFunctional
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

def actualPalmMarkedRestrictBounded (c:ActualPalmCountRegister):
    ActualPalmMarkedBoundedObservable→L[ℂ]ActualPalmBoundedObservable:=
  (LinearMap.mkContinuous {
    toFun:=fun F=>actualPalmBoundedOf (fun η=>F (η,c)) ‖F‖ (fun η=>lp.norm_apply_le_norm (by simp) F _)
    map_add':=by intro F G;apply lp.ext;funext η;rfl
    map_smul':=by intro d F;apply lp.ext;funext η;rfl
  } 1 (fun F=>by rw [one_mul];exact lp.norm_le_of_forall_le (norm_nonneg _) (fun η=>lp.norm_apply_le_norm (by simp) F _)))

theorem actualPalmMarkedRestrictBoundedApply (c:ActualPalmCountRegister) (F:ActualPalmMarkedBoundedObservable) (η:ActualPalmConfig):
    actualPalmMarkedRestrictBounded c F η=F (η,c):=rfl

theorem actualPalmMarkedRestrictCylinder (c:ActualPalmCountRegister) (F:ActualPalmMarkedBoundedObservable)
    (hF:F∈actualPalmMarkedSubmodule):actualPalmMarkedRestrictBounded c F∈actualPalmCylinderSubmodule:=by
  obtain ⟨V,hV⟩:=hF
  exact ⟨V,fun η ξ h=>hV η ξ c h⟩

theorem actualPalmMarkedRestrictClosure (c:ActualPalmCountRegister) (F:ActualPalmMarkedBoundedObservable)
    (hF:F∈actualPalmMarkedSupClosure):actualPalmMarkedRestrictBounded c F∈actualPalmCylinderSupClosure:=by
  have hc:IsClosed ((actualPalmMarkedRestrictBounded c) ⁻¹' (↑actualPalmCylinderSupClosure:Set ActualPalmBoundedObservable)):=
    actualPalmCylinderSubmodule.isClosed_topologicalClosure.preimage (actualPalmMarkedRestrictBounded c).continuous
  have hs:(↑actualPalmMarkedSubmodule:Set ActualPalmMarkedBoundedObservable)⊆(actualPalmMarkedRestrictBounded c) ⁻¹'
      (↑actualPalmCylinderSupClosure:Set ActualPalmBoundedObservable):=
    fun G hG=>actualPalmCylinderSubmodule.le_topologicalClosure (actualPalmMarkedRestrictCylinder c G hG)
  exact closure_minimal hs hc (by simpa only [actualPalmMarkedSupClosure,Submodule.topologicalClosure_coe] using hF)

def actualPalmMarkedRestrict (c:ActualPalmCountRegister):actualPalmMarkedSupClosure→L[ℂ]actualPalmCylinderSupClosure:=
  (((actualPalmMarkedRestrictBounded c).comp actualPalmMarkedSupClosure.subtypeL).codRestrict actualPalmCylinderSupClosure
    (fun F=>actualPalmMarkedRestrictClosure c F F.property))

theorem actualPalmMarkedRestrictApply (c:ActualPalmCountRegister) (F:actualPalmMarkedSupClosure) (η:ActualPalmConfig):
    (actualPalmMarkedRestrict c F).1 η=F.1 (η,c):=rfl

def actualPalmMarkedTruncate (C:Finset ActualPalmCountRegister) (F:actualPalmMarkedSupClosure):actualPalmMarkedSupClosure:=
  ∑c∈C,actualPalmMarkedSlice {c} (actualPalmMarkedRestrict c F)

theorem actualPalmMarkedTruncateApply (C:Finset ActualPalmCountRegister) (F:actualPalmMarkedSupClosure) (u:ActualPalmMarkedState):
    (actualPalmMarkedTruncate C F).1 u=if u.2∈C then F.1 u else 0:=by
  unfold actualPalmMarkedTruncate
  rw [Submodule.coe_sum,lp.coeFn_sum,Finset.sum_apply]
  have H:∀c, (actualPalmMarkedSlice {c} (actualPalmMarkedRestrict c F)).1 u=if u.2=c then F.1 u else 0:=by
    intro c
    change actualPalmMarkedSliceBounded {c} (actualPalmMarkedRestrictBounded c F.1) u=_
    rw [actualPalmMarkedSliceBoundedApply,actualPalmMarkedRestrictBoundedApply]
    rcases u with ⟨η,d⟩
    by_cases h:d=c
    · subst c
      simp
    · simp [h]
  simp_rw [H]
  rw [Finset.sum_ite_eq]

#print axioms actualPalmMarkedRestrictBounded
#print axioms actualPalmMarkedRestrictCylinder
#print axioms actualPalmMarkedRestrictClosure
#print axioms actualPalmMarkedRestrictApply
#print axioms actualPalmMarkedTruncateApply
end
end ASEPTwoPin

import ASEPFiniteRangeMarkedSupMeasurable
import ASEPFiniteRangeMarkedSliceFunctional
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

def asepFiniteRangeMarkedRestrictBounded (D:Finset Site) (c:ASEPFiniteRangeCountRegister D):
    ASEPFiniteRangeMarkedBoundedObservable D→L[ℂ]ActualPalmBoundedObservable:=
  (LinearMap.mkContinuous {
    toFun:=fun F=>actualPalmBoundedOf (fun η=>F (η,c)) ‖F‖ (fun η=>lp.norm_apply_le_norm (by simp) F _)
    map_add':=by intro F G;apply lp.ext;funext η;rfl
    map_smul':=by intro d F;apply lp.ext;funext η;rfl
  } 1 (fun F=>by rw [one_mul];exact lp.norm_le_of_forall_le (norm_nonneg _) (fun η=>lp.norm_apply_le_norm (by simp) F _)))

theorem asepFiniteRangeMarkedRestrictBoundedApply (D:Finset Site) (c:ASEPFiniteRangeCountRegister D) (F:ASEPFiniteRangeMarkedBoundedObservable D) (η:ActualPalmConfig):
    asepFiniteRangeMarkedRestrictBounded D c F η=F (η,c):=rfl

theorem asepFiniteRangeMarkedRestrictCylinder (D:Finset Site) (c:ASEPFiniteRangeCountRegister D) (F:ASEPFiniteRangeMarkedBoundedObservable D)
    (hF:F∈(asepFiniteRangeMarkedSubmodule D)):asepFiniteRangeMarkedRestrictBounded D c F∈actualPalmCylinderSubmodule:=by
  obtain ⟨V,hV⟩:=hF
  exact ⟨V,fun η ξ h=>hV η ξ c h⟩

theorem asepFiniteRangeMarkedRestrictClosure (D:Finset Site) (c:ASEPFiniteRangeCountRegister D) (F:ASEPFiniteRangeMarkedBoundedObservable D)
    (hF:F∈(asepFiniteRangeMarkedSupClosure D)):asepFiniteRangeMarkedRestrictBounded D c F∈actualPalmCylinderSupClosure:=by
  have hc:IsClosed ((asepFiniteRangeMarkedRestrictBounded D c) ⁻¹' (↑actualPalmCylinderSupClosure:Set ActualPalmBoundedObservable)):=
    actualPalmCylinderSubmodule.isClosed_topologicalClosure.preimage (asepFiniteRangeMarkedRestrictBounded D c).continuous
  have hs:(↑(asepFiniteRangeMarkedSubmodule D):Set (ASEPFiniteRangeMarkedBoundedObservable D))⊆(asepFiniteRangeMarkedRestrictBounded D c) ⁻¹'
      (↑actualPalmCylinderSupClosure:Set ActualPalmBoundedObservable):=
    fun G hG=>actualPalmCylinderSubmodule.le_topologicalClosure (asepFiniteRangeMarkedRestrictCylinder D c G hG)
  exact closure_minimal hs hc (by simpa only [asepFiniteRangeMarkedSupClosure,Submodule.topologicalClosure_coe] using hF)

def asepFiniteRangeMarkedRestrict (D:Finset Site) (c:ASEPFiniteRangeCountRegister D):(asepFiniteRangeMarkedSupClosure D)→L[ℂ]actualPalmCylinderSupClosure:=
  (((asepFiniteRangeMarkedRestrictBounded D c).comp (asepFiniteRangeMarkedSupClosure D).subtypeL).codRestrict actualPalmCylinderSupClosure
    (fun F=>asepFiniteRangeMarkedRestrictClosure D c F F.property))

theorem asepFiniteRangeMarkedRestrictApply (D:Finset Site) (c:ASEPFiniteRangeCountRegister D) (F:(asepFiniteRangeMarkedSupClosure D)) (η:ActualPalmConfig):
    (asepFiniteRangeMarkedRestrict D c F).1 η=F.1 (η,c):=rfl

def asepFiniteRangeMarkedTruncate (D:Finset Site) (C:Finset (ASEPFiniteRangeCountRegister D)) (F:(asepFiniteRangeMarkedSupClosure D)):(asepFiniteRangeMarkedSupClosure D):=
  ∑c∈C,asepFiniteRangeMarkedSlice D {c} (asepFiniteRangeMarkedRestrict D c F)

theorem asepFiniteRangeMarkedTruncateApply (D:Finset Site) (C:Finset (ASEPFiniteRangeCountRegister D)) (F:(asepFiniteRangeMarkedSupClosure D)) (u:ASEPFiniteRangeMarkedState D):
    (asepFiniteRangeMarkedTruncate D C F).1 u=if u.2∈C then F.1 u else 0:=by
  unfold asepFiniteRangeMarkedTruncate
  rw [Submodule.coe_sum,lp.coeFn_sum,Finset.sum_apply]
  have H:∀c, (asepFiniteRangeMarkedSlice D {c} (asepFiniteRangeMarkedRestrict D c F)).1 u=if u.2=c then F.1 u else 0:=by
    intro c
    change asepFiniteRangeMarkedSliceBounded D {c} (asepFiniteRangeMarkedRestrictBounded D c F.1) u=_
    rw [asepFiniteRangeMarkedSliceBoundedApply,asepFiniteRangeMarkedRestrictBoundedApply]
    rcases u with ⟨η,d⟩
    by_cases h:d=c
    · subst c
      simp
    · simp [h]
  simp_rw [H]
  rw [Finset.sum_ite_eq]

#print axioms asepFiniteRangeMarkedRestrictBounded
#print axioms asepFiniteRangeMarkedRestrictCylinder
#print axioms asepFiniteRangeMarkedRestrictClosure
#print axioms asepFiniteRangeMarkedRestrictApply
#print axioms asepFiniteRangeMarkedTruncateApply
end
end ASEPTwoPin

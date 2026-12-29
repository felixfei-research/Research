import ASEPFiniteRangeMarkedUniformLimit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

abbrev ASEPFiniteRangeMarkedBoundedObservable (D:Finset Site):=lp (fun _:ASEPFiniteRangeMarkedState D=>ℂ) ⊤

def asepFiniteRangeMarkedBoundedOf (D:Finset Site) (F:ASEPFiniteRangeMarkedObservable D) (M:ℝ) (hM:∀η,‖F η‖≤M):ASEPFiniteRangeMarkedBoundedObservable D:=
  ⟨F,memℓp_infty ⟨M,by rintro _ ⟨η,rfl⟩;exact hM η⟩⟩

def asepFiniteRangeMarkedBoundedEval (D:Finset Site) (η:ASEPFiniteRangeMarkedState D):ASEPFiniteRangeMarkedBoundedObservable D→L[ℂ]ℂ:=
  (LinearMap.mkContinuous {toFun:=fun F=>F η,map_add':=by intros; rfl,map_smul':=by intros; rfl} 1
    (fun F=>by simpa only [one_mul] using lp.norm_apply_le_norm (p:=⊤) (by simp) F η))

def asepFiniteRangeMarkedBoundedArrowLinear (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site):
    ASEPFiniteRangeMarkedBoundedObservable D→ₗ[ℂ]ASEPFiniteRangeMarkedBoundedObservable D where
  toFun:=fun F=>asepFiniteRangeMarkedBoundedOf D (asepFiniteRangeMarkedArrowSum D p S F)
       (asepFiniteRangeFiniteArrowRate D p S*‖F‖)
       (asepFiniteRangeMarkedArrowSumBound D p hp S F ‖F‖ (lp.norm_apply_le_norm (by simp) F))
  map_add':=by
    intro F G
    apply lp.ext
    change asepFiniteRangeMarkedArrowSum D p S ((F:ASEPFiniteRangeMarkedObservable D)+(G:ASEPFiniteRangeMarkedObservable D))=
      asepFiniteRangeMarkedArrowSum D p S F+asepFiniteRangeMarkedArrowSum D p S G
    simp only [←asepFiniteRangeMarkedUnnormalizedArrowLinearApply,map_add]
  map_smul':=by
    intro c F
    apply lp.ext
    change asepFiniteRangeMarkedArrowSum D p S (c • (F:ASEPFiniteRangeMarkedObservable D))=c • asepFiniteRangeMarkedArrowSum D p S F
    simp only [←asepFiniteRangeMarkedUnnormalizedArrowLinearApply,map_smul]

def asepFiniteRangeMarkedBoundedArrow (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site):
    ASEPFiniteRangeMarkedBoundedObservable D→L[ℂ]ASEPFiniteRangeMarkedBoundedObservable D:=
  (asepFiniteRangeMarkedBoundedArrowLinear D p hp S).mkContinuous (asepFiniteRangeFiniteArrowRate D p S) (fun F=>
    lp.norm_le_of_forall_le (mul_nonneg (asepFiniteRangeFiniteArrowRateNonneg D p hp S) (norm_nonneg _))
       (asepFiniteRangeMarkedArrowSumBound D p hp S F ‖F‖ (lp.norm_apply_le_norm (by simp) F)))

theorem asepFiniteRangeMarkedBoundedArrowApply (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site) (F:ASEPFiniteRangeMarkedBoundedObservable D):
    ((asepFiniteRangeMarkedBoundedArrow D p hp S F):ASEPFiniteRangeMarkedObservable D)=asepFiniteRangeMarkedArrowSum D p S F:=rfl

theorem asepFiniteRangeMarkedBoundedArrowPower (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site) (F:ASEPFiniteRangeMarkedBoundedObservable D) (n:ℕ):
    (((asepFiniteRangeMarkedBoundedArrow D p hp S)^n) F:ASEPFiniteRangeMarkedObservable D)=asepFiniteRangeMarkedArrowIterate D p S F n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [pow_succ',ContinuousLinearMap.mul_apply,asepFiniteRangeMarkedBoundedArrowApply,ih,asepFiniteRangeMarkedArrowIterate]

#print axioms asepFiniteRangeMarkedBoundedArrow
#print axioms asepFiniteRangeMarkedBoundedArrowPower
end
end ASEPTwoPin

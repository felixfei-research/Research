import ASEPFiniteRangeFinitePoissonMarkov
import ASEPActualPalmBoundedObservableOperator
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeBoundedArrowLinear (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site):
    ActualPalmBoundedObservable→ₗ[ℂ]ActualPalmBoundedObservable where
  toFun:=fun F=>actualPalmBoundedOf (asepFiniteRangeFiniteArrowSum D p S F)
       (asepFiniteRangeFiniteArrowRate D p S*‖F‖)
       (asepFiniteRangeFiniteArrowSumBound D p hp S F ‖F‖ (lp.norm_apply_le_norm (by simp) F))
  map_add':=by
    intro F G
    apply lp.ext
    change asepFiniteRangeFiniteArrowSum D p S ((F:ActualPalmObservable)+(G:ActualPalmObservable))=
      asepFiniteRangeFiniteArrowSum D p S F+asepFiniteRangeFiniteArrowSum D p S G
    simp only [←asepFiniteRangeUnnormalizedArrowLinearApply,map_add]
  map_smul':=by
    intro c F
    apply lp.ext
    change asepFiniteRangeFiniteArrowSum D p S (c • (F:ActualPalmObservable))=c • asepFiniteRangeFiniteArrowSum D p S F
    simp only [←asepFiniteRangeUnnormalizedArrowLinearApply,map_smul]

def asepFiniteRangeBoundedArrow (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site):
    ActualPalmBoundedObservable→L[ℂ]ActualPalmBoundedObservable:=
  (asepFiniteRangeBoundedArrowLinear D p hp S).mkContinuous (asepFiniteRangeFiniteArrowRate D p S) (fun F=>
    lp.norm_le_of_forall_le (mul_nonneg (asepFiniteRangeFiniteArrowRateNonneg D p hp S) (norm_nonneg _))
       (asepFiniteRangeFiniteArrowSumBound D p hp S F ‖F‖ (lp.norm_apply_le_norm (by simp) F)))

theorem asepFiniteRangeBoundedArrowApply (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site) (F:ActualPalmBoundedObservable):
    ((asepFiniteRangeBoundedArrow D p hp S F):ActualPalmObservable)=asepFiniteRangeFiniteArrowSum D p S F:=rfl

theorem asepFiniteRangeBoundedArrowPower (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site) (F:ActualPalmBoundedObservable) (n:ℕ):
    (((asepFiniteRangeBoundedArrow D p hp S)^n) F:ActualPalmObservable)=asepFiniteRangeFiniteArrowIterate D p S F n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [pow_succ',ContinuousLinearMap.mul_apply,asepFiniteRangeBoundedArrowApply,ih,asepFiniteRangeFiniteArrowIterate]

#print axioms asepFiniteRangeBoundedArrow
#print axioms asepFiniteRangeBoundedArrowPower
end
end ASEPTwoPin

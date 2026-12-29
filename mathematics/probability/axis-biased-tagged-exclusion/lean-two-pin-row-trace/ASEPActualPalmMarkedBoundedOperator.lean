import ASEPActualPalmMarkedPoissonContraction
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

abbrev ActualPalmMarkedBoundedObservable := lp (fun _:ActualPalmMarkedState=>ℂ) ⊤

def actualPalmMarkedBoundedOf (F:ActualPalmMarkedObservable) (M:ℝ) (hM:∀η,‖F η‖≤M):ActualPalmMarkedBoundedObservable:=
  ⟨F,memℓp_infty ⟨M,by rintro _ ⟨η,rfl⟩;exact hM η⟩⟩

def actualPalmMarkedBoundedEval (η:ActualPalmMarkedState):ActualPalmMarkedBoundedObservable→L[ℂ]ℂ:=
  (LinearMap.mkContinuous {toFun:=fun F=>F η,map_add':=by intros; rfl,map_smul':=by intros; rfl} 1
    (fun F=>by simpa only [one_mul] using lp.norm_apply_le_norm (p:=⊤) (by simp) F η))

def actualPalmMarkedBoundedArrowLinear (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site):
    ActualPalmMarkedBoundedObservable→ₗ[ℂ]ActualPalmMarkedBoundedObservable where
  toFun:=fun F=>actualPalmMarkedBoundedOf (actualPalmMarkedArrowSum p S F)
       (actualPalmFiniteArrowRate p S*‖F‖)
       (actualPalmMarkedArrowSumBound p hp S F ‖F‖ (lp.norm_apply_le_norm (by simp) F))
  map_add':=by
    intro F G
    apply lp.ext
    change actualPalmMarkedArrowSum p S ((F:ActualPalmMarkedObservable)+(G:ActualPalmMarkedObservable))=
      actualPalmMarkedArrowSum p S F+actualPalmMarkedArrowSum p S G
    simp only [←actualPalmMarkedUnnormalizedArrowLinearApply,map_add]
  map_smul':=by
    intro c F
    apply lp.ext
    change actualPalmMarkedArrowSum p S (c • (F:ActualPalmMarkedObservable))=c • actualPalmMarkedArrowSum p S F
    simp only [←actualPalmMarkedUnnormalizedArrowLinearApply,map_smul]

def actualPalmMarkedBoundedArrow (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site):
    ActualPalmMarkedBoundedObservable→L[ℂ]ActualPalmMarkedBoundedObservable:=
  (actualPalmMarkedBoundedArrowLinear p hp S).mkContinuous (actualPalmFiniteArrowRate p S) (fun F=>
    lp.norm_le_of_forall_le (mul_nonneg (actualPalmFiniteArrowRateNonneg p hp S) (norm_nonneg _))
       (actualPalmMarkedArrowSumBound p hp S F ‖F‖ (lp.norm_apply_le_norm (by simp) F)))

theorem actualPalmMarkedBoundedArrowApply (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site) (F:ActualPalmMarkedBoundedObservable):
    ((actualPalmMarkedBoundedArrow p hp S F):ActualPalmMarkedObservable)=actualPalmMarkedArrowSum p S F:=rfl

theorem actualPalmMarkedBoundedArrowPower (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site) (F:ActualPalmMarkedBoundedObservable) (n:ℕ):
    (((actualPalmMarkedBoundedArrow p hp S)^n) F:ActualPalmMarkedObservable)=actualPalmMarkedArrowIterate p S F n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [pow_succ',ContinuousLinearMap.mul_apply,actualPalmMarkedBoundedArrowApply,ih,actualPalmMarkedArrowIterate]

#print axioms actualPalmMarkedBoundedArrow
#print axioms actualPalmMarkedBoundedArrowPower
end
end ASEPTwoPin

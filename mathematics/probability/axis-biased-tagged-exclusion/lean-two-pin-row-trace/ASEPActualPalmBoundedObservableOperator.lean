import ASEPActualPalmFinitePoissonContraction
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

abbrev ActualPalmBoundedObservable := lp (fun _:Site→Bool=>ℂ) ⊤

def actualPalmBoundedOf (F:ActualPalmObservable) (M:ℝ) (hM:∀η,‖F η‖≤M):ActualPalmBoundedObservable:=
  ⟨F,memℓp_infty ⟨M,by rintro _ ⟨η,rfl⟩;exact hM η⟩⟩

def actualPalmBoundedEval (η:Site→Bool):ActualPalmBoundedObservable→L[ℂ]ℂ:=
  (LinearMap.mkContinuous {toFun:=fun F=>F η,map_add':=by intros; rfl,map_smul':=by intros; rfl} 1
    (fun F=>by simpa only [one_mul] using lp.norm_apply_le_norm (p:=⊤) (by simp) F η))

def actualPalmBoundedArrowLinear (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site):
    ActualPalmBoundedObservable→ₗ[ℂ]ActualPalmBoundedObservable where
  toFun:=fun F=>actualPalmBoundedOf (actualPalmFiniteArrowSum p S F)
       (actualPalmFiniteArrowRate p S*‖F‖)
       (actualPalmFiniteArrowSumBound p hp S F ‖F‖ (lp.norm_apply_le_norm (by simp) F))
  map_add':=by
    intro F G
    apply lp.ext
    change actualPalmFiniteArrowSum p S ((F:ActualPalmObservable)+(G:ActualPalmObservable))=
      actualPalmFiniteArrowSum p S F+actualPalmFiniteArrowSum p S G
    simp only [←actualPalmUnnormalizedArrowLinearApply,map_add]
  map_smul':=by
    intro c F
    apply lp.ext
    change actualPalmFiniteArrowSum p S (c • (F:ActualPalmObservable))=c • actualPalmFiniteArrowSum p S F
    simp only [←actualPalmUnnormalizedArrowLinearApply,map_smul]

def actualPalmBoundedArrow (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site):
    ActualPalmBoundedObservable→L[ℂ]ActualPalmBoundedObservable:=
  (actualPalmBoundedArrowLinear p hp S).mkContinuous (actualPalmFiniteArrowRate p S) (fun F=>
    lp.norm_le_of_forall_le (mul_nonneg (actualPalmFiniteArrowRateNonneg p hp S) (norm_nonneg _))
       (actualPalmFiniteArrowSumBound p hp S F ‖F‖ (lp.norm_apply_le_norm (by simp) F)))

theorem actualPalmBoundedArrowApply (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site) (F:ActualPalmBoundedObservable):
    ((actualPalmBoundedArrow p hp S F):ActualPalmObservable)=actualPalmFiniteArrowSum p S F:=rfl

theorem actualPalmBoundedArrowPower (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site) (F:ActualPalmBoundedObservable) (n:ℕ):
    (((actualPalmBoundedArrow p hp S)^n) F:ActualPalmObservable)=actualPalmFiniteArrowIterate p S F n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [pow_succ',ContinuousLinearMap.mul_apply,actualPalmBoundedArrowApply,ih,actualPalmFiniteArrowIterate]

#print axioms actualPalmBoundedArrow
#print axioms actualPalmBoundedArrowPower
end
end ASEPTwoPin

import ASEPActualPalmFiniteArrowSupport
import ASEPActualPalmBoundedFiniteSemigroup
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmCylinderSubmodule : Submodule ℂ ActualPalmBoundedObservable where
  carrier:={F | ∃V:Finset Site,actualPalmObservableSupport V F}
  zero_mem':=⟨∅,fun _ _ _=>rfl⟩
  add_mem':=by
    rintro F G ⟨V,hV⟩ ⟨W,hW⟩
    refine ⟨V∪W,?_⟩
    intro η ξ h
    change F η+G η=F ξ+G ξ
    rw [hV η ξ (fun x hx=>h x (Finset.mem_union_left _ hx)),
      hW η ξ (fun x hx=>h x (Finset.mem_union_right _ hx))]
  smul_mem':=by
    intro c F hF
    obtain ⟨V,hV⟩:=hF
    refine ⟨V,?_⟩
    intro η ξ h
    change c*F η=c*F ξ
    rw [hV η ξ h]

def actualPalmCylinderSupClosure:=actualPalmCylinderSubmodule.topologicalClosure

theorem actualPalmBoundedArrowCylinder (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (F:ActualPalmBoundedObservable) (hF:F∈actualPalmCylinderSubmodule):
    actualPalmBoundedArrow p hp S F∈actualPalmCylinderSubmodule:=by
  obtain ⟨V,hV⟩:=hF
  refine ⟨actualPalmFiniteArrowSupport S V,?_⟩
  rw [actualPalmBoundedArrowApply]
  exact actualPalmFiniteArrowSumSupport p S V F hV

theorem actualPalmBoundedArrowPowerCylinder (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (F:ActualPalmBoundedObservable) (hF:F∈actualPalmCylinderSubmodule) (k:ℕ):
    ((actualPalmBoundedArrow p hp S)^k) F∈actualPalmCylinderSubmodule:=by
  induction k with
  | zero=>exact hF
  | succ k ih=>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    exact actualPalmBoundedArrowCylinder p hp S _ ih

theorem actualPalmBoundedFiniteSemigroupContract (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (t:ℝ) (ht:0≤t) (F:ActualPalmBoundedObservable):
    ‖actualPalmBoundedFiniteSemigroup p hp S t F‖≤‖F‖:=by
  apply lp.norm_le_of_forall_le (norm_nonneg _)
  intro η
  rw [actualPalmBoundedFiniteSemigroupApply]
  exact actualPalmFiniteArrowPoissonContract p hp S F ‖F‖ (lp.norm_apply_le_norm (by simp) F) t ht η

#print axioms actualPalmCylinderSubmodule
#print axioms actualPalmBoundedArrowPowerCylinder
#print axioms actualPalmBoundedFiniteSemigroupContract
end
end ASEPTwoPin

import ASEPActualPalmMarkedBoundedSemigroup
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmMarkedSubmodule : Submodule ℂ ActualPalmMarkedBoundedObservable where
  carrier:={F | ∃V:Finset Site,actualPalmMarkedSupport V F}
  zero_mem':=⟨∅,fun _ _ _ _=>rfl⟩
  add_mem':=by
    rintro F G ⟨V,hV⟩ ⟨W,hW⟩
    refine ⟨V∪W,?_⟩
    intro η ξ c h
    change F (η,c)+G (η,c)=F (ξ,c)+G (ξ,c)
    rw [hV η ξ c (fun x hx=>h x (Finset.mem_union_left _ hx)),
      hW η ξ c (fun x hx=>h x (Finset.mem_union_right _ hx))]
  smul_mem':=by
    intro d F hF
    obtain ⟨V,hV⟩:=hF
    refine ⟨V,?_⟩
    intro η ξ c h
    change d*F (η,c)=d*F (ξ,c)
    rw [hV η ξ c h]

def actualPalmMarkedSupClosure:=actualPalmMarkedSubmodule.topologicalClosure

theorem actualPalmMarkedBoundedArrowCylinder (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (F:ActualPalmMarkedBoundedObservable) (hF:F∈actualPalmMarkedSubmodule):
    actualPalmMarkedBoundedArrow p hp S F∈actualPalmMarkedSubmodule:=by
  obtain ⟨V,hV⟩:=hF
  refine ⟨V∪actualPalmMarkedSupportStep V,?_⟩
  rw [actualPalmMarkedBoundedArrowApply,←actualPalmMarkedUnnormalizedArrowLinearApply]
  intro η ξ c h
  have h0:=hV η ξ c (fun x hx=>h x (Finset.mem_union_left _ hx))
  have h1:=actualPalmMarkedGeneratorSupport p S V F hV η ξ c (fun x hx=>h x (Finset.mem_union_right _ hx))
  unfold actualPalmMarkedUnnormalizedArrowLinear
  change actualPalmMarkedGeneratorLinear p S F (η,c)+(actualPalmFiniteArrowRate p S:ℂ)*F (η,c)=
    actualPalmMarkedGeneratorLinear p S F (ξ,c)+(actualPalmFiniteArrowRate p S:ℂ)*F (ξ,c)
  rw [h0,h1]

theorem actualPalmMarkedBoundedArrowPowerCylinder (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (F:ActualPalmMarkedBoundedObservable) (hF:F∈actualPalmMarkedSubmodule) (k:ℕ):
    ((actualPalmMarkedBoundedArrow p hp S)^k) F∈actualPalmMarkedSubmodule:=by
  induction k with
  | zero=>exact hF
  | succ k ih=>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    exact actualPalmMarkedBoundedArrowCylinder p hp S _ ih

theorem actualPalmMarkedBoundedFiniteSemigroupContract (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (t:ℝ) (ht:0≤t) (F:ActualPalmMarkedBoundedObservable):
    ‖actualPalmMarkedBoundedFiniteSemigroup p hp S t F‖≤‖F‖:=by
  apply lp.norm_le_of_forall_le (norm_nonneg _)
  intro η
  rw [actualPalmMarkedBoundedFiniteSemigroupApply]
  exact actualPalmMarkedArrowPoissonContract p hp S F ‖F‖ (lp.norm_apply_le_norm (by simp) F) t ht η

#print axioms actualPalmMarkedSubmodule
#print axioms actualPalmMarkedBoundedArrowPowerCylinder
#print axioms actualPalmMarkedBoundedFiniteSemigroupContract
end
end ASEPTwoPin

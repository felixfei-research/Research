import ASEPFiniteRangeMarkedPoissonContraction
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeMarkedSubmodule (D:Finset Site): Submodule ℂ (ASEPFiniteRangeMarkedBoundedObservable D) where
  carrier:={F | ∃V:Finset Site,asepFiniteRangeMarkedSupport D V F}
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

def asepFiniteRangeMarkedSupClosure (D:Finset Site):=(asepFiniteRangeMarkedSubmodule D).topologicalClosure

theorem asepFiniteRangeMarkedBoundedArrowCylinder (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (F:ASEPFiniteRangeMarkedBoundedObservable D) (hF:F∈(asepFiniteRangeMarkedSubmodule D)):
    asepFiniteRangeMarkedBoundedArrow D p hp S F∈(asepFiniteRangeMarkedSubmodule D):=by
  obtain ⟨V,hV⟩:=hF
  refine ⟨V∪asepFiniteRangeMarkedSupportStep D V,?_⟩
  rw [asepFiniteRangeMarkedBoundedArrowApply,←asepFiniteRangeMarkedUnnormalizedArrowLinearApply]
  intro η ξ c h
  have h0:=hV η ξ c (fun x hx=>h x (Finset.mem_union_left _ hx))
  have h1:=asepFiniteRangeMarkedGeneratorSupport D p S V F hV η ξ c (fun x hx=>h x (Finset.mem_union_right _ hx))
  unfold asepFiniteRangeMarkedUnnormalizedArrowLinear
  change asepFiniteRangeMarkedLocalGeneratorLinear D p S F (η,c)+(asepFiniteRangeFiniteArrowRate D p S:ℂ)*F (η,c)=
    asepFiniteRangeMarkedLocalGeneratorLinear D p S F (ξ,c)+(asepFiniteRangeFiniteArrowRate D p S:ℂ)*F (ξ,c)
  rw [h0,h1]

theorem asepFiniteRangeMarkedBoundedArrowPowerCylinder (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (F:ASEPFiniteRangeMarkedBoundedObservable D) (hF:F∈(asepFiniteRangeMarkedSubmodule D)) (k:ℕ):
    ((asepFiniteRangeMarkedBoundedArrow D p hp S)^k) F∈(asepFiniteRangeMarkedSubmodule D):=by
  induction k with
  | zero=>exact hF
  | succ k ih=>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    exact asepFiniteRangeMarkedBoundedArrowCylinder D p hp S _ ih

theorem asepFiniteRangeMarkedBoundedFiniteSemigroupContract (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (t:ℝ) (ht:0≤t) (F:ASEPFiniteRangeMarkedBoundedObservable D):
    ‖asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp S t F‖≤‖F‖:=by
  apply lp.norm_le_of_forall_le (norm_nonneg _)
  intro η
  rw [asepFiniteRangeMarkedBoundedFiniteSemigroupApply]
  exact asepFiniteRangeMarkedArrowPoissonContract D p hp S F ‖F‖ (lp.norm_apply_le_norm (by simp) F) t ht η

#print axioms asepFiniteRangeMarkedSubmodule
#print axioms asepFiniteRangeMarkedBoundedArrowPowerCylinder
#print axioms asepFiniteRangeMarkedBoundedFiniteSemigroupContract
end
end ASEPTwoPin

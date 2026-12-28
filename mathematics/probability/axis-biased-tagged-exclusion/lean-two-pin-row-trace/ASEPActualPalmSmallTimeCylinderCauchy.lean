import ASEPActualPalmCylinderSupClosure
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmBoundedCylinderRepresentation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (F:ActualPalmBoundedObservable) (V:Finset Site) (hV:actualPalmObservableSupport V F):
    let s:=Real.sqrt (ρ*(1-ρ))
    ∃g:Finset Site→ℂ,(∀B,¬B⊆V→g B=0)∧actualDegreeAtMost V.card g∧
      (F:ActualPalmObservable)=actualCylinderEval ρ s V g:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  have hs:0<s:=Real.sqrt_pos.2 (mul_pos hρ (by linarith))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (by linarith))
  let f:=fun m:({z:Site//z∈V}→Bool)=>F (actualCylinderMaskExtend V m)
  let g:=actualCylinderCoefficientOfObservable ρ s V f
  have hG:=actualCylinderCoefficientSupport ρ s V f
  refine ⟨g,hG,?_,?_⟩
  · intro B hB
    exact hG B (fun h=>by have hc:=Finset.card_le_card h;omega)
  · funext η
    rw [actualCylinderObservableReconstruct ρ s hs hχ V f η]
    exact hV η _ (fun x hx=>by simp [actualCylinderMaskExtend,hx])

theorem actualPalmSmallTimeCylinderCauchy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Fin 4→ℝ) (hp:∀i,0≤p i) (F:ActualPalmBoundedObservable) (hF:F∈actualPalmCylinderSubmodule)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i:Fin 4,p i))*t<1):
    CauchySeq (fun n:ℕ=>actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F):=by
  obtain ⟨V,hV⟩:=hF
  obtain ⟨g,hG,hd,he⟩:=actualPalmBoundedCylinderRepresentation ρ hρ hρ1 F V hV
  have hM:∀η,‖actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η‖≤‖F‖:=by
    intro η
    rw [←congrFun he η]
    exact lp.norm_apply_le_norm (by simp) F η
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have h:=actualPalmArrowCutoffUniformLimit ρ hρ hρ1 p hp V V.card V.card g hG hd (by omega) ‖F‖ hM t ht hsmall (ε/4) (by positivity)
  obtain ⟨N,hN⟩:=eventually_atTop.mp h
  refine ⟨N,?_⟩
  intro m hm n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (lp.norm_le_of_forall_le (by positivity:0≤ε/2) ?_) (by linarith)
  intro η
  change ‖actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff m) t F η-
    actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F η‖≤ε/2
  rw [actualPalmBoundedFiniteSemigroupApply,actualPalmBoundedFiniteSemigroupApply,he]
  have hm':=hN m hm η
  have hn':=hN n hn η
  let z:=actualPalmInfiniteLocalTaylor ρ p V g t η
  calc
    _≤‖actualPalmFiniteArrowPoisson p (actualPalmArrowSquareCutoff m) _ t η-z‖+
       ‖actualPalmFiniteArrowPoisson p (actualPalmArrowSquareCutoff n) _ t η-z‖:=by
         simpa only [dist_eq_norm,norm_sub_rev z] using dist_triangle (actualPalmFiniteArrowPoisson p (actualPalmArrowSquareCutoff m) _ t η) z (actualPalmFiniteArrowPoisson p (actualPalmArrowSquareCutoff n) _ t η)
    _≤ε/2:=by linarith

#print axioms actualPalmBoundedCylinderRepresentation
#print axioms actualPalmSmallTimeCylinderCauchy
end
end ASEPTwoPin

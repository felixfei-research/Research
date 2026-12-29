import ASEPActualPalmMarkedSupClosure
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmMarkedSmallTimeCylinderCauchy (p:Fin 4→ℝ) (hp:∀i,0≤p i) (F:ActualPalmMarkedBoundedObservable) (hF:F∈actualPalmMarkedSubmodule)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i:Fin 4,p i))*t<1):
    CauchySeq (fun n:ℕ=>actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F):=by
  obtain ⟨V,hV⟩:=hF
  have hM:∀u,‖F u‖≤‖F‖:=lp.norm_apply_le_norm (by simp) F
  obtain ⟨G,hG⟩:=actualPalmMarkedPoissonSmallTimeUniformLimit p hp V V.card (by omega) F hV ‖F‖ hM t ht hsmall
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have h:=hG (ε/4) (by positivity)
  obtain ⟨N,hN⟩:=eventually_atTop.mp h
  refine ⟨N,?_⟩
  intro m hm n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (lp.norm_le_of_forall_le (by positivity:0≤ε/2) ?_) (by linarith)
  intro η
  change ‖actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff m) t F η-
    actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F η‖≤ε/2
  rw [actualPalmMarkedBoundedFiniteSemigroupApply,actualPalmMarkedBoundedFiniteSemigroupApply]
  have hm':=hN m hm η
  have hn':=hN n hn η
  let z:=G η
  calc
    _≤‖actualPalmMarkedArrowPoisson p (actualPalmArrowSquareCutoff m) _ t η-z‖+
       ‖actualPalmMarkedArrowPoisson p (actualPalmArrowSquareCutoff n) _ t η-z‖:=by
         simpa only [dist_eq_norm,norm_sub_rev z] using dist_triangle (actualPalmMarkedArrowPoisson p (actualPalmArrowSquareCutoff m) _ t η) z (actualPalmMarkedArrowPoisson p (actualPalmArrowSquareCutoff n) _ t η)
    _≤ε/2:=by linarith

#print axioms actualPalmMarkedSmallTimeCylinderCauchy
end
end ASEPTwoPin

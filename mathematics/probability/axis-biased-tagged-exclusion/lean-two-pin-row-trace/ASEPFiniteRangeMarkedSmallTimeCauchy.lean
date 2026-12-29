import ASEPFiniteRangeMarkedSupClosure
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeMarkedSmallTimeCylinderCauchy (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (F:ASEPFiniteRangeMarkedBoundedObservable D) (hF:F∈(asepFiniteRangeMarkedSubmodule D))
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i∈D,p i))*t<1):
    CauchySeq (fun n:ℕ=>asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F):=by
  obtain ⟨V,hV⟩:=hF
  have hM:∀u,‖F u‖≤‖F‖:=lp.norm_apply_le_norm (by simp) F
  obtain ⟨G,hG⟩:=asepFiniteRangeMarkedPoissonSmallTimeUniformLimit D p hp V V.card (by omega) F hV ‖F‖ hM t ht hsmall
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have h:=hG (ε/4) (by positivity)
  obtain ⟨N,hN⟩:=eventually_atTop.mp h
  refine ⟨N,?_⟩
  intro m hm n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (lp.norm_le_of_forall_le (by positivity:0≤ε/2) ?_) (by linarith)
  intro η
  change ‖asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff m) t F η-
    asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F η‖≤ε/2
  rw [asepFiniteRangeMarkedBoundedFiniteSemigroupApply,asepFiniteRangeMarkedBoundedFiniteSemigroupApply]
  have hm':=hN m hm η
  have hn':=hN n hn η
  let z:=G η
  calc
    _≤‖asepFiniteRangeMarkedArrowPoisson D p (asepFiniteRangeArrowSquareCutoff m) _ t η-z‖+
       ‖asepFiniteRangeMarkedArrowPoisson D p (asepFiniteRangeArrowSquareCutoff n) _ t η-z‖:=by
         simpa only [dist_eq_norm,norm_sub_rev z] using dist_triangle (asepFiniteRangeMarkedArrowPoisson D p (asepFiniteRangeArrowSquareCutoff m) _ t η) z (asepFiniteRangeMarkedArrowPoisson D p (asepFiniteRangeArrowSquareCutoff n) _ t η)
    _≤ε/2:=by linarith

#print axioms asepFiniteRangeMarkedSmallTimeCylinderCauchy
end
end ASEPTwoPin

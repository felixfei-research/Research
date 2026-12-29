import ASEPFiniteRangeFiniteSemigroupClosure
import ASEPActualPalmSmallTimeCylinderCauchy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeSmallTimeCylinderCauchy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (F:ActualPalmBoundedObservable) (hF:F∈actualPalmCylinderSubmodule)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i∈D,p i))*t<1):
    CauchySeq (fun n:ℕ=>asepFiniteRangeBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F):=by
  obtain ⟨V,hV⟩:=hF
  obtain ⟨g,hG,hd,he⟩:=actualPalmBoundedCylinderRepresentation ρ hρ hρ1 F V hV
  have hM:∀η,‖actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η‖≤‖F‖:=by
    intro η
    rw [←congrFun he η]
    exact lp.norm_apply_le_norm (by simp) F η
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have h:=asepFiniteRangeArrowCutoffUniformLimit ρ hρ hρ1 D p hp V V.card g hG (by omega) ‖F‖ hM t ht hsmall (ε/4) (by positivity)
  obtain ⟨N,hN⟩:=eventually_atTop.mp h
  refine ⟨N,?_⟩
  intro m hm n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (lp.norm_le_of_forall_le (by positivity:0≤ε/2) ?_) (by linarith)
  intro η
  change ‖asepFiniteRangeBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff m) t F η-
    asepFiniteRangeBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F η‖≤ε/2
  rw [asepFiniteRangeBoundedFiniteSemigroupApply,asepFiniteRangeBoundedFiniteSemigroupApply,he]
  have hm':=hN m hm η
  have hn':=hN n hn η
  let z:=asepFiniteRangeInfiniteLocalTaylor ρ D p V g t η
  calc
    _≤‖asepFiniteRangeFiniteArrowPoisson D p (asepFiniteRangeArrowSquareCutoff m) _ t η-z‖+
       ‖asepFiniteRangeFiniteArrowPoisson D p (asepFiniteRangeArrowSquareCutoff n) _ t η-z‖:=by
         simpa only [dist_eq_norm,norm_sub_rev z] using dist_triangle (asepFiniteRangeFiniteArrowPoisson D p (asepFiniteRangeArrowSquareCutoff m) _ t η) z (asepFiniteRangeFiniteArrowPoisson D p (asepFiniteRangeArrowSquareCutoff n) _ t η)
    _≤ε/2:=by linarith

#print axioms asepFiniteRangeSmallTimeCylinderCauchy
end
end ASEPTwoPin

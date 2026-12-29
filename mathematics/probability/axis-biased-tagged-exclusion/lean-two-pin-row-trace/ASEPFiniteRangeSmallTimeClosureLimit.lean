import ASEPFiniteRangeSmallTimeCylinderCauchy
import ASEPActualPalmSmallTimeClosureLimit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeFiniteSemigroupDistanceContract (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (t:ℝ) (ht:0≤t) (F G:ActualPalmBoundedObservable):
    dist (asepFiniteRangeBoundedFiniteSemigroup D p hp S t F) (asepFiniteRangeBoundedFiniteSemigroup D p hp S t G)≤dist F G:=by
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  exact asepFiniteRangeBoundedFiniteSemigroupContract D p hp S t ht _

theorem asepFiniteRangeSmallTimeClosureCauchy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (F:ActualPalmBoundedObservable) (hF:F∈actualPalmCylinderSupClosure)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i∈D,p i))*t<1):
    CauchySeq (fun n:ℕ=>asepFiniteRangeBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F):=by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hFc:F∈closure (↑actualPalmCylinderSubmodule:Set ActualPalmBoundedObservable):=by
    simpa only [actualPalmCylinderSupClosure,Submodule.topologicalClosure_coe] using hF
  obtain ⟨G,hG,hFG⟩:=Metric.mem_closure_iff.mp hFc (ε/4) (by positivity)
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp (asepFiniteRangeSmallTimeCylinderCauchy ρ hρ hρ1 D p hp G hG t ht hsmall) (ε/4) (by positivity)
  refine ⟨N,?_⟩
  intro m hm n hn
  let Tm:=asepFiniteRangeBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff m) t
  let Tn:=asepFiniteRangeBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t
  change dist (Tm F) (Tn F)<ε
  have h1:dist (Tm F) (Tm G)≤dist F G:=asepFiniteRangeFiniteSemigroupDistanceContract D p hp _ t ht F G
  have h2:dist (Tn G) (Tn F)≤dist F G:=by
    rw [dist_comm (Tn G)]
    exact asepFiniteRangeFiniteSemigroupDistanceContract D p hp _ t ht F G
  have h3:dist (Tm G) (Tn G)<ε/4:=hN m hm n hn
  exact (dist_triangle4 _ (Tm G) (Tn G) _).trans_lt (by linarith)

theorem asepFiniteRangeSmallTimeClosureLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (F:ActualPalmBoundedObservable) (hF:F∈actualPalmCylinderSupClosure)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i∈D,p i))*t<1):
    ∃G:ActualPalmBoundedObservable,G∈actualPalmCylinderSupClosure∧
      Tendsto (fun n:ℕ=>asepFiniteRangeBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F) atTop (𝓝 G):=by
  obtain ⟨G,hG⟩:=cauchySeq_tendsto_of_complete (asepFiniteRangeSmallTimeClosureCauchy ρ hρ hρ1 D p hp F hF t ht hsmall)
  exact ⟨G,actualPalmCylinderSubmodule.isClosed_topologicalClosure.mem_of_tendsto hG
    (Filter.Eventually.of_forall (fun n=>asepFiniteRangeFiniteSemigroupPreservesClosure D p hp _ t F hF)),hG⟩

#print axioms asepFiniteRangeSmallTimeClosureCauchy
#print axioms asepFiniteRangeSmallTimeClosureLimit
end
end ASEPTwoPin

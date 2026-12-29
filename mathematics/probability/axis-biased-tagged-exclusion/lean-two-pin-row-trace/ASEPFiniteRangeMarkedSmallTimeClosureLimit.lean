import ASEPFiniteRangeMarkedSemigroupClosure
import ASEPFiniteRangeMarkedSmallTimeCauchy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeMarkedFiniteSemigroupDistanceContract (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (t:ℝ) (ht:0≤t) (F G:ASEPFiniteRangeMarkedBoundedObservable D):
    dist (asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp S t F) (asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp S t G)≤dist F G:=by
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  exact asepFiniteRangeMarkedBoundedFiniteSemigroupContract D p hp S t ht _

theorem asepFiniteRangeMarkedSmallTimeClosureCauchy (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (F:ASEPFiniteRangeMarkedBoundedObservable D) (hF:F∈(asepFiniteRangeMarkedSupClosure D))
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i∈D,p i))*t<1):
    CauchySeq (fun n:ℕ=>asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F):=by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hFc:F∈closure (↑(asepFiniteRangeMarkedSubmodule D):Set (ASEPFiniteRangeMarkedBoundedObservable D)):=by
    simpa only [asepFiniteRangeMarkedSupClosure,Submodule.topologicalClosure_coe] using hF
  obtain ⟨G,hG,hFG⟩:=Metric.mem_closure_iff.mp hFc (ε/4) (by positivity)
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp (asepFiniteRangeMarkedSmallTimeCylinderCauchy D p hp G hG t ht hsmall) (ε/4) (by positivity)
  refine ⟨N,?_⟩
  intro m hm n hn
  let Tm:=asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff m) t
  let Tn:=asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t
  change dist (Tm F) (Tn F)<ε
  have h1:dist (Tm F) (Tm G)≤dist F G:=asepFiniteRangeMarkedFiniteSemigroupDistanceContract D p hp _ t ht F G
  have h2:dist (Tn G) (Tn F)≤dist F G:=by
    rw [dist_comm (Tn G)]
    exact asepFiniteRangeMarkedFiniteSemigroupDistanceContract D p hp _ t ht F G
  have h3:dist (Tm G) (Tn G)<ε/4:=hN m hm n hn
  exact (dist_triangle4 _ (Tm G) (Tn G) _).trans_lt (by linarith)

theorem asepFiniteRangeMarkedSmallTimeClosureLimit (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (F:ASEPFiniteRangeMarkedBoundedObservable D) (hF:F∈(asepFiniteRangeMarkedSupClosure D))
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i∈D,p i))*t<1):
    ∃G:ASEPFiniteRangeMarkedBoundedObservable D,G∈(asepFiniteRangeMarkedSupClosure D)∧
      Tendsto (fun n:ℕ=>asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F) atTop (𝓝 G):=by
  obtain ⟨G,hG⟩:=cauchySeq_tendsto_of_complete (asepFiniteRangeMarkedSmallTimeClosureCauchy D p hp F hF t ht hsmall)
  exact ⟨G,(asepFiniteRangeMarkedSubmodule D).isClosed_topologicalClosure.mem_of_tendsto hG
    (Filter.Eventually.of_forall (fun n=>asepFiniteRangeMarkedFiniteSemigroupPreservesClosure D p hp _ t F hF)),hG⟩

#print axioms asepFiniteRangeMarkedSmallTimeClosureCauchy
#print axioms asepFiniteRangeMarkedSmallTimeClosureLimit
end
end ASEPTwoPin

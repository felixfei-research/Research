import ASEPActualPalmMarkedSemigroupClosure
import ASEPActualPalmMarkedSmallTimeCauchy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmMarkedFiniteSemigroupDistanceContract (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (t:ℝ) (ht:0≤t) (F G:ActualPalmMarkedBoundedObservable):
    dist (actualPalmMarkedBoundedFiniteSemigroup p hp S t F) (actualPalmMarkedBoundedFiniteSemigroup p hp S t G)≤dist F G:=by
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  exact actualPalmMarkedBoundedFiniteSemigroupContract p hp S t ht _

theorem actualPalmMarkedSmallTimeClosureCauchy (p:Fin 4→ℝ) (hp:∀i,0≤p i) (F:ActualPalmMarkedBoundedObservable) (hF:F∈actualPalmMarkedSupClosure)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i:Fin 4,p i))*t<1):
    CauchySeq (fun n:ℕ=>actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F):=by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hFc:F∈closure (↑actualPalmMarkedSubmodule:Set ActualPalmMarkedBoundedObservable):=by
    simpa only [actualPalmMarkedSupClosure,Submodule.topologicalClosure_coe] using hF
  obtain ⟨G,hG,hFG⟩:=Metric.mem_closure_iff.mp hFc (ε/4) (by positivity)
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp (actualPalmMarkedSmallTimeCylinderCauchy p hp G hG t ht hsmall) (ε/4) (by positivity)
  refine ⟨N,?_⟩
  intro m hm n hn
  let Tm:=actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff m) t
  let Tn:=actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t
  change dist (Tm F) (Tn F)<ε
  have h1:dist (Tm F) (Tm G)≤dist F G:=actualPalmMarkedFiniteSemigroupDistanceContract p hp _ t ht F G
  have h2:dist (Tn G) (Tn F)≤dist F G:=by
    rw [dist_comm (Tn G)]
    exact actualPalmMarkedFiniteSemigroupDistanceContract p hp _ t ht F G
  have h3:dist (Tm G) (Tn G)<ε/4:=hN m hm n hn
  exact (dist_triangle4 _ (Tm G) (Tn G) _).trans_lt (by linarith)

theorem actualPalmMarkedSmallTimeClosureLimit (p:Fin 4→ℝ) (hp:∀i,0≤p i) (F:ActualPalmMarkedBoundedObservable) (hF:F∈actualPalmMarkedSupClosure)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i:Fin 4,p i))*t<1):
    ∃G:ActualPalmMarkedBoundedObservable,G∈actualPalmMarkedSupClosure∧
      Tendsto (fun n:ℕ=>actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F) atTop (𝓝 G):=by
  obtain ⟨G,hG⟩:=cauchySeq_tendsto_of_complete (actualPalmMarkedSmallTimeClosureCauchy p hp F hF t ht hsmall)
  exact ⟨G,actualPalmMarkedSubmodule.isClosed_topologicalClosure.mem_of_tendsto hG
    (Filter.Eventually.of_forall (fun n=>actualPalmMarkedFiniteSemigroupPreservesClosure p hp _ t F hF)),hG⟩

#print axioms actualPalmMarkedSmallTimeClosureCauchy
#print axioms actualPalmMarkedSmallTimeClosureLimit
end
end ASEPTwoPin

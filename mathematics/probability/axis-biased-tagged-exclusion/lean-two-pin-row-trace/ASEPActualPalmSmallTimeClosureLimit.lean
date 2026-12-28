import ASEPActualPalmFiniteSemigroupClosure
import ASEPActualPalmSmallTimeCylinderCauchy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmFiniteSemigroupDistanceContract (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (t:ℝ) (ht:0≤t) (F G:ActualPalmBoundedObservable):
    dist (actualPalmBoundedFiniteSemigroup p hp S t F) (actualPalmBoundedFiniteSemigroup p hp S t G)≤dist F G:=by
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  exact actualPalmBoundedFiniteSemigroupContract p hp S t ht _

theorem actualPalmSmallTimeClosureCauchy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Fin 4→ℝ) (hp:∀i,0≤p i) (F:ActualPalmBoundedObservable) (hF:F∈actualPalmCylinderSupClosure)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i:Fin 4,p i))*t<1):
    CauchySeq (fun n:ℕ=>actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F):=by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hFc:F∈closure (↑actualPalmCylinderSubmodule:Set ActualPalmBoundedObservable):=by
    simpa only [actualPalmCylinderSupClosure,Submodule.topologicalClosure_coe] using hF
  obtain ⟨G,hG,hFG⟩:=Metric.mem_closure_iff.mp hFc (ε/4) (by positivity)
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp (actualPalmSmallTimeCylinderCauchy ρ hρ hρ1 p hp G hG t ht hsmall) (ε/4) (by positivity)
  refine ⟨N,?_⟩
  intro m hm n hn
  let Tm:=actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff m) t
  let Tn:=actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t
  change dist (Tm F) (Tn F)<ε
  have h1:dist (Tm F) (Tm G)≤dist F G:=actualPalmFiniteSemigroupDistanceContract p hp _ t ht F G
  have h2:dist (Tn G) (Tn F)≤dist F G:=by
    rw [dist_comm (Tn G)]
    exact actualPalmFiniteSemigroupDistanceContract p hp _ t ht F G
  have h3:dist (Tm G) (Tn G)<ε/4:=hN m hm n hn
  exact (dist_triangle4 _ (Tm G) (Tn G) _).trans_lt (by linarith)

theorem actualPalmSmallTimeClosureLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Fin 4→ℝ) (hp:∀i,0≤p i) (F:ActualPalmBoundedObservable) (hF:F∈actualPalmCylinderSupClosure)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i:Fin 4,p i))*t<1):
    ∃G:ActualPalmBoundedObservable,G∈actualPalmCylinderSupClosure∧
      Tendsto (fun n:ℕ=>actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F) atTop (𝓝 G):=by
  obtain ⟨G,hG⟩:=cauchySeq_tendsto_of_complete (actualPalmSmallTimeClosureCauchy ρ hρ hρ1 p hp F hF t ht hsmall)
  exact ⟨G,actualPalmCylinderSubmodule.isClosed_topologicalClosure.mem_of_tendsto hG
    (Filter.Eventually.of_forall (fun n=>actualPalmFiniteSemigroupPreservesClosure p hp _ t F hF)),hG⟩

#print axioms actualPalmSmallTimeClosureCauchy
#print axioms actualPalmSmallTimeClosureLimit
end
end ASEPTwoPin

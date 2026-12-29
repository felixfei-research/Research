import ASEPActualPalmMarkedInfiniteSupSemigroup
import ASEPActualPalmMarkedFiniteMarkov
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedConst (c:ℂ):actualPalmMarkedSupClosure:=
  ⟨actualPalmMarkedBoundedOf (fun _=>c) ‖c‖ (fun _=>le_rfl),
    actualPalmMarkedSubmodule.le_topologicalClosure ⟨∅,fun _ _ _ _=>rfl⟩⟩

theorem actualPalmMarkedInfinitePositive (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmMarkedSupClosure) (hF:∀u,0≤(F.1 u).re) (u:ActualPalmMarkedState):
    0≤((actualPalmMarkedInfiniteSupSemigroup p hp t ht F).1 u).re:=by
  let E:=actualPalmMarkedBoundedEval u
  have H:= (E.continuous.tendsto _).comp (actualPalmMarkedInfiniteSupStepLimit p hp t ht F)
  have h:=Complex.continuous_re.continuousAt.tendsto.comp H
  apply ge_of_tendsto h
  apply Eventually.of_forall
  intro n
  change 0≤((actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F.1) u).re
  rw [actualPalmMarkedBoundedFiniteSemigroupApply]
  exact actualPalmMarkedArrowPoissonReNonneg p hp _ F.1 hF t ht u

theorem actualPalmMarkedInfinitePreservesConstant (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (c:ℂ) (u:ActualPalmMarkedState):
    (actualPalmMarkedInfiniteSupSemigroup p hp t ht (actualPalmMarkedConst c)).1 u=c:=by
  let F:=actualPalmMarkedConst c
  let E:=actualPalmMarkedBoundedEval u
  have H:= (E.continuous.tendsto _).comp (actualPalmMarkedInfiniteSupStepLimit p hp t ht F)
  have h(n:ℕ):E (actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F.1)=c:=by
    change actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F.1 u=c
    rw [actualPalmMarkedBoundedFiniteSemigroupApply]
    exact actualPalmMarkedArrowPoissonConstant p _ c t u
  exact tendsto_nhds_unique H (tendsto_const_nhds.congr (fun n=>(h n).symm))

theorem actualPalmMarkedInfiniteMonotone (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F G:actualPalmMarkedSupClosure) (h:∀u,(F.1 u).re≤(G.1 u).re) (u:ActualPalmMarkedState):
    ((actualPalmMarkedInfiniteSupSemigroup p hp t ht F).1 u).re≤((actualPalmMarkedInfiniteSupSemigroup p hp t ht G).1 u).re:=by
  have H:=actualPalmMarkedInfinitePositive p hp t ht (G-F) (fun u=>by change 0≤(G.1 u-F.1 u).re;rw [Complex.sub_re];linarith [h u]) u
  rw [map_sub] at H
  change 0≤((actualPalmMarkedInfiniteSupSemigroup p hp t ht G).1 u-(actualPalmMarkedInfiniteSupSemigroup p hp t ht F).1 u).re at H
  rw [Complex.sub_re] at H
  linarith

#print axioms actualPalmMarkedInfinitePositive
#print axioms actualPalmMarkedInfinitePreservesConstant
#print axioms actualPalmMarkedInfiniteMonotone
end
end ASEPTwoPin

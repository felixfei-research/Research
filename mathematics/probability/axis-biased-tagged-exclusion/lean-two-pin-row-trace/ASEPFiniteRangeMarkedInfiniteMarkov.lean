import ASEPFiniteRangeMarkedInfiniteSupSemigroup
import ASEPFiniteRangeMarkedPoissonMarkov
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedConst (D:Finset Site) (c:ℂ):(asepFiniteRangeMarkedSupClosure D):=
  ⟨asepFiniteRangeMarkedBoundedOf D (fun _=>c) ‖c‖ (fun _=>le_rfl),
    (asepFiniteRangeMarkedSubmodule D).le_topologicalClosure ⟨∅,fun _ _ _ _=>rfl⟩⟩

theorem asepFiniteRangeMarkedInfinitePositive (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:(asepFiniteRangeMarkedSupClosure D)) (hF:∀u,0≤(F.1 u).re) (u:ASEPFiniteRangeMarkedState D):
    0≤((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht F).1 u).re:=by
  let E:=asepFiniteRangeMarkedBoundedEval D u
  have H:= (E.continuous.tendsto _).comp (asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht F)
  have h:=Complex.continuous_re.continuousAt.tendsto.comp H
  apply ge_of_tendsto h
  apply Eventually.of_forall
  intro n
  change 0≤((asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F.1) u).re
  rw [asepFiniteRangeMarkedBoundedFiniteSemigroupApply]
  exact asepFiniteRangeMarkedArrowPoissonReNonneg D p hp _ F.1 hF t ht u

theorem asepFiniteRangeMarkedInfinitePreservesConstant (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (c:ℂ) (u:ASEPFiniteRangeMarkedState D):
    (asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (asepFiniteRangeMarkedConst D c)).1 u=c:=by
  let F:=asepFiniteRangeMarkedConst D c
  let E:=asepFiniteRangeMarkedBoundedEval D u
  have H:= (E.continuous.tendsto _).comp (asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht F)
  have h(n:ℕ):E (asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F.1)=c:=by
    change asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F.1 u=c
    rw [asepFiniteRangeMarkedBoundedFiniteSemigroupApply]
    exact asepFiniteRangeMarkedArrowPoissonConstant D p _ c t u
  exact tendsto_nhds_unique H (tendsto_const_nhds.congr (fun n=>(h n).symm))

theorem asepFiniteRangeMarkedInfiniteMonotone (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F G:(asepFiniteRangeMarkedSupClosure D)) (h:∀u,(F.1 u).re≤(G.1 u).re) (u:ASEPFiniteRangeMarkedState D):
    ((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht F).1 u).re≤((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht G).1 u).re:=by
  have H:=asepFiniteRangeMarkedInfinitePositive D p hp t ht (G-F) (fun u=>by change 0≤(G.1 u-F.1 u).re;rw [Complex.sub_re];linarith [h u]) u
  rw [map_sub] at H
  change 0≤((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht G).1 u-(asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht F).1 u).re at H
  rw [Complex.sub_re] at H
  linarith

#print axioms asepFiniteRangeMarkedInfinitePositive
#print axioms asepFiniteRangeMarkedInfinitePreservesConstant
#print axioms asepFiniteRangeMarkedInfiniteMonotone
end
end ASEPTwoPin

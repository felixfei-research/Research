import ASEPFiniteRangeMarkedCountSup
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 300000

theorem asepFiniteRangeMarkedCountOnlySemigroupTaylorError (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (F:(ASEPFiniteRangeCountRegister D)→ℂ) (M:ℝ) (hM:∀c,‖F c‖≤M) (t:ℝ) (ht:0≤t) (hsmall:(16*(∑i∈D,p i))*t≤1/2) (u:(ASEPFiniteRangeMarkedState D)):
    ‖(asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (asepFiniteRangeMarkedCountSup D F M hM)).1 u-F u.2-(t:ℂ)*asepFiniteRangeMarkedCountOnlyGenerator D p F u‖≤
      2*M*((16*(∑i∈D,p i))*t)^2:=by
  let G:=asepFiniteRangeMarkedCountSup D F M hM
  let E:=asepFiniteRangeMarkedBoundedEval D u
  have H:=(E.continuous.tendsto _).comp (asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht G)
  have H1:Tendsto (fun n:ℕ=>asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t G.1 u) atTop (𝓝 ((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht G).1 u)):=H
  have H2:Tendsto (fun n:ℕ=>asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t G.1 u-F u.2-(t:ℂ)*asepFiniteRangeMarkedCountOnlyGenerator D p F u) atTop (𝓝 ((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht G).1 u-F u.2-(t:ℂ)*asepFiniteRangeMarkedCountOnlyGenerator D p F u)):=(H1.sub tendsto_const_nhds).sub tendsto_const_nhds
  have HH:=H2.norm
  apply le_of_tendsto HH
  apply Eventually.of_forall
  intro n
  change ‖asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t G.1 u-F u.2-(t:ℂ)*asepFiniteRangeMarkedCountOnlyGenerator D p F u‖≤_
  rw [asepFiniteRangeMarkedBoundedFiniteSemigroupApply]
  have H:=asepFiniteRangeMarkedSmallSupportPoissonTaylorError D p hp (asepFiniteRangeArrowSquareCutoff n) ∅ (by simp)
    (fun z=>F z.2) (fun _ _ _ _=>rfl) M (fun z=>hM z.2) t ht hsmall u
  rw [asepFiniteRangeMarkedCountOnlyFiniteGenerator] at H
  exact H

theorem asepFiniteRangeMarkedCountTruncExpectationTaylorError (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (m:ℕ)
    (t:ℝ) (ht:0≤t) (hsmall:(16*(∑i∈D,p i))*t≤1/2) (u:(ASEPFiniteRangeMarkedState D)):
    ‖(∫z,asepFiniteRangeMarkedCountTrunc D i m z.2 ∂asepFiniteRangeMarkedTransitionMeasure D p hp t ht u)-
      asepFiniteRangeMarkedCountTrunc D i m u.2-(t:ℂ)*(if u.2 i<m∧asepFiniteRangeArrowGate (i.val,none) u.1=true then (p i.val:ℂ) else 0)‖≤
      2*(m:ℝ)*((16*(∑i∈D,p i))*t)^2:=by
  let F:=asepFiniteRangeMarkedCountTrunc D i m
  let G:=asepFiniteRangeMarkedCountSup D F m (asepFiniteRangeMarkedCountTruncBound D i m)
  have H:=asepFiniteRangeMarkedTransitionSupIntegral D p hp t ht u G
  change (∫z,F z.2 ∂asepFiniteRangeMarkedTransitionMeasure D p hp t ht u)=(asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht G).1 u at H
  change ‖(∫z,F z.2 ∂asepFiniteRangeMarkedTransitionMeasure D p hp t ht u)-F u.2-(t:ℂ)*(if u.2 i<m∧asepFiniteRangeArrowGate (i.val,none) u.1=true then (p i.val:ℂ) else 0)‖≤2*(m:ℝ)*((16*(∑j∈D,p j))*t)^2
  rw [H,←asepFiniteRangeMarkedCountTruncGenerator D p i m u]
  exact asepFiniteRangeMarkedCountOnlySemigroupTaylorError D p hp F m (asepFiniteRangeMarkedCountTruncBound D i m) t ht hsmall u

#print axioms asepFiniteRangeMarkedCountOnlySemigroupTaylorError
#print axioms asepFiniteRangeMarkedCountTruncExpectationTaylorError
end
end ASEPTwoPin

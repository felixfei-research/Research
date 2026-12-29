import ASEPActualPalmMarkedCountSup
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 300000

theorem actualPalmMarkedCountOnlySemigroupTaylorError (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (F:ActualPalmCountRegister→ℂ) (M:ℝ) (hM:∀c,‖F c‖≤M) (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i:Fin 4,p i))*t≤1/2) (u:ActualPalmMarkedState):
    ‖(actualPalmMarkedInfiniteSupSemigroup p hp t ht (actualPalmMarkedCountSup F M hM)).1 u-F u.2-(t:ℂ)*actualPalmMarkedCountOnlyGenerator p F u‖≤
      2*M*((8*(∑i:Fin 4,p i))*t)^2:=by
  let G:=actualPalmMarkedCountSup F M hM
  let E:=actualPalmMarkedBoundedEval u
  have H:=(E.continuous.tendsto _).comp (actualPalmMarkedInfiniteSupStepLimit p hp t ht G)
  have H1:Tendsto (fun n:ℕ=>actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t G.1 u) atTop (𝓝 ((actualPalmMarkedInfiniteSupSemigroup p hp t ht G).1 u)):=H
  have H2:Tendsto (fun n:ℕ=>actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t G.1 u-F u.2-(t:ℂ)*actualPalmMarkedCountOnlyGenerator p F u) atTop (𝓝 ((actualPalmMarkedInfiniteSupSemigroup p hp t ht G).1 u-F u.2-(t:ℂ)*actualPalmMarkedCountOnlyGenerator p F u)):=(H1.sub tendsto_const_nhds).sub tendsto_const_nhds
  have HH:=H2.norm
  apply le_of_tendsto HH
  apply Eventually.of_forall
  intro n
  change ‖actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t G.1 u-F u.2-(t:ℂ)*actualPalmMarkedCountOnlyGenerator p F u‖≤_
  rw [actualPalmMarkedBoundedFiniteSemigroupApply]
  exact actualPalmMarkedCountOnlyPoissonTaylorError p hp _ F M hM t ht hsmall u

theorem actualPalmMarkedCountTruncExpectationTaylorError (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4) (m:ℕ)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i:Fin 4,p i))*t≤1/2) (u:ActualPalmMarkedState):
    ‖(∫z,actualPalmMarkedCountTrunc i m z.2 ∂actualPalmMarkedTransitionMeasure p hp t ht u)-
      actualPalmMarkedCountTrunc i m u.2-(t:ℂ)*(if u.2 i<m∧actualPalmArrowGate (i,none) u.1=true then (p i:ℂ) else 0)‖≤
      2*(m:ℝ)*((8*(∑i:Fin 4,p i))*t)^2:=by
  let F:=actualPalmMarkedCountTrunc i m
  let G:=actualPalmMarkedCountSup F m (actualPalmMarkedCountTruncBound i m)
  have H:=actualPalmMarkedTransitionSupIntegral p hp t ht u G
  change (∫z,F z.2 ∂actualPalmMarkedTransitionMeasure p hp t ht u)=(actualPalmMarkedInfiniteSupSemigroup p hp t ht G).1 u at H
  change ‖(∫z,F z.2 ∂actualPalmMarkedTransitionMeasure p hp t ht u)-F u.2-(t:ℂ)*(if u.2 i<m∧actualPalmArrowGate (i,none) u.1=true then (p i:ℂ) else 0)‖≤2*(m:ℝ)*((8*(∑j:Fin 4,p j))*t)^2
  rw [H,←actualPalmMarkedCountTruncGenerator p i m u]
  exact actualPalmMarkedCountOnlySemigroupTaylorError p hp F m (actualPalmMarkedCountTruncBound i m) t ht hsmall u

#print axioms actualPalmMarkedCountOnlySemigroupTaylorError
#print axioms actualPalmMarkedCountTruncExpectationTaylorError
end
end ASEPTwoPin

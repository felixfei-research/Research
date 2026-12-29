import ASEPActualPalmCloudRealObservableProjection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmTaggedResidualPathMaximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    ∃C:ℝ,0<C∧∀T:NNReal,∀ε:ℝ,0<ε→
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)
        {a|∃t:NNReal,t≤T∧ε < |actualPalmCloudEnvAdditive ρ hρ hρ1
        (actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv) t a| }≤
        ENNReal.ofReal (128*(T:ℝ)*C^2/ε^2):=by
  obtain ⟨C,hC,H⟩:=actualPalmResidualSymmetricGraphDual ρ hρ hρ1 p hp hpos hx hy k hv
  refine ⟨C,hC,fun T ε hε=>?_⟩
  simpa only [actualPalmCloudEnvAdditiveRealProjection] using actualPalmRealProjectedSymmetricDualMaximal ρ hρ hρ1 p hp hpos _ C H T ε hε

theorem actualPalmTaggedResidualPathErrorMaximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0) (C:ℝ) (hC:0<C):
    ∀ᶠ lam:ℝ in nhdsWithin 0 (Ioi 0),∀T:NNReal,∀ε:ℝ,0<ε→
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)
        {a|∃t:NNReal,t≤T∧ε < |actualPalmCloudEnvAdditive ρ hρ hρ1
        (actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k-
         actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv) t a| }≤
        ENNReal.ofReal (128*(T:ℝ)*C^2/ε^2):=by
  filter_upwards [actualPalmTaggedResidualLimitTrueUnit ρ hρ hρ1 p hp hpos hx hy k hv C hC] with lam H
  intro T ε hε
  simpa only [actualPalmCloudEnvAdditiveRealProjection] using actualPalmRealProjectedSymmetricDualMaximal ρ hρ hρ1 p hp hpos _ C
    (actualPalmForwardDualToSymmetric ρ hρ hρ1 p hp hpos _ C hC H) T ε hε


#print axioms actualPalmTaggedResidualPathMaximal
#print axioms actualPalmTaggedResidualPathErrorMaximal
end
end ASEPTwoPin

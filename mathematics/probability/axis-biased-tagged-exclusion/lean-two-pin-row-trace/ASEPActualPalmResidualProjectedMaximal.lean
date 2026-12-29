import ASEPActualPalmGraphRealDualProjection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmForwardDualToSymmetric (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (b:GlobalCloudL2) (C:ℝ) (hC:0<C)
    (H:∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      actualPalmGraphEnergy a≤1→‖inner ℂ a.1 b‖<C):
    ∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure→
      ‖inner ℂ a.1 b‖^2≤C^2*actualPalmGraphEnergy a:=by
  let s:=actualPalmSymmetricRate p
  have hs:=actualPalmSymmetricRateNonneg p hp
  have hspos:0<∑i:Fin 4,s i:=by unfold s;rw [actualPalmSymmetricRateSum];exact hpos
  intro a ha
  apply actualPalmClosedGraphDualBound ρ hρ hρ1 s hs hspos b C _ a ha
  intro V g hg
  let q:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ p V g hg)
  have hq:q∈(actualPalmCylinderGraph ρ p).topologicalClosure:=
    (actualPalmCylinderGraph ρ p).le_topologicalClosure (Submodule.subset_span ⟨V,g,hg,rfl⟩)
  have hE:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos q hq
  have hD:=actualPalmGraphUnitDualSquared ρ p b C hC H q hq hE
  change ‖inner ℂ q.1 b‖^2≤C^2*actualPalmGraphEnergy (actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ s V g hg)
  rw [actualPalmCylinderSymmetricTrueEnergy]
  exact hD

theorem actualPalmRealProjectedSymmetricDualMaximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (C:ℝ)
    (hC:∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure→
      ‖inner ℂ a.1 f‖^2≤C^2*actualPalmGraphEnergy a)
    (T:NNReal) (ε:ℝ) (hε:0<ε):
    (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤T∧ε < |actualPalmCloudEnvAdditive ρ hρ hρ1 (actualPalmRealLp f) t a| }≤
      ENNReal.ofReal (128*(T:ℝ)*C^2/ε^2):=by
  let s:=actualPalmSymmetricRate p
  have hs:=actualPalmSymmetricRateNonneg p hp
  have hspos:0<∑i:Fin 4,s i:=by unfold s;rw [actualPalmSymmetricRateSum];exact hpos
  have H:=actualPalmCloudEnergyDualAdditiveMaximal ρ hρ hρ1 p hp hpos (actualPalmRealLp f)
    (actualPalmRealLpIdempotent f) (Real.sqrt 2*C) (fun a ha=>by
       rw [mul_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
       exact actualPalmRealGraphDualBound ρ hρ hρ1 s hs hspos f C hC a ha) T ε hε
  convert H using 2
  rw [mul_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
  ring

theorem actualPalmTaggedResidualProjectedMaximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    ∃C:ℝ,0<C∧∀T:NNReal,∀ε:ℝ,0<ε→
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)
        {a|∃t:NNReal,t≤T∧ε < |actualPalmCloudEnvAdditive ρ hρ hρ1
        (actualPalmRealLp (actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv)) t a| }≤
        ENNReal.ofReal (128*(T:ℝ)*C^2/ε^2):=by
  obtain ⟨C,hC,H⟩:=actualPalmResidualSymmetricGraphDual ρ hρ hρ1 p hp hpos hx hy k hv
  exact ⟨C,hC,fun T ε hε=>actualPalmRealProjectedSymmetricDualMaximal ρ hρ hρ1 p hp hpos _ C H T ε hε⟩

theorem actualPalmTaggedResidualProjectedErrorMaximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0) (C:ℝ) (hC:0<C):
    ∀ᶠ lam:ℝ in nhdsWithin 0 (Ioi 0),∀T:NNReal,∀ε:ℝ,0<ε→
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)
        {a|∃t:NNReal,t≤T∧ε < |actualPalmCloudEnvAdditive ρ hρ hρ1
        (actualPalmRealLp (actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k-
         actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv)) t a| }≤
        ENNReal.ofReal (128*(T:ℝ)*C^2/ε^2):=by
  filter_upwards [actualPalmTaggedResidualLimitTrueUnit ρ hρ hρ1 p hp hpos hx hy k hv C hC] with lam H
  intro T ε hε
  exact actualPalmRealProjectedSymmetricDualMaximal ρ hρ hρ1 p hp hpos _ C
    (actualPalmForwardDualToSymmetric ρ hρ hρ1 p hp hpos _ C hC H) T ε hε

#print axioms actualPalmForwardDualToSymmetric
#print axioms actualPalmRealProjectedSymmetricDualMaximal
#print axioms actualPalmTaggedResidualProjectedMaximal
#print axioms actualPalmTaggedResidualProjectedErrorMaximal
end
end ASEPTwoPin

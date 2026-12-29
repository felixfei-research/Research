import ASEPActualPalmResidualProjectedMaximal
import ASEPActualPalmSymmetricResidualCylinderApproximation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmTaggedResidualSymmetricPathApproximation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (hx:0<p 0+p 1) (hy:0<p 2+p 3) (k:Fin 2)
    (hv:∃i,actualPalmTaggedVelocity p i≠0) (δ:ℝ) (hδ:0<δ):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let b:=actualPalmRealLp (actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv)
    ∃V:Finset Site,∃g:Finset Site→ℂ,∃hg:∀B,¬B⊆V→g B=0,
      (∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) ∧
      ∀T:NNReal,∀ε:ℝ,0<ε→μ {a|∃t:NNReal,t≤T∧ε <
        |actualPalmCloudEnvAdditive ρ hρ hρ1 b t a-actualPalmSymmetricCylinderAdditive ρ p V g t a|}
        ≤ENNReal.ofReal (128*(T:ℝ)*δ^2/ε^2):=by
  intro μ b
  let s:=actualPalmSymmetricRate p
  let f:=actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv
  obtain ⟨V,g,hg,herr,hD⟩:=actualPalmSymmetricResidualCylinderApproximation ρ hρ hρ1 p hp hpos hx hy k hv δ hδ
  let g' := actualPalmRealCoeffMap ∘ g
  let hg' := actualPalmCylinderRealCoeffSupport V g hg
  refine ⟨V,g',hg',?_,?_⟩
  · intro η
    unfold g'
    rw [actualPalmCylinderRealCoeffEval]
    simp [actualPalmRealCoeffMap]
  let q:=actualPalmCylinderGeneratorLp ρ s V g hg
  let B:=f+q
  have hs:=actualPalmSymmetricRateNonneg p hp
  have hspos:0<∑i:Fin 4,s i:=by unfold s;rw [actualPalmSymmetricRateSum];exact hpos
  have hSym:∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ s).topologicalClosure→
    ‖inner ℂ a.1 B‖^2≤δ^2*actualPalmGraphEnergy a:=by
    intro a ha
    apply actualPalmClosedGraphDualBound ρ hρ hρ1 s hs hspos B δ _ a ha
    intro W u hu
    let P:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp W u hu,actualPalmCylinderGeneratorLp ρ p W u hu)
    have hP:P∈(actualPalmCylinderGraph ρ p).topologicalClosure:=
      (actualPalmCylinderGraph ρ p).le_topologicalClosure (Submodule.subset_span ⟨W,u,hu,rfl⟩)
    have H:=hD P hP
    change ‖inner ℂ P.1 B‖^2≤δ^2*actualPalmGraphEnergy (actualPalmCylinderLp W u hu,actualPalmCylinderGeneratorLp ρ s W u hu)
    rw [actualPalmCylinderSymmetricTrueEnergy]
    exact H
  let G:=actualPalmEnvGeneratorObs ρ s V g'
  let q':=actualPalmSupClosureL2Map ρ hρ hρ1 G
  have hq':q'=actualPalmRealLp q:=by
    unfold q' G q
    rw [actualPalmEnvGeneratorObsL2 ρ hρ hρ1 s V g' hg',
      actualPalmRealLpCylinderGenerator ρ hρ hρ1]
  have hB:actualPalmRealLp B-q'=b:=by
    have H:=actualPalmRealLpSub B q
    rw [show B-q=f by simp [B]] at H
    rw [hq']
    exact H.symm
  have hEq:∀ᵐa ∂μ,∀t:NNReal,
      actualPalmCloudEnvAdditive ρ hρ hρ1 b t a-actualPalmSymmetricCylinderAdditive ρ p V g' t a=
      actualPalmCloudEnvAdditive ρ hρ hρ1 (actualPalmRealLp B) t a:=by
    filter_upwards [actualPalmCloudEnvAdditiveSubAllAE ρ hρ hρ1 p hp hpos (actualPalmRealLp B) q',
      actualPalmCloudEnvAdditiveSupAllAE ρ hρ hρ1 p hp hpos G] with a ha hb
    rw [hB] at ha
    intro t
    rw [ha t,hb t]
    change _-(-actualPalmEnvObsAdditive G t a)=_
    ring
  intro T ε hε
  apply (measure_mono_ae (show ∀ᵐa ∂μ,
    a∈{a|∃t:NNReal,t≤T∧ε < |actualPalmCloudEnvAdditive ρ hρ hρ1 b t a-actualPalmSymmetricCylinderAdditive ρ p V g' t a|}→
    a∈{a|∃t:NNReal,t≤T∧ε < |actualPalmCloudEnvAdditive ρ hρ hρ1 (actualPalmRealLp B) t a|} from by
      filter_upwards [hEq] with a ha he
      obtain ⟨t,ht,hε'⟩:=he
      exact ⟨t,ht,by rwa [←ha t]⟩)).trans
  exact actualPalmRealProjectedSymmetricDualMaximal ρ hρ hρ1 p hp hpos B δ hSym T ε hε

#print axioms actualPalmTaggedResidualSymmetricPathApproximation
end
end ASEPTwoPin

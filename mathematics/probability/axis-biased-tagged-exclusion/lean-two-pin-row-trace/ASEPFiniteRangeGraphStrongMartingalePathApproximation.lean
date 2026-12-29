import ASEPFiniteRangeCloudGraphMartingaleCylinderIdentity
import ASEPFiniteRangeGraphStrongCylinderApprox
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeGraphStrongMartingalePathApproximation (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (Q:ℕ→GlobalCloudL2×GlobalCloudL2) (hQ:∀n,Q n∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (u:ASEPFiniteRangeArrowL2 D) (b:GlobalCloudL2)
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos (Q n) (hQ n)) atTop (𝓝 u))
    (hL:Tendsto (fun n=>(Q n).2) atTop (𝓝 b)) (δ:ℝ) (hδ:0<δ):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let M:=fun n=>asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos (Q n)
      (hQ n)
    ∃V:Finset Site,∃g:Finset Site→ℂ,∃hg:∀B,¬B⊆V→g B=0,
      (∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) ∧
      ∀ᶠn:ℕ in atTop,∀T:NNReal,∀ε:ℝ,0<ε→
        μ {a|∃t:NNReal,t≤T∧ε < |M n t a-asepFiniteRangeMarkedEnvMartingale D ρ p V g t a|}
        ≤ENNReal.ofReal ((T:ℝ)*δ/ε^2):=by
  intro μ M
  obtain ⟨V,g,hg,H⟩:=asepFiniteRangeGraphStrongCylinderApprox D hD ρ hρ hρ1 p hp hpos Q hQ u b hU hL δ hδ
  let r:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,asepFiniteRangeCylinderGeneratorLp ρ D p V g hg)
  let hr:=(asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg).2
  let g' := actualPalmRealCoeffMap ∘ g
  let hg' := actualPalmCylinderRealCoeffSupport V g hg
  refine ⟨V,g',hg',?_,?_⟩
  · intro η
    unfold g'
    rw [actualPalmCylinderRealCoeffEval]
    simp [actualPalmRealCoeffMap]
  have hr':actualPalmRealGraphPair r=(actualPalmCylinderLp V g' hg',asepFiniteRangeCylinderGeneratorLp ρ D p V g' hg'):=by
    unfold r actualPalmRealGraphPair
    rw [actualPalmRealLpCylinder,asepFiniteRangeRealLpCylinderGenerator D ρ hρ hρ1]
  have hM:∀ᵐa∂μ,∀t:NNReal,
      asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos r hr t a=asepFiniteRangeMarkedEnvMartingale D ρ p V g' t a:=by
    have H:=asepFiniteRangeCloudGraphMartingaleProjectionAE D hD ρ hρ hρ1 p hp hpos r hr
    dsimp only at H
    let F:=fun z:(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure=>asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos z.1 z.2
    let q':(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure:=⟨actualPalmRealGraphPair r,asepFiniteRangeRealGraphPairClosed D hD ρ hρ hρ1 p hp hpos r hr⟩
    let r':(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure:=asepFiniteRangeMarkedCylinderGraphVector D ρ p V g' hg'
    have he:q'=r':=Subtype.ext hr'
    change ∀ᵐa∂μ,∀t:NNReal,F q' t a=asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos r hr t a at H
    rw [he] at H
    filter_upwards [H,asepFiniteRangeCloudGraphMartingaleCylinderIdentity D hD ρ hρ hρ1 p hp hpos V g' hg'] with a ha hb
    intro t
    exact (ha t).symm.trans (hb t)
  filter_upwards [H] with n hn
  intro T ε hε
  have hE:2*actualPalmGraphEnergy (Q n-r)≤δ:=by
    change 32*actualPalmGraphEnergy (Q n-r)+4*‖(Q n).2-r.2‖^2≤δ at hn
    have H:=neg_nonneg.mpr (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD p hp hpos (Q n-r) (Submodule.sub_mem _ (hQ n) hr))
    linarith [sq_nonneg ‖(Q n).2-r.2‖]
  apply (measure_mono_ae (show ∀ᵐa∂μ,
    a∈{a|∃t:NNReal,t≤T∧ε < |M n t a-asepFiniteRangeMarkedEnvMartingale D ρ p V g' t a|}→
    a∈{a|∃t:NNReal,t≤T∧ε < |M n t a-asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos r hr t a|} from by
      filter_upwards [hM] with a ha he
      obtain ⟨t,ht,hε'⟩:=he
      exact ⟨t,ht,by rwa [ha t]⟩)).trans
  apply (asepFiniteRangeCloudGraphMartingaleSubMaximal D hD ρ hρ hρ1 p hp hpos (Q n) r (hQ n) hr T ε hε).trans
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _=(T:ℝ)*(2*actualPalmGraphEnergy (Q n-r)):=by ring
    _≤_:=mul_le_mul_of_nonneg_left hE T.2

#print axioms asepFiniteRangeGraphStrongMartingalePathApproximation
end
end ASEPTwoPin

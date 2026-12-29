import ASEPFiniteRangeMarkedWeightedMixedArrowCovariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section

def asepFiniteRangeMarkedWeightedRawMartingale (D:Finset Site) (p:Site→ℝ) (k:{z:Site // z∈D}→ℝ) (T:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  ∑i:{z:Site // z∈D},(k i:ℝ)*asepFiniteRangeMarkedCompensatedCount D p i T a

theorem asepFiniteRangeMarkedWeightedMixedArrowEnergy (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let q:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hG,asepFiniteRangeCylinderGeneratorLp ρ D p V g hG)
    let hq:q∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure:=
      (asepFiniteRangeCylinderGraph ρ D p).le_topologicalClosure (Submodule.subset_span ⟨V,g,hG,rfl⟩)
    (∫a,asepFiniteRangeMarkedWeightedRawMartingale D p k T a*asepFiniteRangeMarkedEnvMartingale D ρ p V g T a ∂μ)=
      (T:ℝ)*(inner ℂ (asepFiniteRangeWeightedRawTagArrowField ρ D p k) (asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos q hq)).re:=by
  dsimp only
  rw [asepFiniteRangeWeightedRawTagGradientInner D hD ρ hρ hρ1 p hp hpos k V g hG]
  unfold asepFiniteRangeMarkedWeightedRawMartingale
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [integral_finset_sum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul,asepFiniteRangeMarkedMixedMartingaleExactEnergy D hD ρ hρ hρ1 p hp hpos i V g hG hReal T]
    ring
  · intro i _
    exact ((asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i T).integrable_mul
      (asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g T)).const_mul _

#print axioms asepFiniteRangeMarkedWeightedMixedArrowEnergy
end
end ASEPTwoPin

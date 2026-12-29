import ASEPFiniteRangeMarkedEnvironmentIncrementEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedEnvMartingaleUniformEnergyIncrementError (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (ε:ℝ) (hε:0<ε):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let f:=actualPalmCylinderLp V g hG
    let Lf:=asepFiniteRangeCylinderGeneratorLp ρ D p V g hG
    let A:= -2*(inner ℂ f Lf).re
    ∃K:ℝ,0≤K∧∀s d:NNReal,
      |(∫a,(asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a)^2 ∂μ)-A*(d:ℝ)|≤ε * |A| *(d:ℝ)+K*(d:ℝ)^2:=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  let f:=actualPalmCylinderLp V g hG
  let Lf:=asepFiniteRangeCylinderGeneratorLp ρ D p V g hG
  let A:= -2*(inner ℂ f Lf).re
  let M:=actualPalmCylinderUniformBound ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeCylinderSupport D (asepFiniteRangeCylinderSupport D V))
    (asepFiniteRangeCylinderGenerator ρ D p (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g))
  have hM:0≤M:=(norm_nonneg _).trans (actualPalmCylinderUniformBoundEval ρ (Real.sqrt (ρ*(1-ρ))) _ _ (fun _=>false))
  let C:=‖f‖*M
  have hC:0≤C:=mul_nonneg (norm_nonneg _) hM
  let K:=(ε+1)*C+(1+ε⁻¹)*‖G‖^2
  refine ⟨K,by positivity,?_⟩
  intro s d
  let X:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(F.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re
  let Q:=∫a,(X a)^2 ∂μ
  let E:=∫a,(asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a)^2 ∂μ
  have H1:=asepFiniteRangeMarkedEnvDynkinIncrementSquareError D hD ρ hρ hρ1 p hp hpos V g s d ε hε
  change |E-Q|≤ε*Q+(1+ε⁻¹)*(d:ℝ)^2*‖G‖^2 at H1
  have H2:=asepFiniteRangeMarkedEnvCylinderEndpointEnergyError D hD ρ hρ hρ1 p hp hpos V g hG hReal s d
  change |Q-A*(d:ℝ)|≤C*(d:ℝ)^2 at H2
  have HD:Q≤|A| *(d:ℝ)+C*(d:ℝ)^2:=by
    have H:=le_abs_self (Q-A*(d:ℝ))
    have HA:=mul_le_mul_of_nonneg_right (le_abs_self A) (show 0≤(d:ℝ) from d.2)
    linarith
  change |E-A*(d:ℝ)|≤ε * |A| *(d:ℝ)+K*(d:ℝ)^2
  calc
    _≤|E-Q|+|Q-A*(d:ℝ)|:=abs_sub_le _ _ _
    _≤ε*Q+(1+ε⁻¹)*(d:ℝ)^2*‖G‖^2+C*(d:ℝ)^2:=add_le_add H1 H2
    _≤_:=by
      have HH:=mul_le_mul_of_nonneg_left HD hε.le
      unfold K
      nlinarith

theorem asepFiniteRangeMarkedEnvMartingaleEnergyGridError (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (ε:ℝ) (hε:0<ε):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let f:=actualPalmCylinderLp V g hG
    let Lf:=asepFiniteRangeCylinderGeneratorLp ρ D p V g hG
    let A:= -2*(inner ℂ f Lf).re
    ∃K:ℝ,0≤K∧∀n:ℕ,∀d:NNReal,
      |(∫a,(asepFiniteRangeMarkedEnvMartingale D ρ p V g ((n:NNReal)*d) a)^2 ∂μ)-A*(n:ℝ)*(d:ℝ)|≤
      ε * |A| *(n:ℝ)*(d:ℝ)+K*(n:ℝ)*(d:ℝ)^2:=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let A:ℝ:= -2*(inner ℂ (actualPalmCylinderLp V g hG) (asepFiniteRangeCylinderGeneratorLp ρ D p V g hG)).re
  let M:=asepFiniteRangeMarkedEnvMartingale D ρ p V g
  obtain ⟨K,hK,HK⟩:=asepFiniteRangeMarkedEnvMartingaleUniformEnergyIncrementError D hD ρ hρ hρ1 p hp hpos V g hG hReal ε hε
  refine ⟨K,hK,?_⟩
  intro n d
  induction n with
  | zero =>
      simp [asepFiniteRangeMarkedEnvMartingale,asepFiniteRangeMarkedAdaptedSupIntegral]
  | succ n ih =>
      rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul,asepFiniteRangeMarkedEnvMartingaleEnergyAdd D ρ hρ hρ1 p hp hpos V g hG]
      let s:NNReal:=(n:NNReal)*d
      let E:=∫a,M s a^2 ∂μ
      let I:=∫a,asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a^2 ∂μ
      have H:=HK s d
      change |I-A*(d:ℝ)|≤ε * |A| *(d:ℝ)+K*(d:ℝ)^2 at H
      change |E+I-A*((n:ℝ)+1)*(d:ℝ)|≤_
      have he:E+I-A*((n:ℝ)+1)*(d:ℝ)=(E-A*(n:ℝ)*(d:ℝ))+(I-A*(d:ℝ)):=by ring
      rw [he]
      have HI:=add_le_add ih H
      apply (abs_add_le _ _).trans
      exact HI.trans_eq (by ring)

#print axioms asepFiniteRangeMarkedEnvMartingaleUniformEnergyIncrementError
#print axioms asepFiniteRangeMarkedEnvMartingaleEnergyGridError
end
end ASEPTwoPin

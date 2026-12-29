import ASEPActualPalmMarkedEnvironmentIncrementEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedEnvMartingaleUniformEnergyIncrementError (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (ε:ℝ) (hε:0<ε):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let f:=actualPalmCylinderLp V g hG
    let Lf:=actualPalmCylinderGeneratorLp ρ p V g hG
    let A:= -2*(inner ℂ f Lf).re
    ∃K:ℝ,0≤K∧∀s d:NNReal,
      |(∫a,(actualPalmMarkedEnvDynkinIncrement ρ p V g s d a)^2 ∂μ)-A*(d:ℝ)|≤ε * |A| *(d:ℝ)+K*(d:ℝ)^2:=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  let f:=actualPalmCylinderLp V g hG
  let Lf:=actualPalmCylinderGeneratorLp ρ p V g hG
  let A:= -2*(inner ℂ f Lf).re
  let M:=actualPalmCylinderUniformBound ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmCylinderSupport (actualPalmCylinderSupport V))
    (actualPalmCylinderGenerator ρ p (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g))
  have hM:0≤M:=(norm_nonneg _).trans (actualPalmCylinderUniformBoundEval ρ (Real.sqrt (ρ*(1-ρ))) _ _ (fun _=>false))
  let C:=‖f‖*M
  have hC:0≤C:=mul_nonneg (norm_nonneg _) hM
  let K:=(ε+1)*C+(1+ε⁻¹)*‖G‖^2
  refine ⟨K,by positivity,?_⟩
  intro s d
  let X:=fun a:ActualPalmMarkedRealTimePath=>(F.1 (actualPalmMarkedJointRegularization a (s+d))).re-(F.1 (actualPalmMarkedJointRegularization a s)).re
  let D:=∫a,(X a)^2 ∂μ
  let E:=∫a,(actualPalmMarkedEnvDynkinIncrement ρ p V g s d a)^2 ∂μ
  have H1:=actualPalmMarkedEnvDynkinIncrementSquareError ρ hρ hρ1 p hp hpos V g s d ε hε
  change |E-D|≤ε*D+(1+ε⁻¹)*(d:ℝ)^2*‖G‖^2 at H1
  have H2:=actualPalmMarkedEnvCylinderEndpointEnergyError ρ hρ hρ1 p hp hpos V g hG hReal s d
  change |D-A*(d:ℝ)|≤C*(d:ℝ)^2 at H2
  have HD:D≤|A| *(d:ℝ)+C*(d:ℝ)^2:=by
    have H:=le_abs_self (D-A*(d:ℝ))
    have HA:=mul_le_mul_of_nonneg_right (le_abs_self A) (show 0≤(d:ℝ) from d.2)
    linarith
  change |E-A*(d:ℝ)|≤ε * |A| *(d:ℝ)+K*(d:ℝ)^2
  calc
    _≤|E-D|+|D-A*(d:ℝ)|:=abs_sub_le _ _ _
    _≤ε*D+(1+ε⁻¹)*(d:ℝ)^2*‖G‖^2+C*(d:ℝ)^2:=add_le_add H1 H2
    _≤_:=by
      have HH:=mul_le_mul_of_nonneg_left HD hε.le
      unfold K
      nlinarith

theorem actualPalmMarkedEnvMartingaleEnergyGridError (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (ε:ℝ) (hε:0<ε):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let f:=actualPalmCylinderLp V g hG
    let Lf:=actualPalmCylinderGeneratorLp ρ p V g hG
    let A:= -2*(inner ℂ f Lf).re
    ∃K:ℝ,0≤K∧∀n:ℕ,∀d:NNReal,
      |(∫a,(actualPalmMarkedEnvMartingale ρ p V g ((n:NNReal)*d) a)^2 ∂μ)-A*(n:ℝ)*(d:ℝ)|≤
      ε * |A| *(n:ℝ)*(d:ℝ)+K*(n:ℝ)*(d:ℝ)^2:=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let A:ℝ:= -2*(inner ℂ (actualPalmCylinderLp V g hG) (actualPalmCylinderGeneratorLp ρ p V g hG)).re
  let M:=actualPalmMarkedEnvMartingale ρ p V g
  obtain ⟨K,hK,HK⟩:=actualPalmMarkedEnvMartingaleUniformEnergyIncrementError ρ hρ hρ1 p hp hpos V g hG hReal ε hε
  refine ⟨K,hK,?_⟩
  intro n d
  induction n with
  | zero =>
      simp [actualPalmMarkedEnvMartingale,actualPalmMarkedAdaptedSupIntegral]
  | succ n ih =>
      rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul,actualPalmMarkedEnvMartingaleEnergyAdd ρ hρ hρ1 p hp hpos V g hG]
      let s:NNReal:=(n:NNReal)*d
      let E:=∫a,M s a^2 ∂μ
      let I:=∫a,actualPalmMarkedEnvDynkinIncrement ρ p V g s d a^2 ∂μ
      have H:=HK s d
      change |I-A*(d:ℝ)|≤ε * |A| *(d:ℝ)+K*(d:ℝ)^2 at H
      change |E+I-A*((n:ℝ)+1)*(d:ℝ)|≤_
      have he:E+I-A*((n:ℝ)+1)*(d:ℝ)=(E-A*(n:ℝ)*(d:ℝ))+(I-A*(d:ℝ)):=by ring
      rw [he]
      have HI:=add_le_add ih H
      apply (abs_add_le _ _).trans
      exact HI.trans_eq (by ring)

#print axioms actualPalmMarkedEnvMartingaleUniformEnergyIncrementError
#print axioms actualPalmMarkedEnvMartingaleEnergyGridError
end
end ASEPTwoPin

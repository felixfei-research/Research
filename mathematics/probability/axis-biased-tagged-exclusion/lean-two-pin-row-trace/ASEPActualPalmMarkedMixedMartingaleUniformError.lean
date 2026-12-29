import ASEPActualPalmMarkedMixedCompensatorError
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmPhysicalMixedTagMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (i:Fin 4) (V:Finset Site) (g:Finset Site→ℂ):ℝ:=
  ∫η,actualPalmTagGradientReal (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g) p i η ∂actualPalmBernoulliMeasure ρ hρ hρ1

theorem actualPalmMarkedMixedMartingaleUniformError (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (ε:ℝ) (hε:0<ε):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let f:=actualPalmCylinderLp V g hG
    let Lf:=actualPalmCylinderGeneratorLp ρ p V g hG
    let A:= -2*(inner ℂ f Lf).re
    let B:=actualPalmPhysicalMixedTagMean ρ hρ hρ1 p i V g
    ∃K:ℝ,0≤K∧∀s d:NNReal,0<d→(8*(∑i:Fin 4,p i))*(d:ℝ)≤1/2→
      |(∫a,actualPalmMarkedCompensatedIncrement p i s d a*actualPalmMarkedEnvDynkinIncrement ρ p V g s d a ∂μ)-B*(d:ℝ)|≤
        ε * |A| *(d:ℝ)+K*(d:ℝ)^2:=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  let f:=actualPalmCylinderLp V g hG
  let Lf:=actualPalmCylinderGeneratorLp ρ p V g hG
  let A:= -2*(inner ℂ f Lf).re
  let B:=actualPalmPhysicalMixedTagMean ρ hρ hρ1 p i V g
  let M:=actualPalmCylinderUniformBound ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmCylinderSupport (actualPalmCylinderSupport V))
    (actualPalmCylinderGenerator ρ p (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g))
  let Z:=actualPalmCylinderUniformBound ρ (Real.sqrt (ρ*(1-ρ))) V g
  have hM:0≤M:=(norm_nonneg _).trans (actualPalmCylinderUniformBoundEval ρ (Real.sqrt (ρ*(1-ρ))) _ _ (fun _=>false))
  have hZ:0≤Z:=(norm_nonneg _).trans (actualPalmCylinderUniformBoundEval ρ (Real.sqrt (ρ*(1-ρ))) _ _ (fun _=>false))
  let C:=‖f‖*M
  let C':=(p i*(1-ρ))*‖G‖+ε⁻¹*(p i)^2+p i*‖G‖
  let J:=(2*Z)*(actualPalmMarkedTaylorTailConstant V.card+2)*(8*(∑i:Fin 4,p i))^2
  let K:=ε*C+C'+J
  have hC:0≤C:=mul_nonneg (norm_nonneg _) hM
  have hC':0≤C':=add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (hp i) (sub_nonneg.mpr hρ1.le)) (norm_nonneg _))
    (mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg _))) (mul_nonneg (hp i) (norm_nonneg _))
  have hJ:0≤J:=mul_nonneg (mul_nonneg (by positivity) (add_nonneg (actualPalmMarkedTaylorTailConstantNonneg _) (by norm_num))) (sq_nonneg _)
  refine ⟨K,add_nonneg (add_nonneg (mul_nonneg hε.le hC) hC') hJ,?_⟩
  intro s d hd hsmall
  let X:=fun a:ActualPalmMarkedRealTimePath=>(F.1 (actualPalmMarkedJointRegularization a (s+d))).re-(F.1 (actualPalmMarkedJointRegularization a s)).re
  let D:=∫a,X a^2 ∂μ
  let R:=∫a,actualPalmMarkedRawInc i s d a*X a ∂μ
  let E:=∫a,actualPalmMarkedCompensatedIncrement p i s d a*actualPalmMarkedEnvDynkinIncrement ρ p V g s d a ∂μ
  have H1:=actualPalmMarkedMixedCompensatorIntegralError ρ hρ hρ1 p hp hpos i V g s d ε hε
  change |E-R|≤ε*D+C'*(d:ℝ)^2 at H1
  have H2:=actualPalmMarkedEnvCylinderEndpointEnergyError ρ hρ hρ1 p hp hpos V g hG hReal s d
  change |D-A*(d:ℝ)|≤C*(d:ℝ)^2 at H2
  have HD:D≤|A| *(d:ℝ)+C*(d:ℝ)^2:=by
    have H:=le_abs_self (D-A*(d:ℝ))
    have HA:=mul_le_mul_of_nonneg_right (le_abs_self A) (show 0≤(d:ℝ) from d.2)
    linarith
  have H3:=actualPalmMarkedMixedRawEndpointFirstJump ρ hρ hρ1 p hp hpos V
    (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g) (actualPalmCylinderEvalObservableSupport _ _ _ _) Z
    (actualPalmCylinderUniformBoundEval _ _ _ _) i s d hd hsmall
  have he:∀a,X a=(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g (actualPalmMarkedEnvRegularization a (s+d))-
                  actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g (actualPalmMarkedEnvRegularization a s)).re:=by
    intro a
    unfold X F
    rw [actualPalmMarkedEnvCylinderEval,actualPalmMarkedEnvCylinderEval,Complex.sub_re];rfl
  have H3':|R-B*(d:ℝ)|≤J*(d:ℝ)^2:=by
    rw [mul_comm B (d:ℝ)]
    unfold R B actualPalmPhysicalMixedTagMean
    simp_rw [he]
    exact H3.trans_eq (by dsimp [J];ring)
  change |E-B*(d:ℝ)|≤ε * |A| *(d:ℝ)+K*(d:ℝ)^2
  calc
    _≤|E-R|+|R-B*(d:ℝ)|:=abs_sub_le _ _ _
    _≤ε*D+C'*(d:ℝ)^2+J*(d:ℝ)^2:=add_le_add H1 H3'
    _≤_:=by
      have HH:=mul_le_mul_of_nonneg_left HD hε.le
      unfold K
      nlinarith

#print axioms actualPalmMarkedMixedMartingaleUniformError
end
end ASEPTwoPin

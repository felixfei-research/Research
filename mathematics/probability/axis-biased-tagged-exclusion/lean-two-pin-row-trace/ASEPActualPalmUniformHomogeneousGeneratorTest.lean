import ASEPActualPalmUniformHomogeneousNonStripTest
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4500000

theorem actualPalmUniformHomogeneousGeneratorTest (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure) (m:ℕ→ℕ) (hf:∀j,actualDegreeAtMost (m j) (f j).1.1)
    (hB:∀n:ℕ,0<n→∃B:ℝ≥0∞,B≠⊤∧∀j,actualPalmGradeSeminormSq ρ (actualPalmTaggedVelocity p) n (actualCloudDegreeLpRestriction (f j).1.1 n)≤B)
    (E:ℝ≥0∞) (hE:E≠⊤) (hRef:∀j,actualGlobalReferenceExchangeEnergy (f j).1.1≤E)
    (D:ℝ) (hD:0≤D) (hTrue:∀j,actualPalmGraphEnergy (f j).1≤D)
    (n:ℕ) (hn:0<n):
    ActualPalmUniformTestBound n (fun j u=>inner ℂ (actualPalmTotalShiftLaplacian u) (f j).1.2):=by
  let S:=actualPalmTotalShiftLaplacian
  let v:=actualPalmTaggedVelocity p
  let a:=fun u=>actualPalmShiftGradeTestPair ρ hρ hρ1 p hp hpos n u
  let P:=fun j u=>actualPalmNonStripGraphPair ρ hρ hρ1 p (a u) (f j).1
  let M:=fun j u=>inner ℂ (S u) (actualPalmMergedDriftCLM ρ v (f j).1.1)
  let R:=fun j u=>actualStripCyclePair ρ hρ.le hρ1.le (S u) (f j).1.1
  let G:=fun j u=>actualPalmGraphSymmetricPair (a u) (f j).1
  have hP:ActualPalmUniformTestBound n P:=actualPalmUniformHomogeneousNonStripTest ρ hρ hρ1 p hp hpos f m hf hB n hn
  have ha (u:GlobalCloudL2) (hu:∀B,B.card≠n→u B=0):(a u).1=S u:=by change S (actualCloudDegreeLpRestriction u n)=S u;rw [actualCloudDegreeRestrictionSelf n u hu]
  have hM:ActualPalmUniformTestBound n M:=by
    let C:=8*(|ρ*v 0|+|ρ*v 1|)*√((n:ℝ)*E.toReal)
    refine ⟨C,by unfold C;positivity,fun j u hu=>?_⟩
    let z:=actualCloudDegreeLpRestriction (f j).1.1 n
    have hEz:complexExchangeEnergy n z≤E:=by
      unfold z
      rw [actualCloudDegreeLpRestrictionEnergy]
      exact (ENNReal.le_tsum (f:=fun k=>complexExchangeEnergy k (f j).1.1) n).trans (by rw [←actualGlobalReferenceExchangeEnergyRaw];exact hRef j)
    unfold M
    rw [actualPalmMergedDriftHomogeneousTest ρ v (max (m j) n) n (le_max_right _ _) _ _
      (fun B h=>hf j B (by omega)) (actualPalmTotalShiftLaplacianHomogeneous _ _ hu)]
    change ‖inner ℂ (S u) (actualPalmMergedDriftCLM ρ v z)‖≤_
    apply (norm_inner_le_norm _ _).trans
    have hZ:‖actualPalmMergedDriftCLM ρ v z‖≤(|ρ*v 0|+|ρ*v 1|)*√((n:ℝ)*E.toReal):=
      (actualPalmMergedDriftDegreeNorm _ _ _ _ (actualCloudDegreeLpHomogeneous _ _)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hE hEz) (by positivity))) (by positivity))
    exact (mul_le_mul (actualPalmTotalShiftLaplacianNorm u) hZ (norm_nonneg _) (by positivity)).trans_eq (by unfold C;ring)
  let K:ℝ:=324*(actualLocalPermutationWordBound 3:ℝ)+288*actualLocalPermutationWordBound 4
  have hK:0≤K:=by unfold K;positivity
  have hR:ActualPalmUniformTestBound n R:=by
    let C:=K*√(32*(n:ℝ))*8*√E.toReal
    refine ⟨C,by unfold C;positivity,fun j u hu=>?_⟩
    have he:actualGlobalReferenceExchangeEnergy (S u)≤(32*n:ℕ)*ENNReal.ofReal (‖S u‖^2):=by
      rw [actualGlobalReferenceEnergyHomogeneous n _ (actualPalmTotalShiftLaplacianHomogeneous _ _ hu)]
      exact actualPalmReferenceEnergyLeNorm _ _
    have hfin:actualGlobalReferenceExchangeEnergy (S u)≠⊤:=ne_top_of_le_ne_top (by finiteness) he
    have hfin':actualGlobalReferenceExchangeEnergy (f j).1.1≠⊤:=ne_top_of_le_ne_top hE (hRef j)
    have hh:=ENNReal.toReal_mono (by finiteness:(32*n:ℕ)*ENNReal.ofReal (‖S u‖^2)≠⊤) he
    rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (sq_nonneg _)] at hh
    have hh':√(actualGlobalReferenceExchangeEnergy (S u)).toReal≤√(32*(n:ℝ))*‖S u‖:=by
      apply (Real.sqrt_le_sqrt hh).trans_eq
      rw [Nat.cast_mul,Real.sqrt_mul (by positivity),Real.sqrt_sq (norm_nonneg _)]
      norm_num
    apply (actualStripCyclePairSector ρ hρ.le hρ1.le _ _ hfin hfin').2.trans
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hh'.trans (mul_le_mul_of_nonneg_left (actualPalmTotalShiftLaplacianNorm u) (Real.sqrt_nonneg _))) hK)
      (Real.sqrt_le_sqrt (ENNReal.toReal_mono hE (hRef j))) (Real.sqrt_nonneg _) (by positivity)).trans_eq (by unfold C;ring)
  have hG:ActualPalmUniformTestBound n G:=by
    let L:=26*((n+1:ℕ):ℝ)*(∑i:Fin 4,|p i|)
    let C:=√L*8*√D
    have hL:0≤L:=by unfold L;positivity
    refine ⟨C,by unfold C;positivity,fun j u hu=>?_⟩
    have hA:(a u)∈(actualPalmDegreeGraph ρ p n).topologicalClosure:=actualPalmFiniteDegreeGeneratorChoiceGraph _ _ _ _ _ _ _ _ _
    have hA':(a u)∈(actualPalmCylinderGraph ρ p).topologicalClosure:=actualPalmDegreeGraphClosedSubset _ _ _ hA
    have he:actualPalmGraphEnergy (a u)≤L*‖S u‖^2:=by
      unfold actualPalmGraphEnergy
      rw [ha u hu]
      have h:=actualPalmDegreeGraphNormBound ρ hρ hρ1 p hp hpos n (a u) hA
      rw [ha u hu] at h
      have hh:=Complex.abs_re_le_norm (inner ℂ (S u) (a u).2)
      have hb:=norm_inner_le_norm (𝕜:=ℂ) (S u) (a u).2
      have hmul:=mul_le_mul_of_nonneg_left h (norm_nonneg (S u))
      unfold L at *
      nlinarith [neg_abs_le (inner ℂ (S u) (a u).2).re]
    have hSq:=actualPalmGraphSymmetricPairSqBound ρ hρ hρ1 p hp hpos (a u) (f j).1 hA' (f j).2
    have hdiag0:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos (a u) hA'
    have hdiag1:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos (f j).1 (f j).2
    apply (sq_le_sq₀ (norm_nonneg _) (by unfold C;positivity)).1
    change ‖actualPalmGraphSymmetricPair (a u) (f j).1‖^2≤_
    apply hSq.trans
    apply (mul_le_mul he (hTrue j) hdiag1 (by positivity)).trans
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hL,Real.sq_sqrt hD]
    have hh:‖S u‖^2≤(8*‖u‖)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (actualPalmTotalShiftLaplacianNorm u)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hL) hD).trans_eq (by ring)
  have H:=actualPalmUniformTestBoundAdd n _ _ (actualPalmUniformTestBoundAdd n _ _ hP hM)
    (actualPalmUniformTestBoundAdd n _ _ (actualPalmUniformTestBoundScale n R hR ((v 1:ℂ)/2)) hG)
  apply actualPalmUniformTestBoundOfEq _ _ _ _ H
  intro j u hu
  unfold P M R G actualPalmNonStripGraphPair actualPalmGraphSymmetricPair actualPalmGraphSkewPair
  rw [ha u hu]
  change inner ℂ (S u) (f j).1.2=_
  unfold v
  ring

#print axioms actualPalmUniformHomogeneousGeneratorTest
end
end ASEPTwoPin

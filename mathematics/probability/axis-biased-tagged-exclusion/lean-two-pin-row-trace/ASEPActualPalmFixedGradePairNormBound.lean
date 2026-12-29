import ASEPActualPalmCompletedGradeSeminormUniform
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3500000

theorem actualNormLeOfENNRealSqBound (z:ℂ) (A:ℝ≥0∞) (hA:A≠⊤) (x:ℝ) (hx:0≤x)
    (h:ENNReal.ofReal (‖z‖^2)≤A*ENNReal.ofReal (x^2)):
    ‖z‖≤√A.toReal*x:=by
  have H:=ENNReal.toReal_mono (ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] at H
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hx)).1
  rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]
  exact H

theorem actualPalmFixedGradePairNormBound (ρ:ℝ) (v:Fin 2→ℝ) (n k:ℕ)
    (Q:GlobalCloudL2→GlobalCloudL2→ℂ) (hQ:ActualPalmGradePairBound ρ v n k Q) (B:ℝ≥0∞) (hB:B≠⊤):
    ∃C:ℝ,0≤C∧∀u g:GlobalCloudL2,(∀X,X.card≠n→u X=0)→(∀X,X.card≠k→g X=0)→
      (actualPalmGradeSeminormSq ρ v n u≤B→‖Q u g‖≤C*‖g‖):=by
  obtain ⟨A,hA,hQ⟩:=hQ
  let K:ℝ≥0∞:=(32*k:ℕ)+ENNReal.ofReal (((|ρ| *∑j:Fin 2,|v j|)*(8+((k+1:ℕ):ℝ)))^2)
  have hK:K≠⊤:=by unfold K;finiteness
  refine ⟨√(A*B*K).toReal,Real.sqrt_nonneg _,fun u g hu hg hU=>?_⟩
  apply actualNormLeOfENNRealSqBound _ _ (by finiteness) _ (norm_nonneg _)
  apply (hQ u g hu hg).trans
  exact (mul_le_mul' (mul_le_mul_left' hU A) (actualPalmGradeSeminormSqL2Bound ρ v k g)).trans_eq (by ring)

theorem actualPalmFixedGradePairNormBoundRight (ρ:ℝ) (v:Fin 2→ℝ) (n k:ℕ)
    (Q:GlobalCloudL2→GlobalCloudL2→ℂ) (hQ:ActualPalmGradePairBound ρ v n k Q) (B:ℝ≥0∞) (hB:B≠⊤):
    ∃C:ℝ,0≤C∧∀u g:GlobalCloudL2,(∀X,X.card≠n→u X=0)→(∀X,X.card≠k→g X=0)→
      (actualPalmGradeSeminormSq ρ v k g≤B→‖Q u g‖≤C*‖u‖):=by
  obtain ⟨A,hA,hQ⟩:=hQ
  let K:ℝ≥0∞:=(32*n:ℕ)+ENNReal.ofReal (((|ρ| *∑j:Fin 2,|v j|)*(8+((n+1:ℕ):ℝ)))^2)
  have hK:K≠⊤:=by unfold K;finiteness
  refine ⟨√(A*B*K).toReal,Real.sqrt_nonneg _,fun u g hu hg hG=>?_⟩
  apply actualNormLeOfENNRealSqBound _ _ (by finiteness) _ (norm_nonneg _)
  apply (hQ u g hu hg).trans
  exact (mul_le_mul' (mul_le_mul_left' (actualPalmGradeSeminormSqL2Bound ρ v n u) A) hG).trans_eq (by ring)

theorem actualPalmTotalShiftLaplacianNorm (u:GlobalCloudL2):‖actualPalmTotalShiftLaplacian u‖≤8*‖u‖:=by
  rw [actualPalmTotalShiftLaplacianApply,Fin.sum_univ_two]
  have h (k:Fin 2→ℤ):‖u-actualDiagonalTranslateLp k u‖≤2*‖u‖:=by
    apply (norm_sub_le _ _).trans
    unfold actualDiagonalTranslateLp
    rw [actualCloudPermutationLpNorm,two_mul]
  apply (norm_add_le _ _).trans
  linarith [norm_add_le (u-actualDiagonalTranslateLp (Pi.single (0:Fin 2) 1) u) (u-actualDiagonalTranslateLp (-(Pi.single (0:Fin 2) 1)) u),
    norm_add_le (u-actualDiagonalTranslateLp (Pi.single (1:Fin 2) 1) u) (u-actualDiagonalTranslateLp (-(Pi.single (1:Fin 2) 1)) u),
    h (Pi.single (0:Fin 2) 1),h (-(Pi.single (0:Fin 2) 1)),h (Pi.single (1:Fin 2) 1),h (-(Pi.single (1:Fin 2) 1))]

theorem actualBulkPhysicalShiftTestUniform (n:ℕ) (v:Site) (hv:v≠0) (hvN:neighbor (0,0) v)
    (E:ℝ≥0∞) (hE:E≠⊤):
    ∃C:ℝ,0≤C∧∀u g:GlobalCloudL2,(∀B,B.card≠n→u B=0)→(∀B,B.card≠n+1→g B=0)→
      (complexExchangeEnergy n u≤E→‖actualBulkPhysicalPairing n v u (actualPalmTotalShiftLaplacian g)‖≤C*‖g‖)∧
      (complexExchangeEnergy (n+1) g≤E→‖actualBulkPhysicalPairing n v (actualPalmTotalShiftLaplacian u) g‖≤C*‖u‖):=by
  let K:ℝ≥0∞:=(n+1:ℕ)*E
  have hK:K≠⊤:=by unfold K;finiteness
  let L:ℝ≥0∞:=(n+1:ℕ)*(32*n:ℕ)
  have hL:L≠⊤:=by unfold L;finiteness
  let B:=4*√(((n+1:ℕ):ℝ)*E.toReal)
  refine ⟨8*√K.toReal+√L.toReal*B,by unfold B;positivity,fun u g hu hg=>⟨?_,?_⟩⟩
  · intro hU
    have hh:=actualBulkPhysicalPairMassEnergyBound n v hv hvN u (actualPalmTotalShiftLaplacian g)
    have h:=actualNormLeOfENNRealSqBound (actualBulkPhysicalPairing n v u (actualPalmTotalShiftLaplacian g)) K hK (‖actualPalmTotalShiftLaplacian g‖) (norm_nonneg _) (hh.trans (by unfold K;calc
      _≤(n+1:ℕ)*ENNReal.ofReal (‖actualPalmTotalShiftLaplacian g‖^2)*E:=mul_le_mul_left' hU _
      _=_:=by ring))
    apply h.trans
    nlinarith [mul_le_mul_of_nonneg_left (actualPalmTotalShiftLaplacianNorm g) (Real.sqrt_nonneg K.toReal),mul_nonneg (Real.sqrt_nonneg L.toReal) (show 0≤B by unfold B;positivity),norm_nonneg g]
  · intro hG
    rw [actualBulkPhysicalTotalShiftLaplacian n v hv hvN]
    have hh:=actualBulkPhysicalPairMassEnergyBound n v hv hvN u (actualPalmTotalShiftLaplacian g)
    have h:=actualNormLeOfENNRealSqBound (actualBulkPhysicalPairing n v u (actualPalmTotalShiftLaplacian g)) (L*ENNReal.ofReal (‖actualPalmTotalShiftLaplacian g‖^2)) (by finiteness) (‖u‖) (norm_nonneg _) (hh.trans (by
      apply (mul_le_mul_left' (actualPalmReferenceEnergyLeNorm n u) _).trans_eq
      unfold L
      ring))
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),Real.sqrt_mul ENNReal.toReal_nonneg,Real.sqrt_sq (norm_nonneg _)] at h
    apply h.trans
    have hB:‖actualPalmTotalShiftLaplacian g‖≤B:=(actualPalmTotalShiftLaplacianEnergyNorm (n+1) g hg).trans (by unfold B;apply mul_le_mul_of_nonneg_left _ (by norm_num);apply Real.sqrt_le_sqrt;exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hE hG) (by positivity))
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg L.toReal)) (norm_nonneg u),mul_nonneg (Real.sqrt_nonneg K.toReal) (norm_nonneg u)]

#print axioms actualNormLeOfENNRealSqBound
#print axioms actualPalmFixedGradePairNormBound
#print axioms actualPalmFixedGradePairNormBoundRight
#print axioms actualPalmTotalShiftLaplacianNorm
#print axioms actualBulkPhysicalShiftTestUniform
end
end ASEPTwoPin

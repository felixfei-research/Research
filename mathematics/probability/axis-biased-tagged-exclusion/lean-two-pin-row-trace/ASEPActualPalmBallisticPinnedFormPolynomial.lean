import ASEPActualPalmBallisticPinnedPolynomial
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualBallisticPinnedAnchorFormPolynomial (m:ℕ) (ρ:ℝ) (j:TaggedShiftKind) (hj:j=.horizontalForward∨j=.verticalForward)
    (u v:GlobalCloudL2) (hU:∀B,B.card≠m+1→u B=0) (hV:∀B,B.card≠m+1→v B=0):
    ENNReal.ofReal (‖actualPhysicalPinnedAnchorForm ρ j u v‖^2)≤
      ENNReal.ofReal (‖2*(ρ:ℂ)-1‖^2)*(32*(4792320000:ℝ≥0∞)^2+8*1544)*((m+2:ℕ):ℝ≥0∞)^8*
        complexExchangeEnergy (m+1) u*complexExchangeEnergy (m+1) v:=by
  let A:ℝ≥0∞:=4*(4792320000:ℝ≥0∞)^2*((m+2:ℕ):ℝ≥0∞)^8*complexExchangeEnergy (m+1) u*complexExchangeEnergy (m+1) v
  let B:ℝ≥0∞:=1544*((m+2:ℕ):ℝ≥0∞)^8*complexExchangeEnergy (m+1) u*complexExchangeEnergy (m+1) v
  rw [actualPhysicalPinnedAnchorFormExact ρ j (m+1) u v hU hV]
  rcases hj with rfl|rfl
  · change ENNReal.ofReal (‖actualCylinderCoefficientInner v (actualHorizontalAnchorPreserveRemainder ρ u)‖^2)≤_
    rw [actualHorizontalAnchorPreservePairExact ρ m u v (actualReferenceVecL2 u) (actualReferenceVecL2 v) hU hV]
    rw [norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
    simp only [mul_assoc]
    apply mul_le_mul_left'
    have h1:=actualPinnedOrdinaryPolynomialPair m 0 (squeezeSite (-((1,0):Site))) (squeezeSite (1,0)) u v hU hV _ (Or.inl rfl)
    have h2:=actualPinnedOrdinaryPolynomialPair m 0 (squeezeSite (1,0)) (squeezeSite (-((1,0):Site))) u v hU hV _ (Or.inr rfl)
    apply (actualComplexDifferenceSquared _ _).trans
    apply (mul_le_mul_left' (add_le_add h1 h2) 2).trans
    change 2*(A+A)≤_
    calc
      _=4*A:=by ring
      _≤8*A:=mul_le_mul_right' (by norm_num) _
      _≤8*A+8*B:=le_self_add
      _=_:=by unfold A B;ring
  · change ENNReal.ofReal (‖actualCylinderCoefficientInner v (actualVerticalAnchorPreserveRemainder ρ u)‖^2)≤_
    rw [actualVerticalAnchorPreservePairExact ρ m u v (actualReferenceVecL2 u) (actualReferenceVecL2 v) hU hV]
    rw [norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
    simp only [mul_assoc]
    apply mul_le_mul_left'
    let a:=squeezeSite (-((0,1):Site))
    let b:=squeezeSite (0,1)
    have h1:=actualPinnedOrdinaryPolynomialPair m 1 a b u v hU hV _ (Or.inl rfl)
    have h2:=actualPinnedOrdinaryPolynomialPair m 1 b a u v hU hV _ (Or.inr rfl)
    have h3:=actualPinnedConveyorPolynomialPair false m a b u v hU hV
    have h4:=actualPinnedConveyorPolynomialPair true m b a u v hU hV
    apply (actualComplexFourTermSq _ _ _ _ A B h1 h2 h3 h4).trans_eq
    unfold A B
    ring

#print axioms actualBallisticPinnedAnchorFormPolynomial
end
end ASEPTwoPin

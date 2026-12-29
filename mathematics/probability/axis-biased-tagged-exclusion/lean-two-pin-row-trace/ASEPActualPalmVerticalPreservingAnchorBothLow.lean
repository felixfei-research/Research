import ASEPActualPalmVerticalConveyorPairBothLow
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualVerticalAnchorPreservePairExact (ρ:ℝ) (m:ℕ) (u v:Finset Site→ℂ)
    (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2)
    (hU:∀B,B.card≠m+1→u B=0) (hV:∀B,B.card≠m+1→v B=0):
    let a:=squeezeSite (-((0,1):Site))
    let b:=squeezeSite (0,1)
    let p:Fin 2→ℤ:=Pi.single 1 1
    actualCylinderCoefficientInner v (actualVerticalAnchorPreserveRemainder ρ u)=
      (2*(ρ:ℂ)-1)*
      ((actualAnchoredOrdinaryPair p a b u v-actualAnchoredOrdinaryPair (-p) b a u v)+
       (actualVerticalPinnedConveyorPair false a b u v-actualVerticalPinnedConveyorPair true b a u v)):=by
  intro a b p
  let F:=actualPinCreation b (actualDiagonalCloudDifference p (pinSlice a u))
  let G:=actualPinCreation a (actualDiagonalCloudDifference (-p) (pinSlice b u))
  let H:=actualPinCreation b (actualVerticalAnchorConveyorDifference false (pinSlice a u))
  let I:=actualPinCreation a (actualVerticalAnchorConveyorDifference true (pinSlice b u))
  have hF:=actualPinCreation_l2 b _ (actualDiagonalCloudDifference_l2 p _ (pinSlice_l2 u a hu))
  have hG:=actualPinCreation_l2 a _ (actualDiagonalCloudDifference_l2 (-p) _ (pinSlice_l2 u b hu))
  have hH:=actualPinCreation_l2 b _ (actualVerticalAnchorConveyorDifferenceL2 false _ (pinSlice_l2 u a hu))
  have hI:=actualPinCreation_l2 a _ (actualVerticalAnchorConveyorDifferenceL2 true _ (pinSlice_l2 u b hu))
  unfold actualAnchoredOrdinaryPair actualVerticalPinnedConveyorPair actualCylinderCoefficientInner
  change _=(2*(ρ:ℂ)-1)*(((∑'B,star (v B)*F B)-∑'B,star (v B)*G B)+
    ((∑'B,star (v B)*H B)-∑'B,star (v B)*I B))
  have h1:Summable fun B=>star (v B)*F B:=(actualCountableComplexPairCauchy F v hF hv).1
  have h2:Summable fun B=>star (v B)*G B:=(actualCountableComplexPairCauchy G v hG hv).1
  have h3:Summable fun B=>star (v B)*H B:=(actualCountableComplexPairCauchy H v hH hv).1
  have h4:Summable fun B=>star (v B)*I B:=(actualCountableComplexPairCauchy I v hI hv).1
  rw [←h1.tsum_sub h2,←h3.tsum_sub h4,←(h1.sub h2).tsum_add (h3.sub h4),←tsum_mul_left]
  apply tsum_congr;intro B
  by_cases hB:B.card=m+1
  · rw [actualVerticalAnchorPreserveSplit ρ (m+1) u hU B hB]
    change star (v B)*((2*(ρ:ℂ)-1)*((F B-G B)+(H B-I B)))=
      (2*(ρ:ℂ)-1)*((star (v B)*F B-star (v B)*G B)+(star (v B)*H B-star (v B)*I B))
    ring
  · simp [hV B hB]

def actualVerticalAnchorLowPairMajorant (m:ℕ) (δ:ℝ) (u v:Finset Site→ℂ):ℝ≥0∞:=
  32*lowHalfShiftBound (m+1) δ u*unrestrictedHalfShiftBound (m+1) v+
    8*actualVerticalPinnedLowConveyorBound m δ u v

theorem actualComplexFourTermSq (a b c d:ℂ) (A B:ℝ≥0∞)
    (ha:ENNReal.ofReal (‖a‖^2)≤A) (hb:ENNReal.ofReal (‖b‖^2)≤A)
    (hc:ENNReal.ofReal (‖c‖^2)≤B) (hd:ENNReal.ofReal (‖d‖^2)≤B):
    ENNReal.ofReal (‖(a-b)+(c-d)‖^2)≤8*A+8*B:=by
  rw [←sub_neg_eq_add]
  apply (actualComplexDifferenceSquared _ _).trans
  rw [norm_neg]
  have h1:ENNReal.ofReal (‖a-b‖^2)≤2*(A+A):=(actualComplexDifferenceSquared a b).trans (mul_le_mul_left' (add_le_add ha hb) _)
  have h2:ENNReal.ofReal (‖c-d‖^2)≤2*(B+B):=(actualComplexDifferenceSquared c d).trans (mul_le_mul_left' (add_le_add hc hd) _)
  apply (mul_le_mul_left' (add_le_add h1 h2) 2).trans_eq
  ring

theorem actualVerticalAnchorPreserveBothLow (ρ:ℝ) (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1)
    (u v:Finset Site→ℂ) (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2)
    (hU:∀B,B.card≠m+2→u B=0) (hV:∀B,B.card≠m+2→v B=0)
    (heu:complexExchangeEnergy (m+2) u≠⊤) (hev:complexExchangeEnergy (m+2) v≠⊤):
    let ul:=actualPhysicalBallProjection (m+2) (by omega) δ u hu
    let vl:=actualPhysicalBallProjection (m+2) (by omega) δ v hv
    ENNReal.ofReal (‖actualCylinderCoefficientInner v (actualVerticalAnchorPreserveRemainder ρ ul)‖^2)≤
      ENNReal.ofReal (‖2*(ρ:ℂ)-1‖^2)*actualVerticalAnchorLowPairMajorant m δ u v ∧
    ENNReal.ofReal (‖actualCylinderCoefficientInner vl (actualVerticalAnchorPreserveRemainder ρ u)‖^2)≤
      ENNReal.ofReal (‖2*(ρ:ℂ)-1‖^2)*actualVerticalAnchorLowPairMajorant m δ v u:=by
  intro ul vl
  let a:=squeezeSite (-((0,1):Site))
  let b:=squeezeSite (0,1)
  let p:Fin 2→ℤ:=Pi.single 1 1
  have hul:=actualPhysicalBallL2 (m+2) (by omega) δ u hu
  have hvl:=actualPhysicalBallL2 (m+2) (by omega) δ v hv
  have hUL:=actualPhysicalBallProjection_homogeneous (m+2) (by omega) δ u hu
  have hVL:=actualPhysicalBallProjection_homogeneous (m+2) (by omega) δ v hv
  have h1:=actualAnchoredOrdinaryLowPair (m+1) δ hδ hδ1 1 a b u v hu hv hU hV heu hev p (Or.inl rfl)
  have h2:=actualAnchoredOrdinaryLowPair (m+1) δ hδ hδ1 1 b a u v hu hv hU hV heu hev (-p) (Or.inr rfl)
  have h3:=actualVerticalPinnedConveyorBothLow false m a b δ hδ hδ1 u v hu hv hU hV heu hev
  have h4:=actualVerticalPinnedConveyorBothLow true m b a δ hδ hδ1 u v hu hv hU hV heu hev
  rw [actualVerticalAnchorPreservePairExact ρ (m+1) ul v hul hv hUL hV,
      actualVerticalAnchorPreservePairExact ρ (m+1) u vl hu hvl hU hVL]
  simp only [norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg ‖2*(ρ:ℂ)-1‖)]
  constructor <;> apply mul_le_mul_left' _ _
  · have H:=actualComplexFourTermSq _ _ _ _ _ _ h1.1 h2.1 h3.1 h4.1
    apply H.trans_eq
    unfold actualVerticalAnchorLowPairMajorant
    ring
  · have H:=actualComplexFourTermSq _ _ _ _ _ _ h1.2 h2.2 h3.2 h4.2
    apply H.trans_eq
    unfold actualVerticalAnchorLowPairMajorant
    ring

#print axioms actualVerticalAnchorPreserveBothLow
end
end ASEPTwoPin

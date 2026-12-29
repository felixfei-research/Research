import ASEPActualPalmAnchoredOrdinaryLowPair
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualHorizontalAnchorPreserveRemainder (ρ:ℝ) (u:Finset Site→ℂ) (B:Finset Site):ℂ:=
  actualPalmRemovedConnectorAnchor ρ .horizontalForward u B-
    (1-(ρ:ℂ))*(actualCloudPermutation (horizontalShiftEquiv 1) u B-
      actualCloudPermutation (horizontalShiftEquiv 1).symm u B)

theorem actualHorizontalAnchorPreserveRemainderExact (ρ:ℝ) (n:ℕ) (u:Finset Site→ℂ)
    (hu:∀B,B.card≠n→u B=0) (B:Finset Site) (hB:B.card=n):
    actualHorizontalAnchorPreserveRemainder ρ u B=
      (2*(ρ:ℂ)-1)*
      (actualPinCreation (squeezeSite (1,0)) (actualDiagonalCloudDifference (Pi.single (0:Fin 2) 1) (pinSlice (squeezeSite (-((1,0):Site))) u)) B-
       actualPinCreation (squeezeSite (-((1,0):Site))) (actualDiagonalCloudDifference (-(Pi.single (0:Fin 2) 1)) (pinSlice (squeezeSite (1,0)) u)) B):=by
  unfold actualHorizontalAnchorPreserveRemainder
  rw [actualPalmRemovedConnectorAnchorPreserve ρ .horizontalForward n u hu B hB]
  have h1 (g:Finset Site→ℂ) (A:Finset Site):
      actualCloudPermutation (horizontalShiftEquiv 1) g A=actualDiagonalCloudTranslate (Pi.single (0:Fin 2) 1) g A:=by
    rw [actualDiagonalCloudTranslatePermutation]
    congr 1
    apply Equiv.ext;intro x
    rcases x with ⟨x,y⟩
    simp [jointSiteShiftEquiv,horizontalShiftEquiv,verticalShiftEquiv,horizontalShiftSite,verticalShiftSite]
  have h2 (g:Finset Site→ℂ) (A:Finset Site):
      actualCloudPermutation (horizontalShiftEquiv 1).symm g A=actualDiagonalCloudTranslate (-(Pi.single (0:Fin 2) 1)) g A:=by
    rw [actualDiagonalCloudTranslatePermutation]
    congr 1
    apply Equiv.ext;intro x
    rcases x with ⟨x,y⟩
    simp [jointSiteShiftEquiv,horizontalShiftEquiv,verticalShiftEquiv,horizontalShiftSite,verticalShiftSite]
  simp only [actualPalmSiteEquiv,actualPalmDirection]
  simp_rw [h1,h2]
  change (1-(ρ:ℂ))*(actualDiagonalCloudTranslate (Pi.single (0:Fin 2) 1) u B-
      actualDiagonalCloudTranslate (-(Pi.single (0:Fin 2) 1)) u B)+_-
    (1-(ρ:ℂ))*(actualDiagonalCloudTranslate (Pi.single (0:Fin 2) 1) u B-
      actualDiagonalCloudTranslate (-(Pi.single (0:Fin 2) 1)) u B)=_
  unfold actualDiagonalCloudDifference actualDiagonalCloudTranslate
  ring

theorem actualHorizontalAnchorPreservePairExact (ρ:ℝ) (m:ℕ) (u v:Finset Site→ℂ)
    (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2)
    (hU:∀B,B.card≠m+1→u B=0) (hV:∀B,B.card≠m+1→v B=0):
    actualCylinderCoefficientInner v (actualHorizontalAnchorPreserveRemainder ρ u)=
      (2*(ρ:ℂ)-1)*
        (actualAnchoredOrdinaryPair (Pi.single (0:Fin 2) 1) (squeezeSite (-((1,0):Site))) (squeezeSite (1,0)) u v-
         actualAnchoredOrdinaryPair (-(Pi.single (0:Fin 2) 1)) (squeezeSite (1,0)) (squeezeSite (-((1,0):Site))) u v):=by
  let a:=squeezeSite (-((1,0):Site))
  let b:=squeezeSite (1,0)
  let p:Fin 2→ℤ:=Pi.single (0:Fin 2) (1:ℤ)
  let F:=actualPinCreation b (actualDiagonalCloudDifference p (pinSlice a u))
  let G:=actualPinCreation a (actualDiagonalCloudDifference (-p) (pinSlice b u))
  have hF:=actualPinCreation_l2 b _ (actualDiagonalCloudDifference_l2 p _ (pinSlice_l2 u a hu))
  have hG:=actualPinCreation_l2 a _ (actualDiagonalCloudDifference_l2 (-p) _ (pinSlice_l2 u b hu))
  unfold actualAnchoredOrdinaryPair actualCylinderCoefficientInner
  change _=(2*(ρ:ℂ)-1)*((∑'B,star (v B)*F B)-∑'B,star (v B)*G B)
  rw [←(actualCountableComplexPairCauchy F v hF hv).1.tsum_sub (actualCountableComplexPairCauchy G v hG hv).1,←tsum_mul_left]
  apply tsum_congr;intro B
  by_cases hB:B.card=m+1
  · rw [actualHorizontalAnchorPreserveRemainderExact ρ (m+1) u hU B hB]
    change star (v B)*((2*(ρ:ℂ)-1)*(F B-G B))=(2*(ρ:ℂ)-1)*(star (v B)*F B-star (v B)*G B)
    ring
  · simp [hV B hB]

theorem actualComplexDifferenceSquared (a b:ℂ):
    ENNReal.ofReal (‖a-b‖^2)≤2*(ENNReal.ofReal (‖a‖^2)+ENNReal.ofReal (‖b‖^2)):=by
  have h:=norm_sub_le a b
  have h':‖a-b‖^2≤(‖a‖+‖b‖)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h
  have h'':‖a-b‖^2≤2*(‖a‖^2+‖b‖^2):=by nlinarith [sq_nonneg (‖a‖-‖b‖)]
  apply (ENNReal.ofReal_le_ofReal h'').trans
  rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  norm_num

theorem actualHorizontalAnchorPreserveLowPair (ρ:ℝ) (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1)
    (u v:Finset Site→ℂ) (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2)
    (hU:∀B,B.card≠m+1→u B=0) (hV:∀B,B.card≠m+1→v B=0)
    (heu:complexExchangeEnergy (m+1) u≠⊤) (hev:complexExchangeEnergy (m+1) v≠⊤):
    let ul:=actualPhysicalBallProjection (m+1) (by omega) δ u hu
    let vl:=actualPhysicalBallProjection (m+1) (by omega) δ v hv
    ENNReal.ofReal (‖actualCylinderCoefficientInner v (actualHorizontalAnchorPreserveRemainder ρ ul)‖^2)≤
      ENNReal.ofReal (‖2*(ρ:ℂ)-1‖^2)*(16*lowHalfShiftBound m δ u*unrestrictedHalfShiftBound m v) ∧
    ENNReal.ofReal (‖actualCylinderCoefficientInner vl (actualHorizontalAnchorPreserveRemainder ρ u)‖^2)≤
      ENNReal.ofReal (‖2*(ρ:ℂ)-1‖^2)*(16*unrestrictedHalfShiftBound m u*lowHalfShiftBound m δ v):=by
  intro ul vl
  let a:=squeezeSite (-((1,0):Site))
  let b:=squeezeSite (1,0)
  let p:Fin 2→ℤ:=Pi.single 0 1
  have hul:Summable fun B=>‖ul B‖^2:=actualPhysicalBallL2 (m+1) (by omega) δ u hu
  have hvl:Summable fun B=>‖vl B‖^2:=actualPhysicalBallL2 (m+1) (by omega) δ v hv
  have hUL:∀B,B.card≠m+1→ul B=0:=actualPhysicalBallProjection_homogeneous (m+1) (by omega) δ u hu
  have hVL:∀B,B.card≠m+1→vl B=0:=actualPhysicalBallProjection_homogeneous (m+1) (by omega) δ v hv
  have h1:=actualAnchoredOrdinaryLowPair m δ hδ hδ1 0 a b u v hu hv hU hV heu hev p (Or.inl rfl)
  have h2:=actualAnchoredOrdinaryLowPair m δ hδ hδ1 0 b a u v hu hv hU hV heu hev (-p) (Or.inr rfl)
  rw [actualHorizontalAnchorPreservePairExact ρ m ul v hul hv hUL hV,
      actualHorizontalAnchorPreservePairExact ρ m u vl hu hvl hU hVL]
  simp only [norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg ‖2*(ρ:ℂ)-1‖)]
  constructor
  · apply mul_le_mul_left' _ _
    apply (actualComplexDifferenceSquared _ _).trans
    apply (mul_le_mul_left' (add_le_add h1.1 h2.1) 2).trans
    rw [←two_mul,←mul_assoc,←mul_assoc,←mul_assoc]
    norm_num
  · apply mul_le_mul_left' _ _
    apply (actualComplexDifferenceSquared _ _).trans
    apply (mul_le_mul_left' (add_le_add h1.2 h2.2) 2).trans
    rw [←two_mul,←mul_assoc,←mul_assoc,←mul_assoc]
    norm_num

#print axioms actualHorizontalAnchorPreservePairExact
#print axioms actualHorizontalAnchorPreserveLowPair
end
end ASEPTwoPin

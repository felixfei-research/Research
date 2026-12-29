import ASEPActualPalmVerticalPreservingAnchorBothLow
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualAnchoredOrdinaryPairAdjoint (p:Fin 2→ℤ) (a b:Site) (u v:Finset Site→ℂ)
    (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2):
    actualAnchoredOrdinaryPair p a b u v=star (actualAnchoredOrdinaryPair (-p) b a v u):=by
  let U:GlobalCloudL2:=⟨pinSlice a u,memℓp_gen (by simpa using pinSlice_l2 u a hu)⟩
  let V:GlobalCloudL2:=⟨pinSlice b v,memℓp_gen (by simpa using pinSlice_l2 v b hv)⟩
  let e:=jointSiteShiftEquiv p
  unfold actualAnchoredOrdinaryPair
  rw [actualPinCreationCoefficientAdjoint b _ _ (actualDiagonalCloudDifference_l2 p _ (pinSlice_l2 u a hu)) hv,
    actualPinCreationCoefficientAdjoint a _ _ (actualDiagonalCloudDifference_l2 (-p) _ (pinSlice_l2 v b hv)) hu]
  have he:(jointSiteShiftEquiv (-p)).symm=e:=by
    apply Equiv.ext;intro x;rcases x with ⟨x,y⟩
    simp [e,jointSiteShiftEquiv,horizontalShiftEquiv,verticalShiftEquiv,horizontalShiftSite,verticalShiftSite]
  have hd (g:Finset Site→ℂ):actualDiagonalCloudDifference p g=fun B=>actualCloudPermutation e g B-g B:=by
    funext B
    change actualDiagonalCloudTranslate p g B-g B=_
    rw [actualDiagonalCloudTranslatePermutation,he]
  have hd' (g:Finset Site→ℂ):actualDiagonalCloudDifference (-p) g=fun B=>actualCloudPermutation e.symm g B-g B:=by
    funext B
    change actualDiagonalCloudTranslate (-p) g B-g B=_
    rw [actualDiagonalCloudTranslatePermutation,neg_neg]
  rw [hd,hd']
  change actualCylinderCoefficientInner V (actualCloudPermutationLp e U-U:GlobalCloudL2)=
    star (actualCylinderCoefficientInner U (actualCloudPermutationLp e.symm V-V:GlobalCloudL2))
  rw [←actualGlobalCloudInnerExact,←actualGlobalCloudInnerExact,inner_sub_right,inner_sub_right,
    actualCloudPermutationLpAdjoint e,star_sub]
  rw [show star (inner ℂ U (actualCloudPermutationLp e.symm V))=
    inner ℂ (actualCloudPermutationLp e.symm V) U from inner_conj_symm (𝕜:=ℂ) _ _]
  rw [show star (inner ℂ U V)=inner ℂ V U from inner_conj_symm (𝕜:=ℂ) _ _]

theorem actualHorizontalAnchorPreserveSkew (ρ:ℝ) (m:ℕ) (u:Finset Site→ℂ)
    (hu:Summable fun B=>‖u B‖^2) (hU:∀B,B.card≠m+1→u B=0):
    (actualCylinderCoefficientInner u (actualHorizontalAnchorPreserveRemainder ρ u)).re=0:=by
  rw [actualHorizontalAnchorPreservePairExact ρ m u u hu hu hU hU,
    actualAnchoredOrdinaryPairAdjoint (Pi.single (0:Fin 2) 1) _ _ u u hu hu]
  simp [Complex.mul_re,Complex.sub_re]

theorem actualVerticalAnchorPreserveSkew (ρ:ℝ) (m:ℕ) (u:Finset Site→ℂ)
    (hu:Summable fun B=>‖u B‖^2) (hU:∀B,B.card≠m+1→u B=0):
    (actualCylinderCoefficientInner u (actualVerticalAnchorPreserveRemainder ρ u)).re=0:=by
  rw [actualVerticalAnchorPreservePairExact ρ m u u hu hu hU hU,
    actualAnchoredOrdinaryPairAdjoint (Pi.single (1:Fin 2) 1) _ _ u u hu hu,
    actualVerticalPinnedConveyorPairAdjoint _ _ u u hu hu]
  simp [Complex.mul_re,Complex.sub_re]

#print axioms actualHorizontalAnchorPreserveSkew
#print axioms actualVerticalAnchorPreserveSkew
end
end ASEPTwoPin

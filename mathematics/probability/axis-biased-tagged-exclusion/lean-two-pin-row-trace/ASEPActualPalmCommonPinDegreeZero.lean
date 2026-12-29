import ASEPActualPalmCommonPinSquaredGlobalStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmMergedOrdinaryDriftDegreeZero (ρ:ℝ) (v:Fin 2→ℝ) (u:GlobalCloudL2)
    (hU:∀B,B.card≠0→u B=0):actualPalmMergedOrdinaryDriftCloud ρ v u=0:=by
  have H (k:Fin 2→ℤ):actualCloudPermutationLp (jointSiteShiftEquiv k) u=u:=by
    apply lp.ext;funext B
    change actualCloudPermutation (jointSiteShiftEquiv k) u B=u B
    have he:actualDiagonalCloudTranslate k (u:Finset Site→ℂ)=actualCloudPermutation (jointSiteShiftEquiv k) u:=by
      funext C;rw [actualDiagonalCloudTranslatePermutation,actualJointSiteShiftSymmNeg]
    rw [←he]
    have hh:=congrFun (actualOrdinaryDegreeZeroShift k u hU) B
    change actualDiagonalCloudTranslate k u B-u B=0 at hh
    exact sub_eq_zero.mp hh
  unfold actualPalmMergedOrdinaryDriftCloud actualPalmOrdinaryAxisSkewCloud
  simp [H]

theorem actualPalmMergedPinDegreeZero (ρ:ℝ) (v:Fin 2→ℝ) (a:Site) (u g:GlobalCloudL2)
    (hU:∀B,B.card≠0→u B=0):actualPalmMergedPinPair ρ v a u g=0:=by
  unfold actualPalmMergedPinPair
  rw [actualPalmMergedOrdinaryDriftDegreeZero ρ v u hU]
  unfold actualCylinderCoefficientInner
  simp [actualPinCreation]

#print axioms actualPalmMergedOrdinaryDriftDegreeZero
#print axioms actualPalmMergedPinDegreeZero
end
end ASEPTwoPin

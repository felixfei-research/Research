import ASEPActualPalmMergedDriftExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualPalmOrdinaryAxisSkewCloud (j:Fin 2) (u:GlobalCloudL2):GlobalCloudL2:=
  actualCloudPermutationLp (jointSiteShiftEquiv (Pi.single j 1)) u-
    actualCloudPermutationLp (jointSiteShiftEquiv (-(Pi.single j 1))) u

def actualPalmMergedOrdinaryDriftCloud (ρ:ℝ) (v:Fin 2→ℝ) (u:GlobalCloudL2):GlobalCloudL2:=
  ∑j:Fin 2,((ρ*v j/2:ℝ):ℂ) • actualPalmOrdinaryAxisSkewCloud j u

theorem actualFreeCloudPermutationTranslate (n:ℕ) (k:Fin 2→ℤ) (u:GlobalCloudL2):
    actualFreeCloudLp n (actualCloudPermutationLp (jointSiteShiftEquiv k) u)=
      freeTupleShift (freeDiagonalIndex k) (actualFreeCloudLp n u):=by
  have h:actualDiagonalCloudTranslate k (u:Finset Site→ℂ)=actualCloudPermutation (jointSiteShiftEquiv k) u:=by
    funext B;rw [actualDiagonalCloudTranslatePermutation,actualJointSiteShiftSymmNeg]
  have hL:=actualFreeDiagonalCloudTranslate n k u (by simpa using (lp.memℓp u).summable (by norm_num))
  have hc (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2) (h:f=g):
      actualFreeTupleSeq n f hf=actualFreeTupleSeq n g hg:=by subst g;rfl
  change actualFreeTupleSeq n (actualCloudPermutation (jointSiteShiftEquiv k) u) _=_
  calc
    _=actualFreeTupleSeq n (actualDiagonalCloudTranslate k u) (actualDiagonalCloudTranslate_l2 k u (by simpa using (lp.memℓp u).summable (by norm_num))):=hc _ _ _ _ h.symm
    _=_:=hL

theorem actualPalmMergedSpatialSpectrum (n:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (u:GlobalCloudL2):
    freeTupleSpectrum (actualFreeCloudLp n (actualPalmMergedOrdinaryDriftCloud ρ v u))=
      parentDriftLp n ρ v (freeTupleSpectrum (actualFreeCloudLp n u)):=by
  have H (j:Fin 2):actualFreeCloudLp n (actualPalmOrdinaryAxisSkewCloud j u)=actualFreeOrdinaryAxisSkew n j (actualFreeCloudLp n u):=by
    unfold actualPalmOrdinaryAxisSkewCloud actualFreeOrdinaryAxisSkew
    rw [actualFreeCloudLpSub,actualFreeCloudPermutationTranslate,actualFreeCloudPermutationTranslate]
  rw [←actualFreeMergedOrdinaryDriftSpectrum,actualFreeMergedOrdinaryDrift,actualPalmMergedOrdinaryDriftCloud,Fin.sum_univ_two,Fin.sum_univ_two,
    actualFreeCloudLpAdd,actualFreeCloudLpScale,actualFreeCloudLpScale,H,H]

theorem actualPalmMergedSpatialHomogeneous (n:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (u:GlobalCloudL2)
    (hU:∀B,B.card≠n→u B=0):∀ B,B.card≠n→actualPalmMergedOrdinaryDriftCloud ρ v u B=0:=by
  intro B hB
  unfold actualPalmMergedOrdinaryDriftCloud
  rw [Fin.sum_univ_two,lp.coeFn_add]
  change (ρ*v 0/2:ℝ)*actualPalmOrdinaryAxisSkewCloud 0 u B+(ρ*v 1/2:ℝ)*actualPalmOrdinaryAxisSkewCloud 1 u B=0
  have H (j:Fin 2):(actualPalmOrdinaryAxisSkewCloud j u) B=0:=by
    unfold actualPalmOrdinaryAxisSkewCloud
    rw [lp.coeFn_sub]
    change actualCloudPermutation (jointSiteShiftEquiv (Pi.single j 1)) u B-actualCloudPermutation (jointSiteShiftEquiv (-(Pi.single j 1))) u B=0
    rw [actualCloudPermutationHomogeneous _ n u hU B hB,actualCloudPermutationHomogeneous _ n u hU B hB,sub_self]
  rw [H,H];ring

theorem actualPalmCommonPinMergedPair (n:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (a:Site) (u g:GlobalCloudL2)
    (hU:∀B,B.card≠n→u B=0) (hG:∀B,B.card≠n+1→g B=0):
    actualCylinderCoefficientInner g (actualPinCreation a (actualPalmMergedOrdinaryDriftCloud ρ v u))=
      actualCommonPinDriftPair n ρ v a u g (by simpa using (lp.memℓp g).summable (by norm_num)):=by
  let D:=actualPalmMergedOrdinaryDriftCloud ρ v u
  let G:=actualPinSliceLp a g
  have hD:Summable fun B:Finset Site=>‖D B‖^2:=by simpa using (lp.memℓp D).summable (by norm_num)
  have hg:Summable fun B:Finset Site=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num)
  rw [actualPinCreationCoefficientAdjoint a _ _ hD hg]
  change actualCylinderCoefficientInner G D=_
  rw [←actualGlobalCloudInnerExact,←actualFreeCloudLpInner n D G (actualPalmMergedSpatialHomogeneous n ρ v u hU) (pinSlice_card n g a hG)]
  rw [←LinearIsometryEquiv.inner_map_map mFourierBasis.repr.symm]
  change inner ℂ (freeTupleSpectrum (actualFreeCloudLp n G)) (freeTupleSpectrum (actualFreeCloudLp n D))=_
  rw [actualPalmMergedSpatialSpectrum n ρ v u]
  rfl

#print axioms actualPalmMergedSpatialSpectrum
#print axioms actualPalmCommonPinMergedPair
end
end ASEPTwoPin

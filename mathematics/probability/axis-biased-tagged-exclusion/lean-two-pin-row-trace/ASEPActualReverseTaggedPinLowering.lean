import ASEPActualCloudTranslateEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualReverseTaggedShift (g:Finset Site→ℂ) (B:Finset Site):ℂ:=g (tyInvCloud (predecessorCloud B))
def actualReverseTaggedDifference (g:Finset Site→ℂ) (B:Finset Site):ℂ:=actualReverseTaggedShift g B-g B

theorem actualReverseTaggedShift_l2 (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖actualReverseTaggedShift g B‖^2:=
  hg.comp_injective (tyCloudEquiv.symm.injective.comp actualConveyorCloudEquiv.symm.injective)

theorem actualReverseTaggedDifference_l2 (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖actualReverseTaggedDifference g B‖^2:=
  actualL2_sub _ _ (actualReverseTaggedShift_l2 g hg) hg

def reverseTaggedParentPin (a:Site):Site:=tyEquiv.symm (successorEquiv.symm a)

theorem actualReverseTaggedShiftPermutation (g:Finset Site→ℂ) (B:Finset Site):
    actualReverseTaggedShift g B=actualCloudPermutation ((successorEquiv.symm.trans tyEquiv.symm).symm) g B:=by
  unfold actualReverseTaggedShift actualCloudPermutation predecessorCloud tyInvCloud
  rw [Finset.map_map]
  rfl

theorem actualReverseTaggedLoweringDecomp (a:Site) (g:Finset Site→ℂ) (B:Finset Site):
    pinSlice a (actualReverseTaggedDifference g) B=
      (actualReverseConveyorCloudDifference (actualDiagonalCloudTranslate (Pi.single (1:Fin 2) 1) (pinSlice (reverseTaggedParentPin a) g)) B+
       actualDiagonalCloudDifference (Pi.single (1:Fin 2) 1) (pinSlice (reverseTaggedParentPin a) g) B)+
       pinDifference (reverseTaggedParentPin a) a g B:=by
  have h:=actualPinPermutationShiftDifference ((successorEquiv.symm.trans tyEquiv.symm).symm) a g B
  simp only [←actualReverseTaggedShiftPermutation] at h
  change pinSlice a (actualReverseTaggedDifference g) B=
    (actualReverseTaggedShift (pinSlice (reverseTaggedParentPin a) g) B-pinSlice (reverseTaggedParentPin a) g B)+
      (pinSlice (reverseTaggedParentPin a) g B-pinSlice a g B) at h
  rw [h]
  have hp:jointIndex 0 1=Pi.single (1:Fin 2) (1:ℤ):=by funext i;fin_cases i <;> simp [jointIndex]
  have ht (B:Finset Site):tyInvCloud B=jointShiftCloud (-(jointIndex 0 1)) B:=by
    rw [tyInvCloud_verticalShift]
    unfold jointShiftCloud
    change verticalShiftCloud (-1) B=verticalShiftCloud (-1) (horizontalShiftCloud 0 B)
    rw [horizontalShiftCloud_zero]
  unfold actualDiagonalCloudTranslate actualReverseConveyorCloudDifference actualDiagonalCloudDifference actualReverseTaggedShift pinDifference
  rw [←hp,ht (predecessorCloud B)]
  ring

theorem actualReverseTaggedLoweringLow (a:Site):
    ∃ C:ℕ,∀ (m:ℕ) (hm:0<m) (δ:ℝ) (_hδ:0<δ) (_hδ1:δ≤1) (_hδπ:δ<Real.pi)
      (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (_hE:complexExchangeEnergy (m+1) g≠⊤)
      (_hcard:∀ B,B.card≠m+1→g B=0),
      homogeneousSqMass m (actualPhysicalBallProjection m hm δ
        (pinSlice a (actualReverseTaggedDifference g)) (pinSlice_l2 _ a (actualReverseTaggedDifference_l2 g hg)))≤
      2*(2*((ENNReal.ofReal (2*(m:ℝ)*(δ/Real.pi))*(m:ℝ≥0∞)*((1+192*(m:ℝ≥0∞))*complexExchangeEnergy (m+1) g))+
       (ENNReal.ofReal (144*δ^2*(Real.log (2+((m+1:ℕ):ℝ)/δ))^2)*((m+1:ℕ)*16*((36000*((m+1:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+1) g))))+
       (C:ℝ≥0∞)*((2+96*(m:ℝ≥0∞)^2*ENNReal.ofReal (δ^2))*complexExchangeEnergy (m+1) g)):=by
  obtain ⟨C,hC⟩:=actualLowParentPinDifference_path (reverseTaggedParentPin a) a
  refine ⟨C,?_⟩
  intro m hm δ hδ hδ1 hδπ g hg hE hcard
  let H:=pinSlice (reverseTaggedParentPin a) g
  let hH:=pinSlice_l2 g (reverseTaggedParentPin a) hg
  let p:Fin 2→ℤ:=Pi.single (1:Fin 2) 1
  let A:=actualReverseConveyorCloudDifference (actualDiagonalCloudTranslate p H)
  let hA:=actualReverseConveyorCloudDifference_l2 _ (actualDiagonalCloudTranslate_l2 p H hH)
  let B:=actualDiagonalCloudDifference p H
  let hB:=actualDiagonalCloudDifference_l2 p H hH
  let D:=pinDifference (reverseTaggedParentPin a) a g
  let hD:=pinDifference_l2 (reverseTaggedParentPin a) a g hg
  have he:pinSlice a (actualReverseTaggedDifference g)=(fun X=> (A X+B X)+D X):=by
    funext X;exact actualReverseTaggedLoweringDecomp a g X
  have hp:actualPhysicalBallProjection m hm δ (pinSlice a (actualReverseTaggedDifference g)) (pinSlice_l2 _ a (actualReverseTaggedDifference_l2 g hg))=
    actualPhysicalBallProjection m hm δ (fun X=>(A X+B X)+D X) (actualL2_add _ _ (actualL2_add A B hA hB) hD):=by congr 1
  rw [hp]
  apply (actualProjectedBallMassAdd m hm δ (fun X=>A X+B X) D (actualL2_add A B hA hB) hD).trans
  apply mul_le_mul_left'
  apply add_le_add _ (hC m hm δ hδ hδ1 g hg hcard)
  apply (actualProjectedBallMassAdd m hm δ A B hA hB).trans
  apply mul_le_mul_left'
  apply add_le_add
  · apply (actualLowReverseConveyorBallOutput m hm δ hδ.le hδπ (actualDiagonalCloudTranslate p H) (actualDiagonalCloudTranslate_l2 p H hH)).trans
    rw [actualCloudTranslateEnergy]
    exact mul_le_mul_left' (actualPinSliceEnergy m g (reverseTaggedParentPin a) hcard hg) _
  · exact actualLowParentPinnedTranslationMass m hm (reverseTaggedParentPin a) 1 δ hδ g hg hE

#print axioms actualReverseTaggedLoweringDecomp
#print axioms actualReverseTaggedLoweringLow
end
end ASEPTwoPin

import ASEPActualBallMassAdd
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualForwardTaggedShift (g:Finset Site→ℂ) (B:Finset Site):ℂ:=g (successorCloud (tyCloud B))
def actualForwardTaggedDifference (g:Finset Site→ℂ) (B:Finset Site):ℂ:=actualForwardTaggedShift g B-g B

theorem actualForwardTaggedShift_l2 (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖actualForwardTaggedShift g B‖^2:=
  hg.comp_injective (successorCloud_injective.comp tyCloudEquiv.injective)

theorem actualForwardTaggedDifference_l2 (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖actualForwardTaggedDifference g B‖^2:=
  actualL2_sub _ _ (actualForwardTaggedShift_l2 g hg) hg

def forwardTaggedParentPin (a:Site):Site:=successorEquiv (tyEquiv a)

theorem actualForwardTaggedShiftPermutation (g:Finset Site→ℂ) (B:Finset Site):
    actualForwardTaggedShift g B=actualCloudPermutation ((tyEquiv.trans successorEquiv).symm) g B:=by
  unfold actualForwardTaggedShift actualCloudPermutation successorCloud tyCloud
  rw [Finset.map_map]
  rfl

theorem actualForwardTaggedLoweringDecomp (a:Site) (g:Finset Site→ℂ) (B:Finset Site):
    pinSlice a (actualForwardTaggedDifference g) B=
      (actualDiagonalCloudTranslate (-(Pi.single (1:Fin 2) 1)) (actualConveyorCloudDifference (pinSlice (forwardTaggedParentPin a) g)) B+
       actualDiagonalCloudDifference (-(Pi.single (1:Fin 2) 1)) (pinSlice (forwardTaggedParentPin a) g) B)+
       pinDifference (forwardTaggedParentPin a) a g B:=by
  have h:=actualPinPermutationShiftDifference ((tyEquiv.trans successorEquiv).symm) a g B
  simp only [←actualForwardTaggedShiftPermutation] at h
  change pinSlice a (actualForwardTaggedDifference g) B=
    (actualForwardTaggedShift (pinSlice (forwardTaggedParentPin a) g) B-pinSlice (forwardTaggedParentPin a) g B)+
      (pinSlice (forwardTaggedParentPin a) g B-pinSlice a g B) at h
  rw [h]
  have hp:jointIndex 0 1=Pi.single (1:Fin 2) (1:ℤ):=by funext i;fin_cases i <;> simp [jointIndex]
  unfold actualDiagonalCloudTranslate actualConveyorCloudDifference actualDiagonalCloudDifference actualForwardTaggedShift pinDifference
  rw [neg_neg,←hp,tyCloud_joint]
  ring

theorem actualForwardTaggedLoweringLow (a:Site):
    ∃ C:ℕ,∀ (m:ℕ) (hm:0<m) (δ:ℝ) (_hδ:0<δ) (_hδ1:δ≤1) (_hδπ:δ<Real.pi)
      (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (_hE:complexExchangeEnergy (m+1) g≠⊤)
      (_hcard:∀ B,B.card≠m+1→g B=0),
      homogeneousSqMass m (actualPhysicalBallProjection m hm δ
        (pinSlice a (actualForwardTaggedDifference g)) (pinSlice_l2 _ a (actualForwardTaggedDifference_l2 g hg)))≤
      2*(2*((ENNReal.ofReal (2*(m:ℝ)*(δ/Real.pi))*(m:ℝ≥0∞)*((1+192*(m:ℝ≥0∞))*complexExchangeEnergy (m+1) g))+
       (ENNReal.ofReal (144*δ^2*(Real.log (2+((m+1:ℕ):ℝ)/δ))^2)*((m+1:ℕ)*16*((36000*((m+1:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+1) g))))+
       (C:ℝ≥0∞)*((2+96*(m:ℝ≥0∞)^2*ENNReal.ofReal (δ^2))*complexExchangeEnergy (m+1) g)):=by
  obtain ⟨C,hC⟩:=actualLowParentPinDifference_path (forwardTaggedParentPin a) a
  refine ⟨C,?_⟩
  intro m hm δ hδ hδ1 hδπ g hg hE hcard
  let H:=pinSlice (forwardTaggedParentPin a) g
  let hH:=pinSlice_l2 g (forwardTaggedParentPin a) hg
  let p:Fin 2→ℤ:=-(Pi.single (1:Fin 2) 1)
  let A:=actualDiagonalCloudTranslate p (actualConveyorCloudDifference H)
  let hA:=actualDiagonalCloudTranslate_l2 p _ (actualConveyorCloudDifference_l2 H hH)
  let B:=actualDiagonalCloudDifference p H
  let hB:=actualDiagonalCloudDifference_l2 p H hH
  let D:=pinDifference (forwardTaggedParentPin a) a g
  let hD:=pinDifference_l2 (forwardTaggedParentPin a) a g hg
  have he:pinSlice a (actualForwardTaggedDifference g)=(fun X=> (A X+B X)+D X):=by
    funext X;exact actualForwardTaggedLoweringDecomp a g X
  have hp:actualPhysicalBallProjection m hm δ (pinSlice a (actualForwardTaggedDifference g)) (pinSlice_l2 _ a (actualForwardTaggedDifference_l2 g hg))=
    actualPhysicalBallProjection m hm δ (fun X=>(A X+B X)+D X) (actualL2_add _ _ (actualL2_add A B hA hB) hD):=by congr 1
  rw [hp]
  apply (actualProjectedBallMassAdd m hm δ (fun X=>A X+B X) D (actualL2_add A B hA hB) hD).trans
  apply mul_le_mul_left'
  apply add_le_add _ (hC m hm δ hδ hδ1 g hg hcard)
  apply (actualProjectedBallMassAdd m hm δ A B hA hB).trans
  apply mul_le_mul_left'
  apply add_le_add
  · change homogeneousSqMass m (actualPhysicalBallProjection m hm δ (actualDiagonalCloudTranslate p (actualConveyorCloudDifference H)) (actualDiagonalCloudTranslate_l2 p _ (actualConveyorCloudDifference_l2 H hH)))≤_
    rw [actualProjectedCloudTranslateMass]
    exact actualLowPinnedConveyorBallOutput m hm δ hδ.le hδπ (forwardTaggedParentPin a) g hg hcard
  · exact actualLowParentPinnedTranslationMass_neg m hm (forwardTaggedParentPin a) 1 δ hδ g hg hE

#print axioms actualForwardTaggedLoweringDecomp
#print axioms actualForwardTaggedLoweringLow
end
end ASEPTwoPin

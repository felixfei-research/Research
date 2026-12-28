import ASEPActualReverseTaggedPinLowering
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def jointSiteShiftEquiv (p:Fin 2→ℤ):Site≃Site:=
  (horizontalShiftEquiv (p 0)).trans (verticalShiftEquiv (p 1))

theorem actualDiagonalCloudTranslatePermutation (p:Fin 2→ℤ) (g:Finset Site→ℂ) (B:Finset Site):
    actualDiagonalCloudTranslate p g B=actualCloudPermutation (jointSiteShiftEquiv (-p)).symm g B:=by
  unfold actualDiagonalCloudTranslate actualCloudPermutation jointShiftCloud horizontalShiftCloud verticalShiftCloud jointSiteShiftEquiv
  rw [Finset.map_map]
  rfl

def ordinaryTaggedParentPin (p:Fin 2→ℤ) (a:Site):Site:=jointSiteShiftEquiv (-p) a

theorem actualOrdinaryTaggedLoweringDecomp (p:Fin 2→ℤ) (a:Site) (g:Finset Site→ℂ) (B:Finset Site):
    pinSlice a (actualDiagonalCloudDifference p g) B=
      actualDiagonalCloudDifference p (pinSlice (ordinaryTaggedParentPin p a) g) B+
      pinDifference (ordinaryTaggedParentPin p a) a g B:=by
  have h:=actualPinPermutationShiftDifference (jointSiteShiftEquiv (-p)).symm a g B
  simp only [←actualDiagonalCloudTranslatePermutation] at h
  exact h

theorem actualOrdinaryTaggedLoweringUnitLow (p:Fin 2→ℤ) (hp:∃ j:Fin 2,p=Pi.single j 1∨p= -(Pi.single j 1)) (a:Site):
    ∃ C:ℕ,∀ (m:ℕ) (hm:0<m) (δ:ℝ) (_hδ:0<δ) (_hδ1:δ≤1)
      (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (_hE:complexExchangeEnergy (m+1) g≠⊤)
      (_hcard:∀ B,B.card≠m+1→g B=0),
      homogeneousSqMass m (actualPhysicalBallProjection m hm δ
        (pinSlice a (actualDiagonalCloudDifference p g)) (pinSlice_l2 _ a (actualDiagonalCloudDifference_l2 p g hg)))≤
      2*((ENNReal.ofReal (144*δ^2*(Real.log (2+((m+1:ℕ):ℝ)/δ))^2)*((m+1:ℕ)*16*((36000*((m+1:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+1) g)))+
       (C:ℝ≥0∞)*((2+96*(m:ℝ≥0∞)^2*ENNReal.ofReal (δ^2))*complexExchangeEnergy (m+1) g)):=by
  obtain ⟨C,hC⟩:=actualLowParentPinDifference_path (ordinaryTaggedParentPin p a) a
  refine ⟨C,?_⟩
  intro m hm δ hδ hδ1 g hg hE hcard
  let H:=pinSlice (ordinaryTaggedParentPin p a) g
  let hH:=pinSlice_l2 g (ordinaryTaggedParentPin p a) hg
  let B:=actualDiagonalCloudDifference p H
  let hB:=actualDiagonalCloudDifference_l2 p H hH
  let D:=pinDifference (ordinaryTaggedParentPin p a) a g
  let hD:=pinDifference_l2 (ordinaryTaggedParentPin p a) a g hg
  have he:pinSlice a (actualDiagonalCloudDifference p g)=(fun X=>B X+D X):=by
    funext X;exact actualOrdinaryTaggedLoweringDecomp p a g X
  have hproj:actualPhysicalBallProjection m hm δ (pinSlice a (actualDiagonalCloudDifference p g)) (pinSlice_l2 _ a (actualDiagonalCloudDifference_l2 p g hg))=
    actualPhysicalBallProjection m hm δ (fun X=>B X+D X) (actualL2_add B D hB hD):=by congr 1
  rw [hproj]
  apply (actualProjectedBallMassAdd m hm δ B D hB hD).trans
  apply mul_le_mul_left'
  apply add_le_add _ (hC m hm δ hδ hδ1 g hg hcard)
  rcases hp with ⟨j,hp|hp⟩
  · subst p
    exact actualLowParentPinnedTranslationMass m hm (ordinaryTaggedParentPin (Pi.single j 1) a) j δ hδ g hg hE
  · subst p
    exact actualLowParentPinnedTranslationMass_neg m hm (ordinaryTaggedParentPin (-(Pi.single j 1)) a) j δ hδ g hg hE

#print axioms actualDiagonalCloudTranslatePermutation
#print axioms actualOrdinaryTaggedLoweringDecomp
#print axioms actualOrdinaryTaggedLoweringUnitLow
end
end ASEPTwoPin

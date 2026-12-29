import ASEPActualPalmBulkPhysicalPairContinuous
import ASEPActualPalmSameDegreeSkewCylinderRemainder
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

theorem actualPinnedDifferencePairJointContinuous (a:Site) (e d:Site≃Site):
    Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>actualCylinderCoefficientInner z.2
      (actualPinCreation a (fun B=>actualCloudPermutation e z.1 B-actualCloudPermutation d z.1 B))):=by
  let Q:=actualCloudPermutationCLM e-actualCloudPermutationCLM d
  have he (f g:GlobalCloudL2):actualCylinderCoefficientInner g
      (actualPinCreation a (fun B=>actualCloudPermutation e f B-actualCloudPermutation d f B))=
      inner ℂ (actualPinSliceCLM a g) (Q f):=by
    have hQ:((Q f:GlobalCloudL2):Finset Site→ℂ)=fun B=>actualCloudPermutation e f B-actualCloudPermutation d f B:=by rfl
    rw [←hQ,actualPinCreationCoefficientAdjoint a _ _ (actualReferenceVecL2 (Q f)) (actualReferenceVecL2 g),actualGlobalCloudInnerExact]
    rfl
  simp_rw [he]
  exact ((actualPinSliceCLM a).continuous.comp continuous_snd).inner (Q.continuous.comp continuous_fst)

theorem actualPinOrdinaryDifferencePairContinuous (a:Site) (k:Fin 2→ℤ):
    Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>actualCylinderCoefficientInner z.2
      (actualPinCreation a (actualDiagonalCloudDifference k z.1))):=by
  have h (f:GlobalCloudL2):actualDiagonalCloudDifference k f=fun B=>actualCloudPermutation (jointSiteShiftEquiv k) f B-actualCloudPermutation (Equiv.refl Site) f B:=by
    funext B
    change actualDiagonalCloudTranslate k f B-f B=_
    rw [actualDiagonalCloudTranslatePermutation,actualJointSiteShiftSymmNeg]
    simp [actualCloudPermutation]
  simp_rw [h]
  exact actualPinnedDifferencePairJointContinuous a (jointSiteShiftEquiv k) (Equiv.refl Site)

theorem actualPalmAxisAnchorOrdinaryDifferencePairContinuous (a:Site) (j:Fin 2):
    Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>actualCylinderCoefficientInner z.2
      (actualPalmAxisAnchorOrdinaryDifference a j z.1)):=by
  let b:=squeezeSite (actualPalmDirection (actualPalmAxisForward j))
  let c:=squeezeSite (-actualPalmDirection (actualPalmAxisForward j))
  have he (f g:GlobalCloudL2):actualCylinderCoefficientInner g (actualPalmAxisAnchorOrdinaryDifference a j f)=
    (actualCylinderCoefficientInner g (actualPinCreation b (actualDiagonalCloudDifference (Pi.single j 1) f))-
      actualCylinderCoefficientInner g (actualPinCreation a (actualDiagonalCloudDifference (Pi.single j 1) f)))-
    (actualCylinderCoefficientInner g (actualPinCreation c (actualDiagonalCloudDifference (-(Pi.single j 1)) f))-
      actualCylinderCoefficientInner g (actualPinCreation a (actualDiagonalCloudDifference (-(Pi.single j 1)) f))) :=by
    let F:=fun a k=>actualPinCreation a (actualDiagonalCloudDifference k f)
    have h (z:Site) (k:Fin 2→ℤ):Summable fun B=>‖F z k B‖^2:=actualPinCreation_l2 z _ (actualDiagonalCloudDifference_l2 _ _ (actualReferenceVecL2 f))
    have hSub (u w:Finset Site→ℂ) (hu:Summable fun B=>‖u B‖^2) (hw:Summable fun B=>‖w B‖^2):
      actualCylinderCoefficientInner g (fun B=>u B-w B)=actualCylinderCoefficientInner g u-actualCylinderCoefficientInner g w:=by
      unfold actualCylinderCoefficientInner
      simp_rw [mul_sub]
      exact (actualCountableComplexPairCauchy u g hu (actualReferenceVecL2 g)).1.tsum_sub
        (actualCountableComplexPairCauchy w g hw (actualReferenceVecL2 g)).1
    unfold actualPalmAxisAnchorOrdinaryDifference
    rw [hSub _ _ (actualL2_sub _ _ (h b _) (h a _)) (actualL2_sub _ _ (h c _) (h a _)),hSub _ _ (h b _) (h a _),hSub _ _ (h c _) (h a _)]
  simp_rw [he]
  exact ((actualPinOrdinaryDifferencePairContinuous b _).sub (actualPinOrdinaryDifferencePairContinuous a _)).sub
    ((actualPinOrdinaryDifferencePairContinuous c _).sub (actualPinOrdinaryDifferencePairContinuous a _))

theorem actualPalmVerticalConveyorRaisePairContinuous:
    Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>actualCylinderCoefficientInner z.2
      (actualPalmVerticalConveyorRaise z.1)):=by
  have he (f g:GlobalCloudL2):actualCylinderCoefficientInner g (actualPalmVerticalConveyorRaise f)=
      actualCylinderCoefficientInner g (actualPinCreation (squeezeSite (0,1)) (actualVerticalAnchorConveyorDifference false f))-
      actualCylinderCoefficientInner g (actualPinCreation (squeezeSite (0,-1)) (actualVerticalAnchorConveyorDifference true f)):=by
    unfold actualPalmVerticalConveyorRaise actualCylinderCoefficientInner
    simp_rw [mul_sub]
    exact (actualCountableComplexPairCauchy _ _ (actualPinCreation_l2 _ _ (actualVerticalAnchorConveyorDifferenceL2 false f (actualReferenceVecL2 f))) (actualReferenceVecL2 g)).1.tsum_sub
      (actualCountableComplexPairCauchy _ _ (actualPinCreation_l2 _ _ (actualVerticalAnchorConveyorDifferenceL2 true f (actualReferenceVecL2 f))) (actualReferenceVecL2 g)).1
  simp_rw [he]
  change Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>actualCylinderCoefficientInner z.2 (actualPinCreation (squeezeSite (0,1)) (fun B=>actualCloudPermutation (actualPalmSiteEquiv .verticalForward) z.1 B-actualCloudPermutation tyEquiv z.1 B))-actualCylinderCoefficientInner z.2 (actualPinCreation (squeezeSite (0,-1)) (fun B=>actualCloudPermutation (actualPalmSiteEquiv .verticalForward).symm z.1 B-actualCloudPermutation tyEquiv.symm z.1 B)))
  exact (actualPinnedDifferencePairJointContinuous _ _ _).sub (actualPinnedDifferencePairJointContinuous _ _ _)

theorem actualPalmCutRaisingPhysicalPairContinuous (ρ:ℝ) (j:TaggedShiftKind):
    Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>actualCylinderCoefficientInner z.2
      (actualPalmCutRaisingPhysicalCoeff ρ j z.1)):=by
  have he (f g:GlobalCloudL2):actualCylinderCoefficientInner g (actualPalmCutRaisingPhysicalCoeff ρ j f)=
      (-2*(Real.sqrt (ρ*(1-ρ)):ℂ))*inner ℂ g (actualPalmCutRaiseCLM j f):=by
    unfold actualPalmCutRaisingPhysicalCoeff
    rw [actualCoefficientInnerScale,actualGlobalCloudInnerExact]
    rfl
  simp_rw [he]
  exact continuous_const.mul (continuous_snd.inner ((actualPalmCutRaiseCLM j).continuous.comp continuous_fst))

#print axioms actualPinnedDifferencePairJointContinuous
#print axioms actualPinOrdinaryDifferencePairContinuous
#print axioms actualPalmAxisAnchorOrdinaryDifferencePairContinuous
#print axioms actualPalmVerticalConveyorRaisePairContinuous
#print axioms actualPalmCutRaisingPhysicalPairContinuous
end
end ASEPTwoPin

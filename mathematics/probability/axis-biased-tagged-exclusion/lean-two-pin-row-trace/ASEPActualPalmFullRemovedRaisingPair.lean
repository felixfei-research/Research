import ASEPActualPalmCutRaisingSquaredGlobalSummable
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualCoefficientInnerAddL2 (g f h:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (hf:Summable fun B=>‖f B‖^2) (hh:Summable fun B=>‖h B‖^2):
    actualCylinderCoefficientInner g (fun B=>f B+h B)=actualCylinderCoefficientInner g f+actualCylinderCoefficientInner g h:=by
  unfold actualCylinderCoefficientInner
  simp_rw [mul_add]
  exact (actualCountableComplexPairCauchy f g hf hg).1.tsum_add (actualCountableComplexPairCauchy h g hh hg).1

theorem actualCoefficientInnerScale (g f:Finset Site→ℂ) (c:ℂ):
    actualCylinderCoefficientInner g (fun B=>c*f B)=c*actualCylinderCoefficientInner g f:=by
  unfold actualCylinderCoefficientInner
  rw [←tsum_mul_left]
  apply tsum_congr;intro B;ring

theorem actualPalmAxisAnchorOrdinaryL2 (a:Site) (j:Fin 2) (u:GlobalCloudL2):
    Summable fun B=>‖actualPalmAxisAnchorOrdinaryDifference a j u B‖^2:=by
  have hu:=actualReferenceVecL2 u
  unfold actualPalmAxisAnchorOrdinaryDifference
  apply actualL2_sub
  · exact actualL2_sub _ _ (actualPinCreation_l2 _ _ (actualDiagonalCloudDifference_l2 _ _ hu))
        (actualPinCreation_l2 _ _ (actualDiagonalCloudDifference_l2 _ _ hu))
  · exact actualL2_sub _ _ (actualPinCreation_l2 _ _ (actualDiagonalCloudDifference_l2 _ _ hu))
        (actualPinCreation_l2 _ _ (actualDiagonalCloudDifference_l2 _ _ hu))

theorem actualPalmVerticalConveyorRaiseL2 (u:GlobalCloudL2):
    Summable fun B=>‖actualPalmVerticalConveyorRaise u B‖^2:=by
  unfold actualPalmVerticalConveyorRaise
  exact actualL2_sub _ _ (actualPinCreation_l2 _ _ (actualVerticalAnchorConveyorDifferenceL2 false u (actualReferenceVecL2 u)))
    (actualPinCreation_l2 _ _ (actualVerticalAnchorConveyorDifferenceL2 true u (actualReferenceVecL2 u)))

theorem actualPalmCutRaisingPhysicalL2 (ρ:ℝ) (j:TaggedShiftKind) (u:GlobalCloudL2):
    Summable fun B=>‖actualPalmCutRaisingPhysicalCoeff ρ j u B‖^2:=by
  unfold actualPalmCutRaisingPhysicalCoeff
  apply actualL2_scale
  change Summable fun B=>‖actualPalmCutRaiseCLM j u B‖^2
  exact actualReferenceVecL2 _

def actualRemovedRaisingPair (ρ:ℝ) (p:Fin 4→ℝ) (u g:GlobalCloudL2):ℂ:=
  actualCylinderCoefficientInner g (fun B=>(ρ:ℂ)*actualPalmRemovedConnectorWeighted ρ p u B)

theorem actualPalmFullRemovedRaisingPair (ρ:ℝ) (p:Fin 4→ℝ) (a:Site) (n:ℕ) (u g:GlobalCloudL2)
    (hU:∀ B,B.card≠n→u B=0) (hG:∀ B,B.card≠n+1→g B=0):
    actualRemovedRaisingPair ρ p u g=
      -2*(Real.sqrt (ρ*(1-ρ)):ℂ)*actualPalmMergedPinPair ρ (actualPalmTaggedVelocity p) a u g+
      (-(ρ:ℂ)*(Real.sqrt (ρ*(1-ρ)):ℂ))*
        ((actualPalmTaggedVelocity p 0:ℂ)*actualCylinderCoefficientInner g (actualPalmAxisAnchorOrdinaryDifference a 0 u)+
         (actualPalmTaggedVelocity p 1:ℂ)*actualCylinderCoefficientInner g (actualPalmAxisAnchorOrdinaryDifference a 1 u)+
         (actualPalmTaggedVelocity p 1:ℂ)*actualCylinderCoefficientInner g (actualPalmVerticalConveyorRaise u))+
      (ρ:ℂ)*((actualPalmTaggedVelocity p 0:ℂ)*actualCylinderCoefficientInner g (actualPalmCutRaisingPhysicalCoeff ρ .horizontalForward u)+
        (actualPalmTaggedVelocity p 1:ℂ)*actualCylinderCoefficientInner g (actualPalmCutRaisingPhysicalCoeff ρ .verticalForward u)):=by
  let c:ℂ:=Real.sqrt (ρ*(1-ρ))
  let v:=actualPalmTaggedVelocity p
  let F:=actualPinCreation a (actualPalmMergedOrdinaryDriftCloud ρ v u)
  let O:=fun j:Fin 2=>actualPalmAxisAnchorOrdinaryDifference a j u
  let V:=actualPalmVerticalConveyorRaise u
  let J:=fun j:Fin 2=>actualPalmCutRaisingPhysicalCoeff ρ (actualPalmAxisForward j) u
  let A:=fun B=>(v 0:ℂ)*O 0 B+(v 1:ℂ)*O 1 B+(v 1:ℂ)*V B
  let D:=fun B=>(v 0:ℂ)*J 0 B+(v 1:ℂ)*J 1 B
  let X:=fun B=> -2*c*F B+(-(ρ:ℂ)*c)*A B+(ρ:ℂ)*D B
  have hF:=actualPinCreation_l2 a _ (actualReferenceVecL2 (actualPalmMergedOrdinaryDriftCloud ρ v u))
  have hO (j:Fin 2):Summable fun B=>‖O j B‖^2:=actualPalmAxisAnchorOrdinaryL2 a j u
  have hV:=actualPalmVerticalConveyorRaiseL2 u
  have hJ (j:Fin 2):Summable fun B=>‖J j B‖^2:=actualPalmCutRaisingPhysicalL2 ρ _ u
  have hA:Summable fun B=>‖A B‖^2:=actualL2_add _ _
    (actualL2_add _ _ (actualL2_scale _ _ (hO 0)) (actualL2_scale _ _ (hO 1))) (actualL2_scale _ _ hV)
  have hD:Summable fun B=>‖D B‖^2:=actualL2_add _ _ (actualL2_scale _ _ (hJ 0)) (actualL2_scale _ _ (hJ 1))
  have hg:=actualReferenceVecL2 g
  have he:actualRemovedRaisingPair ρ p u g=actualCylinderCoefficientInner g X:=by
    unfold actualRemovedRaisingPair actualCylinderCoefficientInner
    apply tsum_congr;intro B
    by_cases hB:B.card=n+1
    · have h:=actualPalmCommonPinPhysicalMergedRaise ρ p a n u hU B hB
      rw [Fin.sum_univ_two,Fin.sum_univ_two] at h
      unfold X A D F O V J c v
      simp only []
      rw [h]
      ring
    · rw [hG B hB,star_zero,zero_mul,zero_mul]
  rw [he]
  unfold X
  rw [actualCoefficientInnerAddL2 _ _ _ hg (actualL2_add _ _ (actualL2_scale _ _ hF) (actualL2_scale _ _ hA)) (actualL2_scale _ _ hD),
    actualCoefficientInnerAddL2 _ _ _ hg (actualL2_scale _ _ hF) (actualL2_scale _ _ hA)]
  simp_rw [actualCoefficientInnerScale]
  unfold A D
  rw [actualCoefficientInnerAddL2 _ _ _ hg (actualL2_add _ _ (actualL2_scale _ _ (hO 0)) (actualL2_scale _ _ (hO 1))) (actualL2_scale _ _ hV),
    actualCoefficientInnerAddL2 _ _ _ hg (actualL2_scale _ _ (hO 0)) (actualL2_scale _ _ (hO 1)),
    actualCoefficientInnerAddL2 _ _ _ hg (actualL2_scale _ _ (hJ 0)) (actualL2_scale _ _ (hJ 1))]
  simp_rw [actualCoefficientInnerScale]
  rfl

#print axioms actualPalmFullRemovedRaisingPair
end
end ASEPTwoPin

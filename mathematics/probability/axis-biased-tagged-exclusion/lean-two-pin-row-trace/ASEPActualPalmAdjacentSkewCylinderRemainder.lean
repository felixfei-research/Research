import ASEPActualPalmAdjacentRemainderContinuous
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

def actualPalmAdjacentNonStripForm (ρ:ℝ) (p:Fin 4→ℝ) (a:Site) (n:ℕ) (f g:GlobalCloudL2):ℂ:=
  let c:ℂ:=Real.sqrt (ρ*(1-ρ))
  let v:=actualPalmTaggedVelocity p
  c*actualBulkWeightedPair actualPalmBulkForwardSites (actualPalmBulkForwardWeight p) n f g-
      (c/(ρ:ℂ))*actualPalmMergedPinPair ρ v a f g-
      c/2*((v 0:ℂ)*actualCylinderCoefficientInner g (actualPalmAxisAnchorOrdinaryDifference a 0 f)+
        (v 1:ℂ)*actualCylinderCoefficientInner g (actualPalmAxisAnchorOrdinaryDifference a 1 f)+
        (v 1:ℂ)*actualCylinderCoefficientInner g (actualPalmVerticalConveyorRaise f))+
      (1/2:ℂ)*((v 0:ℂ)*actualCylinderCoefficientInner g (actualPalmCutRaisingPhysicalCoeff ρ .horizontalForward f)+
        (v 1:ℂ)*actualCylinderCoefficientInner g (actualPalmCutRaisingPhysicalCoeff ρ .verticalForward f))

theorem actualPalmBulkWeightedPairContinuous (n:ℕ) (p:Fin 4→ℝ):
    Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>actualBulkWeightedPair actualPalmBulkForwardSites (actualPalmBulkForwardWeight p) n z.1 z.2):=by
  unfold actualBulkWeightedPair
  apply continuous_finset_sum
  intro b hb
  have h:=actualPalmBulkForwardNeighbors b hb
  exact continuous_const.mul (actualBulkPhysicalPairContinuous n b h.1 h.2)

theorem actualPalmAdjacentNonStripFormContinuous (ρ:ℝ) (p:Fin 4→ℝ) (a:Site) (n:ℕ):
    Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>actualPalmAdjacentNonStripForm ρ p a n z.1 z.2):=by
  unfold actualPalmAdjacentNonStripForm
  dsimp only
  exact (((continuous_const.mul (actualPalmBulkWeightedPairContinuous n p)).sub
    (continuous_const.mul (actualPalmMergedPinPairContinuous ρ (actualPalmTaggedVelocity p) a))).sub
    (continuous_const.mul (((continuous_const.mul (actualPalmAxisAnchorOrdinaryDifferencePairContinuous a 0)).add
      (continuous_const.mul (actualPalmAxisAnchorOrdinaryDifferencePairContinuous a 1))).add
      (continuous_const.mul actualPalmVerticalConveyorRaisePairContinuous)))).add
    (continuous_const.mul ((continuous_const.mul (actualPalmCutRaisingPhysicalPairContinuous ρ .horizontalForward)).add
      (continuous_const.mul (actualPalmCutRaisingPhysicalPairContinuous ρ .verticalForward))))

theorem actualPalmAdjacentSkewCylinderExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (a:Site)
    (n:ℕ) (V W:Finset Site) (f g:GlobalCloudL2) (hf:∀B,B.card≠n→f B=0) (hg:∀B,B.card≠n+1→g B=0)
    (hF:∀B,¬B⊆V→f B=0) (hG:∀B,¬B⊆W→g B=0):
    actualPalmGraphSkewPair (g,actualPalmCylinderGeneratorLp ρ p W g hG) (f,actualPalmCylinderGeneratorLp ρ p V f hF)=
      actualPalmAdjacentNonStripForm ρ p a n f g+((actualPalmTaggedVelocity p 1:ℝ):ℂ)/2*actualStripCyclePair ρ hρ.le hρ1.le g f:=by
  have h:=actualPalmCylinderGraphBoundSkewExact ρ hρ hρ1 p V W f g hF hG
  unfold actualPalmNonStripRaisingPair at h
  rw [actualBulkPureRaisingWeightedPairExact ρ actualPalmBulkForwardSites (actualPalmBulkForwardWeight p) n f g
    actualPalmBulkForwardNeighbors hf hg (actualReferenceVecL2 g) (actualPalmReferenceEnergyFinite n f),
    actualPalmFullRemovedRaisingPair ρ p a n f g hf hg] at h
  unfold actualPalmAdjacentNonStripForm
  dsimp only
  have hr:(ρ:ℂ)≠0:=by exact_mod_cast hρ.ne'
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num:(2:ℂ)≠0) hr)
  push_cast at h ⊢
  field_simp [hr]
  linear_combination h

#print axioms actualPalmBulkWeightedPairContinuous
#print axioms actualPalmAdjacentNonStripFormContinuous
#print axioms actualPalmAdjacentSkewCylinderExact
end
end ASEPTwoPin

import ASEPActualPalmHomogeneousGraphCylinderBinding
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualPalmSameDegreeNonStripRemainder (ρ:ℝ) (p:Fin 4→ℝ) (n:ℕ) (f g:GlobalCloudL2):ℂ:=
  ((actualPalmTaggedVelocity p 0:ℝ):ℂ)/2*(actualFlatBulkPreserveDiscrepancy ρ n (1,0) (horizontalShiftEquiv 1) f g+
    actualPhysicalPinnedAnchorForm ρ .horizontalForward f g)+
  ((actualPalmTaggedVelocity p 1:ℝ):ℂ)/2*(actualFlatBulkPreserveDiscrepancy ρ n (0,1) tyEquiv f g+
    actualPhysicalPinnedAnchorForm ρ .verticalForward f g+(1-(ρ:ℂ))*actualMeanConveyorRemainderForm f g)

theorem actualPalmOrdinaryAxisEquiv (j:Fin 2):
    jointSiteShiftEquiv (Pi.single j (1:ℤ))=if j=0 then horizontalShiftEquiv 1 else tyEquiv:=by
  fin_cases j
  · apply Equiv.ext
    intro a
    rcases a with ⟨x,y⟩
    change (x+1,y+0)=(x+1,y)
    simp
  · apply Equiv.ext
    intro a
    rcases a with ⟨x,y⟩
    change (x+0,y+1)=(x,y+1)
    simp

theorem actualPalmMergedDriftSkewPair (ρ:ℝ) (v:Fin 2→ℝ) (f g:GlobalCloudL2):
    inner ℂ g (actualPalmMergedOrdinaryDriftCloud ρ v f)=
      (((ρ*v 0/2:ℝ):ℂ)*actualOrdinaryTranslationSkewPair (horizontalShiftEquiv 1) f g+
       ((ρ*v 1/2:ℝ):ℂ)*actualOrdinaryTranslationSkewPair tyEquiv f g):=by
  unfold actualPalmMergedOrdinaryDriftCloud actualPalmOrdinaryAxisSkewCloud actualOrdinaryTranslationSkewPair
  rw [Fin.sum_univ_two,inner_add_right,inner_smul_right,inner_smul_right]
  have he (j:Fin 2):jointSiteShiftEquiv (-(Pi.single j 1))=(jointSiteShiftEquiv (Pi.single j 1)).symm:=by
    simpa only [Equiv.symm_symm] using congrArg Equiv.symm (actualJointSiteShiftSymmNeg (Pi.single j 1))
  rw [he,he,actualPalmOrdinaryAxisEquiv,actualPalmOrdinaryAxisEquiv]
  simp

theorem actualPalmRemovedAnchorPreservingPair (ρ:ℝ) (j:TaggedShiftKind) (n:ℕ) (W:Finset Site) (f g:GlobalCloudL2)
    (hf:∀B,B.card≠n→f B=0) (hg:∀B,B.card≠n→g B=0) (hG:∀B,¬B⊆W→g B=0):
    actualCylinderCoefficientInner g (actualPalmRemovedConnectorAnchor ρ j f)=
      actualPhysicalPinnedAnchorForm ρ j f g+(1-(ρ:ℂ))*actualOrdinaryTranslationSkewPair (actualPalmSiteEquiv j) f g:=by
  rw [actualPhysicalPinnedAnchorFormExact ρ j n f g hf hg]
  unfold actualOrdinaryTranslationSkewPair
  rw [inner_sub_right,actualGlobalCloudInnerExact,actualGlobalCloudInnerExact]
  simp_rw [actualCylinderCoefficientInnerFiniteLeft W g _ hG]
  rw [←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro B hB
  change _=star (g B)*(actualPalmRemovedConnectorAnchor ρ j f B-(1-(ρ:ℂ))*(actualCloudPermutation (actualPalmSiteEquiv j) f B-
    actualCloudPermutation (actualPalmSiteEquiv j).symm f B))+(1-(ρ:ℂ))*(star (g B)*actualCloudPermutation (actualPalmSiteEquiv j) f B-
    star (g B)*actualCloudPermutation (actualPalmSiteEquiv j).symm f B)
  ring

theorem actualPalmSameDegreeSkewCylinderRemainderExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (n:ℕ) (V W:Finset Site) (f g:GlobalCloudL2) (hf:∀B,B.card≠n→f B=0) (hg:∀B,B.card≠n→g B=0)
    (hF:∀B,¬B⊆V→f B=0) (hG:∀B,¬B⊆W→g B=0):
    actualPalmGraphSkewPair (g,actualPalmCylinderGeneratorLp ρ p W g hG) (f,actualPalmCylinderGeneratorLp ρ p V f hF)-
      inner ℂ g (actualPalmMergedOrdinaryDriftCloud ρ (actualPalmTaggedVelocity p) f)=
      actualPalmSameDegreeNonStripRemainder ρ p n f g+((actualPalmTaggedVelocity p 1:ℝ):ℂ)/2*actualStripCyclePair ρ hρ.le hρ1.le g f:=by
  let v:=actualPalmTaggedVelocity p
  have h:=actualPalmCylinderGraphBoundSkewExact ρ hρ hρ1 p V W f g hF hG
  unfold actualPalmNonStripRaisingPair actualBulkPureRaisingWeightedPair actualRemovedRaisingPair at h
  simp only [actualPalmBulkForwardSites,Finset.sum_insert (show (1,0)∉({(0,1)}:Finset Site) by decide),Finset.sum_singleton,
    actualPalmBulkForwardWeight,if_pos rfl,if_neg (show ((0,1):Site)≠(1,0) by decide)] at h
  change _=(ρ:ℂ)*((v 0:ℂ)*actualHomogeneousPureBulkPair ρ (1,0) g f+(v 1:ℂ)*actualHomogeneousPureBulkPair ρ (0,1) g f)+
      actualCylinderCoefficientInner g (fun B=>(ρ:ℂ)*actualPalmRemovedConnectorWeighted ρ p f B)+
      ((ρ*v 1:ℝ):ℂ)*actualStripCyclePair ρ hρ.le hρ1.le g f at h
  have hRemoved:actualCylinderCoefficientInner g (fun B=>(ρ:ℂ)*actualPalmRemovedConnectorWeighted ρ p f B)=
      (ρ:ℂ)*((v 0:ℂ)*actualCylinderCoefficientInner g (actualPalmRemovedConnectorAnchor ρ .horizontalForward f)+
        (v 1:ℂ)*actualCylinderCoefficientInner g (actualPalmRemovedConnectorAnchor ρ .verticalForward f)):=by
    simp_rw [actualCylinderCoefficientInnerFiniteLeft W g _ hG]
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B hB
    rw [actualPalmRemovedConnectorWeightedAxes,Fin.sum_univ_two]
    change star (g B)*((ρ:ℂ)*((v 0:ℂ)*actualPalmRemovedConnectorAnchor ρ .horizontalForward f B+
      (v 1:ℂ)*actualPalmRemovedConnectorAnchor ρ .verticalForward f B))=_
    ring
  rw [hRemoved,actualPalmRemovedAnchorPreservingPair ρ .horizontalForward n W f g hf hg hG,
    actualPalmRemovedAnchorPreservingPair ρ .verticalForward n W f g hf hg hG] at h
  have hX:=actualFlatBulkPreserveDiscrepancyExact ρ n (1,0) (by norm_num [neighbor]) (by decide) (horizontalShiftEquiv 1) f g hf hg
  have hY:=actualFlatBulkPreserveDiscrepancyExact ρ n (0,1) (by norm_num [neighbor]) (by decide) tyEquiv f g hf hg
  change _=_ at hX hY
  rw [actualPalmMergedDriftSkewPair]
  unfold actualPalmSameDegreeNonStripRemainder actualMeanConveyorRemainderForm
  change _=(v 0:ℂ)/2*(_+_)+(v 1:ℂ)/2*(_+_+(1-(ρ:ℂ))*(_-_))+(v 1:ℂ)/2*_
  have hρc:(ρ:ℂ)≠0:=by exact_mod_cast hρ.ne'
  have hh:actualPalmSiteEquiv .horizontalForward=horizontalShiftEquiv 1:=rfl
  rw [hh] at h
  apply (mul_left_cancel₀ (mul_ne_zero (by norm_num: (2:ℂ)≠0) hρc))
  push_cast at h ⊢
  linear_combination h - (ρ:ℂ)*(v 0:ℂ)*hX-(ρ:ℂ)*(v 1:ℂ)*hY

#print axioms actualPalmOrdinaryAxisEquiv
#print axioms actualPalmMergedDriftSkewPair
#print axioms actualPalmRemovedAnchorPreservingPair
#print axioms actualPalmSameDegreeSkewCylinderRemainderExact
end
end ASEPTwoPin

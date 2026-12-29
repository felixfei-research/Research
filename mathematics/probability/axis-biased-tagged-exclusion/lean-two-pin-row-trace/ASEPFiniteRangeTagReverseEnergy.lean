import ASEPFiniteRangeTagTwoHopEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem asepFiniteRangeTagReverseEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (z:Site) (hz:z≠0):
    asepFiniteRangeCylinderTagNorm ρ V g hG (-z)=asepFiniteRangeCylinderTagNorm ρ V g hG z:=by
  let Z:=asepFiniteRangeCylinderTagPrefix ρ V g z 1
  let N:=asepFiniteRangeCylinderTagPrefix ρ V g (-z) (asepFiniteRangePalmEquiv z)
  have H:N= -Z:=by
    apply Subtype.ext
    apply lp.ext
    funext η
    change (N:ActualPalmBoundedObservable) η= -(Z:ActualPalmBoundedObservable) η
    unfold N Z
    rw [asepFiniteRangeCylinderTagPrefixEval ρ hρ hρ1 V g hG,asepFiniteRangeCylinderTagPrefixEval ρ hρ hρ1 V g hG,
        asepFiniteRangePalmEquivNeg,show asepFiniteRangePalmEquiv z*(asepFiniteRangePalmEquiv z).symm=1 from mul_inv_cancel _,
        one_mul]
    change (1-(actualBulkOccupancy (η (asepFiniteRangePalmEquiv z (squeezeSite (-z)))):ℂ))*
      (actualCylinderEval ρ _ V g η-actualCylinderEval ρ _ V g (η∘asepFiniteRangePalmEquiv z))=
      -((1-(actualBulkOccupancy (η (squeezeSite z)):ℂ))*
        (actualCylinderEval ρ _ V g (η∘asepFiniteRangePalmEquiv z)-actualCylinderEval ρ _ V g η))
    rw [asepFiniteRangePalmEquivLanding z hz]
    ring
  have h:=congrArg (fun A=>‖actualPalmSupClosureL2Map ρ hρ hρ1 A‖) H
  dsimp only at h
  rw [map_neg,norm_neg] at h
  unfold Z N at h
  rw [asepFiniteRangeCylinderTagPrefixL2Norm ρ hρ hρ1 V g hG,
    asepFiniteRangeCylinderTagPrefixL2Norm ρ hρ hρ1 V g hG] at h
  exact h

theorem asepFiniteRangeTagZeroEnergy (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):asepFiniteRangeCylinderTagNorm ρ V g hG 0=0:=by
  unfold asepFiniteRangeCylinderTagNorm
  have h0:actualPalmCylinderLp _ _ (asepFiniteRangeTagMarkSupport ρ V 0 g hG)=0:=by
    apply lp.ext
    funext B
    change asepFiniteRangeTagMark ρ 0 g B=0
    have he:actualCylinderPermutationDifference (asepFiniteRangePalmEquiv 0) g=0:=by
      funext C
      simp [actualCylinderPermutationDifference,actualCloudPermutation,asepFiniteRangePalmEquiv]
    unfold asepFiniteRangeTagMark
    rw [he]
    simp [actualVacancyBlock,actualPinCreation,pinSlice]
  rw [h0,norm_zero]

#print axioms asepFiniteRangeTagReverseEnergy
#print axioms asepFiniteRangeTagZeroEnergy
end
end ASEPTwoPin

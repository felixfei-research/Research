import ASEPActualPalmOrdinaryGlobalMixedBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmPhysicalMarkReversePermutation (ρ:ℝ) (j:TaggedShiftKind) (g:Finset Site→ℂ):
    actualPalmTaggedMarkOperator ρ (actualPalmReverseTagKind j) g=
      fun B=> -(actualCloudPermutation (actualPalmSiteEquiv j).symm (actualPalmTaggedMarkOperator ρ j g) B):=by
  let e:=actualPalmSiteEquiv j
  let a:=squeezeSite (actualPalmDirection j)
  let b:=squeezeSite (-actualPalmDirection j)
  have hba:e b=a:=actualPalmSiteReverseLanding j
  have he:actualPalmTaggedDifference (actualPalmReverseTagKind j) g=
      fun B=>actualCloudPermutation e.symm g B-g B:=by
    funext B;rw [actualPalmTaggedDifferenceExact,actualPalmReverseTagEquiv]
  have hdiff:actualPalmTaggedDifference j g=fun B=>actualCloudPermutation e g B-g B:=funext (actualPalmTaggedDifferenceExact j g)
  have hcov:actualCloudPermutation e.symm (actualVacancyBlock ρ a (actualPalmTaggedDifference j g))=
      actualVacancyBlock ρ b (actualCloudPermutation e.symm (actualPalmTaggedDifference j g)):=by
    funext B;rw [actualVacancyCloudPermutationCovariant ρ e.symm b (actualPalmTaggedDifference j g),Equiv.symm_symm,hba]
  have hneg:actualCloudPermutation e.symm (actualPalmTaggedDifference j g)= fun B=>g B-actualCloudPermutation e.symm g B:=by
    funext B;rw [hdiff];unfold actualCloudPermutation
    change g ((B.map e.toEmbedding).map e.symm.toEmbedding)-g (B.map e.toEmbedding)=g B-g (B.map e.toEmbedding)
    rw [Finset.map_map]
    have hh:e.toEmbedding.trans e.symm.toEmbedding=Function.Embedding.refl Site:=by apply Function.Embedding.ext;intro x;exact e.symm_apply_apply x
    rw [hh,Finset.map_refl]
  unfold actualPalmTaggedMarkOperator
  rw [actualPalmReverseTagDirection,he]
  change actualVacancyBlock ρ b (fun B=>actualCloudPermutation e.symm g B-g B)=fun B=> -(actualCloudPermutation e.symm (actualVacancyBlock ρ a (actualPalmTaggedDifference j g)) B)
  rw [hcov,hneg]
  rw [actualVacancyBlockSub,actualVacancyBlockSub]
  funext B;ring

theorem actualPalmPhysicalMarkReverseMass (ρ:ℝ) (j:TaggedShiftKind) (g:Finset Site→ℂ):
    (∑'B:Finset Site,ENNReal.ofReal (‖actualPalmTaggedMarkOperator ρ (actualPalmReverseTagKind j) g B‖^2))=
      ∑'B:Finset Site,ENNReal.ofReal (‖actualPalmTaggedMarkOperator ρ j g B‖^2):=by
  rw [actualPalmPhysicalMarkReversePermutation]
  simp only [norm_neg]
  exact (actualCylinderCloudEquiv (actualPalmSiteEquiv j)).tsum_eq (fun B:Finset Site=>ENNReal.ofReal (‖actualPalmTaggedMarkOperator ρ j g B‖^2))

#print axioms actualPalmPhysicalMarkReversePermutation
#print axioms actualPalmPhysicalMarkReverseMass
end
end ASEPTwoPin

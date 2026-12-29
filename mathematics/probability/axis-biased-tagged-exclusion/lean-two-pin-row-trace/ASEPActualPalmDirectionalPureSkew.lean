import ASEPActualPalmPureSkewConnector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualPalmBulkPureSkew (ρ:ℝ) (z x:Site) (g:Finset Site→ℂ) (B:Finset Site):ℂ:=
  if x=0 ∨ x= -z then 0 else actualPureSkewConnector ρ (squeezeSite x) (squeezeSite (x+z)) g B

def actualPalmTagPureSkew (ρ:ℝ) (j:TaggedShiftKind) (g:Finset Site→ℂ) (B:Finset Site):ℂ:=
  actualVacancyBlock ρ (squeezeSite (actualPalmDirection j)) (actualCloudPermutation (actualPalmSiteEquiv j) g) B-
  actualVacancyBlock ρ (squeezeSite (-actualPalmDirection j)) (actualCloudPermutation (actualPalmSiteEquiv j).symm g) B

theorem actualPalmBulkSiteSkewSplit (ρ:ℝ) (z:Site) (hz:z≠0) (x:Site) (g:Finset Site→ℂ) (B:Finset Site):
    actualPalmBulkSiteOperator ρ z x g B-actualPalmBulkSiteOperator ρ (-z) (x+z) g B=
      actualPalmBulkPureSkew ρ z x g B+actualPalmBulkSiteAdjointDefect ρ z x g B:=by
  unfold actualPalmBulkSiteOperator actualPalmBulkPureSkew actualPalmBulkSiteAdjointDefect
  have he:x+z=0↔x= -z:=⟨eq_neg_of_add_eq_zero_left,fun h=>by simp [h]⟩
  have he':x+z= - -z↔x=0:=by simp
  simp only [he,he',or_comm]
  split_ifs with h
  · ring
  · have hx:x≠0:=fun he=>h (Or.inr he)
    have hy:x+z≠0:=fun he=>h (Or.inl (eq_neg_of_add_eq_zero_left he))
    have hab:squeezeSite x≠squeezeSite (x+z):=by
      intro he
      have he':x=x+z:=by simpa [unSqueeze_squeeze x hx,unSqueeze_squeeze (x+z) hy] using congrArg unSqueezeSite he
      exact hz (add_left_cancel (show x+z=x+0 by simpa using he'.symm))
    simp only [add_neg_cancel_right]
    rw [actualBulkDirectedMarkSkewSplit ρ _ _ hab]
    ring

theorem actualPalmTagSkewSplit (ρ:ℝ) (j:TaggedShiftKind) (g:Finset Site→ℂ) (B:Finset Site):
    actualPalmTaggedMarkOperator ρ j g B-actualPalmTaggedMarkOperator ρ (actualPalmReverseTagKind j) g B=
    actualPalmTagPureSkew ρ j g B+
      (actualVacancyBlock ρ (squeezeSite (-actualPalmDirection j)) g B-
       actualVacancyBlock ρ (squeezeSite (actualPalmDirection j)) g B):=by
  unfold actualPalmTaggedMarkOperator actualPalmTagPureSkew
  have hd:∀k,actualPalmTaggedDifference k g=fun C=>actualCloudPermutation (actualPalmSiteEquiv k) g C-g C:=
    fun k=>funext (actualPalmTaggedDifferenceExact k g)
  rw [hd,hd,actualPalmReverseTagDirection,actualPalmReverseTagEquiv,
    actualVacancyBlockSub,actualVacancyBlockSub]
  ring

#print axioms actualPalmBulkSiteSkewSplit
#print axioms actualPalmTagSkewSplit
end
end ASEPTwoPin

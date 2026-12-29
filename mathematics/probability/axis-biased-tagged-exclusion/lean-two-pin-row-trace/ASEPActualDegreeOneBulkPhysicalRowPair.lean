import ASEPActualDegreeOneBulkSqueezedPairDual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualDegreeOneBulkSitePairCoeff (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (z:Site) (hz:z≠0)
    (u:JointOrbitSeq) (x:Site) (B:Finset Site) (hB:B.card=2):
    actualPalmBulkSiteOperator ρ z x (actualDegreeOneCloudCoeff u) B=
      if x=0∨x= -z then 0 else if B={squeezeSite x,squeezeSite (x+z)} then
        -(Real.sqrt (ρ*(1-ρ)):ℂ)*(u (actualPalmSiteIndex (squeezeSite (x+z)))-u (actualPalmSiteIndex (squeezeSite x))) else 0:=by
  unfold actualPalmBulkSiteOperator
  by_cases hx:x=0∨x= -z
  · simp [hx]
  · rw [if_neg hx,if_neg hx]
    have h0:x≠0:=fun h=>hx (Or.inl h)
    have h1:x+z≠0:=fun h=>hx (Or.inr (eq_neg_of_add_eq_zero_left h))
    have hab:squeezeSite x≠squeezeSite (x+z):=by
      intro h
      have hh:=congrArg unSqueezeSite h
      rw [unSqueeze_squeeze _ h0,unSqueeze_squeeze _ h1] at hh
      exact hz (add_left_cancel (show x+z=x+0 by simpa using hh.symm))
    rw [actualDegreeOneBulkDirectedFormula ρ hρ hρ1 _ _ hab]
    have he:B≠∅:=by intro h;rw [h] at hB;simp at hB
    have ha:B≠{squeezeSite x}:=by intro h;rw [h] at hB;simp at hB
    have hb:B≠{squeezeSite (x+z)}:=by intro h;rw [h] at hB;simp at hB
    simp [he,ha,hb]

theorem actualDegreeOneBulkInsertionZero (u:JointOrbitSeq) (B:Finset Site) (hB:B.card=2) (x:Site):
    actualPalmInsertionCoefficient (actualDegreeOneCloudCoeff u) B x=0:=by
  unfold actualPalmInsertionCoefficient
  split_ifs
  · rfl
  · unfold actualDegreeOneCloudCoeff
    rw [dif_neg]
    have h:=Finset.card_le_card (Finset.subset_insert (squeezeSite x) B)
    omega

theorem actualDegreeOneBulkRemainderDegreeTwo (ρ:ℝ) (z x:Site) (u:JointOrbitSeq) (B:Finset Site) (hB:B.card=2):
    actualPalmBulkRowRemainder ρ z x (actualDegreeOneCloudCoeff u) B=
      actualPalmBulkSiteOperator ρ z x (actualDegreeOneCloudCoeff u) B:=by
  unfold actualPalmBulkRowRemainder actualPuncturedDifference
  simp [actualDegreeOneBulkInsertionZero u B hB]

def actualDegreeOneBulkPhysicalRow (ρ:ℝ) (z:Site) (u:JointOrbitSeq) (B:Finset Site):ℂ:=
  ∑x∈actualPalmBulkAffectedSites B z,actualPalmBulkSiteOperator ρ z x (actualDegreeOneCloudCoeff u) B

theorem actualDegreeOneBulkPhysicalRowTsum (ρ:ℝ) (z:Site) (hz:z≠0) (u:JointOrbitSeq) (B:Finset Site) (hB:B.card=2):
    actualDegreeOneBulkPhysicalRow ρ z u B=∑'x:Site,actualPalmBulkSiteOperator ρ z x (actualDegreeOneCloudCoeff u) B:=by
  unfold actualDegreeOneBulkPhysicalRow
  symm
  apply tsum_eq_sum
  intro x hx
  rw [←actualDegreeOneBulkRemainderDegreeTwo ρ z x u B hB]
  exact actualPalmBulkRowRemainderOutside ρ z hz x _ B hx

#print axioms actualDegreeOneBulkSitePairCoeff
#print axioms actualDegreeOneBulkRemainderDegreeTwo
#print axioms actualDegreeOneBulkPhysicalRowTsum
end
end ASEPTwoPin

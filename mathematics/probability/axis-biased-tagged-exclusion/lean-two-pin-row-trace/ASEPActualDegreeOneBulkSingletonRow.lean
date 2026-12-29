import ASEPActualDegreeOneTrueRaisingResidualLimit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualDegreeOneInsertionSupportSingleton (u:JointOrbitSeq) (a x:Site):
    actualPalmInsertionCoefficient (actualDegreeOneCloudCoeff u) {a} x=
      if x=unSqueezeSite a then u (actualPalmSiteIndex a) else 0:=by
  unfold actualPalmInsertionCoefficient
  by_cases h:x=0
  · subst x
    simp [show 0≠unSqueezeSite a from (unSqueezeSite_nonzero a).symm]
  · rw [if_neg h]
    by_cases he:x=unSqueezeSite a
    · subst x;rw [squeeze_unSqueeze,if_pos rfl];simp [actualDegreeOneCloudCoeff_singleton]
    · rw [if_neg he]
      have hh:squeezeSite x≠a:=by
        intro he';apply he;rw [←he',unSqueeze_squeeze x h]
      unfold actualDegreeOneCloudCoeff
      rw [dif_neg]
      rw [Finset.card_insert_of_notMem (by simp [hh])]
      simp

theorem actualDegreeOneInsertionDifferenceOutsideSingleton (u:JointOrbitSeq) (a z x:Site)
    (hx:x∉actualPalmBulkAffectedSites {a} z):
    actualPuncturedDifference z (actualPalmInsertionCoefficient (actualDegreeOneCloudCoeff u) {a}) x=0:=by
  unfold actualPuncturedDifference
  split_ifs
  · rfl
  · have h1:x≠unSqueezeSite a:=by intro h;apply hx;unfold actualPalmBulkAffectedSites;rw [h];simp
    have h2:x+z≠unSqueezeSite a:=by
      intro h;apply hx
      unfold actualPalmBulkAffectedSites
      apply Finset.mem_union_right
      exact Finset.mem_map.mpr ⟨unSqueezeSite a,by simp,by simp [Equiv.subRight_apply,←h]⟩
    rw [actualDegreeOneInsertionSupportSingleton u a (x+z),actualDegreeOneInsertionSupportSingleton u a x,if_neg h2,if_neg h1,sub_self]

theorem actualDegreeOneGlobalBulkSingletonRow (ρ:ℝ) (z:Site) (hz:z≠0) (u:JointOrbitSeq) (a:Site):
    actualPalmGlobalBulkRow ρ z (actualDegreeOneCloudCoeff u) {a}=
      ∑x∈actualPalmBulkAffectedSites {a} z,actualPalmBulkSiteOperator ρ z x (actualDegreeOneCloudCoeff u) {a}:=by
  let f:=actualDegreeOneCloudCoeff u
  let s:ℂ:=Real.sqrt (ρ*(1-ρ))
  let D:=actualPuncturedDifference z (actualPalmInsertionCoefficient f {a})
  have hs:Summable (actualPalmInsertionCoefficient f {a}):=summable_of_ne_finset_zero (s:={unSqueezeSite a}) (fun x hx=>by
      rw [actualDegreeOneInsertionSupportSingleton];exact if_neg (by simpa using hx))
  have hd: (∑x∈actualPalmBulkAffectedSites {a} z,D x)=f (insert (squeezeSite (-z)) {a})-f (insert (squeezeSite z) {a}):=by
    rw [←tsum_eq_sum (L:=SummationFilter.unconditional Site) (f:=D) (s:=actualPalmBulkAffectedSites {a} z) (actualDegreeOneInsertionDifferenceOutsideSingleton u a z)]
    unfold D
    rw [actualPuncturedDivergence z hz _ hs (by simp [actualPalmInsertionCoefficient])]
    simp [actualPalmInsertionCoefficient,hz,neg_ne_zero.mpr hz]
  unfold actualPalmGlobalBulkRow actualPalmBulkRowRemainder
  rw [Finset.sum_sub_distrib,←Finset.mul_sum]
  change (∑x∈actualPalmBulkAffectedSites {a} z,actualPalmBulkSiteOperator ρ z x f {a})-s*(∑x∈actualPalmBulkAffectedSites {a} z,D x)+s*(f (insert (squeezeSite (-z)) {a})-f (insert (squeezeSite z) {a}))=_
  rw [hd]
  ring

#print axioms actualDegreeOneInsertionSupportSingleton
#print axioms actualDegreeOneGlobalBulkSingletonRow
end
end ASEPTwoPin

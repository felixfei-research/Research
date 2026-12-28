import ASEPActualDegreeOneBulkPhysicalFormula
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualDegreeOneTaggedDifferenceSingleton (j:TaggedShiftKind) (u:JointOrbitSeq) (x:Site):
    actualPalmTaggedDifference j (actualDegreeOneCloudCoeff u) {x}=
      u (actualPalmSiteIndex ((actualPalmSiteEquiv j).symm x))-u (actualPalmSiteIndex x):=by
  rw [actualPalmTaggedDifferenceExact]
  unfold actualCloudPermutation
  simp only [Finset.map_singleton,Equiv.toEmbedding_apply,actualDegreeOneCloudCoeff_singleton]

theorem actualDegreeOneTaggedDifferenceOther (j:TaggedShiftKind) (u:JointOrbitSeq) (B:Finset Site) (h:B.card≠1):
    actualPalmTaggedDifference j (actualDegreeOneCloudCoeff u) B=0:=by
  rw [actualPalmTaggedDifferenceExact]
  unfold actualCloudPermutation
  simp [actualDegreeOneCloudCoeff,h]

theorem actualDegreeOneTaggedMarkSingleton (ρ:ℝ) (j:TaggedShiftKind) (u:JointOrbitSeq) (x:Site):
    let a:=squeezeSite (actualPalmDirection j)
    actualPalmTaggedMarkOperator ρ j (actualDegreeOneCloudCoeff u) {x}=
      (if x=a then (ρ:ℂ) else 1-(ρ:ℂ))*
      (u (actualPalmSiteIndex ((actualPalmSiteEquiv j).symm x))-u (actualPalmSiteIndex x)):=by
  dsimp only
  let a:=squeezeSite (actualPalmDirection j)
  change actualVacancyBlock ρ a (actualPalmTaggedDifference j (actualDegreeOneCloudCoeff u)) {x}=(if x=a then (ρ:ℂ) else 1-(ρ:ℂ))*(u (actualPalmSiteIndex ((actualPalmSiteEquiv j).symm x))-u (actualPalmSiteIndex x))
  by_cases h:x=a
  · subst x
    rw [actualVacancyBlock_occ _ _ _ _ (by simp),Finset.erase_singleton,actualDegreeOneTaggedDifferenceOther j u ∅ (by simp),actualDegreeOneTaggedDifferenceSingleton]
    simp
  · rw [actualVacancyBlock_empty _ _ _ _ (by simpa using Ne.symm h),actualDegreeOneTaggedDifferenceOther j u (insert a {x})
        (by rw [Finset.card_insert_of_notMem (by simpa using Ne.symm h)];simp),actualDegreeOneTaggedDifferenceSingleton]
    simp [h]

theorem actualDegreeOneTaggedMarkPair (ρ:ℝ) (j:TaggedShiftKind) (u:JointOrbitSeq) (x y:Site) (hxy:x≠y):
    let a:=squeezeSite (actualPalmDirection j)
    let s:ℂ:=Real.sqrt (ρ*(1-ρ))
    actualPalmTaggedMarkOperator ρ j (actualDegreeOneCloudCoeff u) {x,y}=
      if x=a then -s*(u (actualPalmSiteIndex ((actualPalmSiteEquiv j).symm y))-u (actualPalmSiteIndex y))
      else if y=a then -s*(u (actualPalmSiteIndex ((actualPalmSiteEquiv j).symm x))-u (actualPalmSiteIndex x)) else 0:=by
  dsimp only
  let a:=squeezeSite (actualPalmDirection j)
  let s:ℂ:=Real.sqrt (ρ*(1-ρ))
  have hc:({x,y}:Finset Site).card≠1:=by rw [Finset.card_insert_of_notMem (by simpa using hxy)];simp
  change actualVacancyBlock ρ a (actualPalmTaggedDifference j (actualDegreeOneCloudCoeff u)) {x,y}=if x=a then -s*(u (actualPalmSiteIndex ((actualPalmSiteEquiv j).symm y))-u (actualPalmSiteIndex y)) else if y=a then -s*(u (actualPalmSiteIndex ((actualPalmSiteEquiv j).symm x))-u (actualPalmSiteIndex x)) else 0
  by_cases hx:x=a
  · subst x
    rw [actualVacancyBlock_occ _ _ _ _ (by simp),actualDegreeOneTaggedDifferenceOther _ _ _ hc,
      show ({a,y}:Finset Site).erase a={y} by simp [hxy],actualDegreeOneTaggedDifferenceSingleton]
    simp [s]
  by_cases hy:y=a
  · subst y
    rw [actualVacancyBlock_occ _ _ _ _ (by simp),actualDegreeOneTaggedDifferenceOther _ _ _ hc,
      show ({x,a}:Finset Site).erase a={x} by
        ext q
        simp
        constructor
        · tauto
        · intro h
          subst q
          exact ⟨hx,Or.inl rfl⟩,actualDegreeOneTaggedDifferenceSingleton]
    simp [hx,s]
  · rw [actualVacancyBlock_empty _ _ _ _ (by simp [Ne.symm hx,Ne.symm hy]),actualDegreeOneTaggedDifferenceOther _ _ _ hc,
      actualDegreeOneTaggedDifferenceOther j u (insert a {x,y}) (by rw [Finset.card_insert_of_notMem (by simp [Ne.symm hx,Ne.symm hy]),Finset.card_insert_of_notMem (by simp [hxy])];simp)]
    simp [hx,hy]

theorem actualDegreeOneTaggedMarkEmpty (ρ:ℝ) (j:TaggedShiftKind) (u:JointOrbitSeq):
    let a:=squeezeSite (actualPalmDirection j)
    actualPalmTaggedMarkOperator ρ j (actualDegreeOneCloudCoeff u) ∅=
      -(Real.sqrt (ρ*(1-ρ)):ℂ)*(u (actualPalmSiteIndex ((actualPalmSiteEquiv j).symm a))-u (actualPalmSiteIndex a)):=by
  dsimp only
  unfold actualPalmTaggedMarkOperator
  rw [actualVacancyBlock_empty _ _ _ _ (by simp),actualDegreeOneTaggedDifferenceOther _ _ _ (by simp)]
  change (1-(ρ:ℂ))*0-(Real.sqrt (ρ*(1-ρ)):ℂ)*actualPalmTaggedDifference j (actualDegreeOneCloudCoeff u) {squeezeSite (actualPalmDirection j)}=_
  rw [actualDegreeOneTaggedDifferenceSingleton]
  ring

#print axioms actualDegreeOneTaggedDifferenceSingleton
#print axioms actualDegreeOneTaggedMarkSingleton
#print axioms actualDegreeOneTaggedMarkPair
#print axioms actualDegreeOneTaggedMarkEmpty
end
end ASEPTwoPin

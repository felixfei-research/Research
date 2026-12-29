import ASEPActualDegreeOneBulkSingletonExplicit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualDegreeOneCompletedMove (u:JointOrbitSeq) (j:TaggedShiftKind) (a:Site):ℂ:=
  u (actualPalmSiteIndex (actualPalmSiteEquiv j a))-u (actualPalmSiteIndex a)

def actualDegreeOneCompletedPin (u:JointOrbitSeq) (j:TaggedShiftKind) (a:Site):ℂ:=
  if a=squeezeSite (-actualPalmDirection j) then actualDegreeOneCompletedMove u j a else 0

theorem actualDegreeOnePhysicalMoveCompleted (u:JointOrbitSeq) (j:TaggedShiftKind) (a:Site):
    actualDegreeOnePhysicalMoveDifference u (actualPalmDirection j) a=
      actualDegreeOneCompletedMove u j a-actualDegreeOneCompletedPin u j a:=by
  let z:=actualPalmDirection j
  have hn:z≠0:=actualPalmDirection_nonzero j
  have hiff:unSqueezeSite a= -z↔a=squeezeSite (-z):=by
    constructor
    · intro h;rw [←h,squeeze_unSqueeze]
    · intro h;rw [h,unSqueeze_squeeze _ (neg_ne_zero.mpr hn)]
  unfold actualDegreeOnePhysicalMoveDifference actualDegreeOneCompletedPin actualDegreeOneCompletedMove
  change (if unSqueezeSite a= -z then 0 else _) = _-(if a=squeezeSite (-z) then _ else 0)
  by_cases h:unSqueezeSite a= -z
  · rw [if_pos h,if_pos (hiff.mp h),sub_self]
  · rw [if_neg h,if_neg (fun hh=>h (hiff.mpr hh)),sub_zero,actualPalmSiteEquiv_exact]
    unfold actualPalmSqueezedSiteShift physicalPalmSiteShift
    change _=u (actualPalmSiteIndex (squeezeSite (if unSqueezeSite a=(-z.1,-z.2) then z else _)))-u (actualPalmSiteIndex a)
    rw [if_neg (show unSqueezeSite a≠(-z.1,-z.2) from h)]
    rfl

theorem actualDegreeOneCompletedSingletonOperator (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (u:JointOrbitSeq) (j:TaggedShiftKind) (a:Site):
    actualPalmGlobalBulkRow ρ (actualPalmDirection j) (actualDegreeOneCloudCoeff u) {a}+
      actualPalmTaggedMarkOperator ρ j (actualDegreeOneCloudCoeff u) {a}=
      (1-(ρ:ℂ))*actualDegreeOneCompletedMove u j a+
      actualDegreeOneCompletedMove u (actualPalmReverseTagKind j) a-
      (1-(ρ:ℂ))*(actualDegreeOneCompletedPin u j a+actualDegreeOneCompletedPin u (actualPalmReverseTagKind j) a):=by
  rw [actualDegreeOneGlobalBulkSingletonExplicit ρ hρ hρ1 _ (actualPalmDirection_nonzero j) u a,
    actualDegreeOnePhysicalMoveCompleted,←actualPalmReverseTagDirection j,actualDegreeOnePhysicalMoveCompleted,
    actualDegreeOneTaggedMarkSingleton]
  rw [←actualPalmReverseTagEquiv j]
  unfold actualDegreeOneCompletedPin actualDegreeOneCompletedMove
  rw [actualPalmReverseTagDirection,neg_neg]
  by_cases h:a=squeezeSite (actualPalmDirection j)
  · simp only [h,if_pos rfl]
    split_ifs <;> ring
  · rw [if_neg h,if_neg h]
    split_ifs <;> ring

#print axioms actualDegreeOnePhysicalMoveCompleted
#print axioms actualDegreeOneCompletedSingletonOperator
end
end ASEPTwoPin

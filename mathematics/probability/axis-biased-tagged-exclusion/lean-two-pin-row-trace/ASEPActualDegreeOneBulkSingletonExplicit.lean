import ASEPActualDegreeOneBulkSingletonRow
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualDegreeOnePhysicalMoveDifference (u:JointOrbitSeq) (z a:Site):ℂ:=
  let x:=unSqueezeSite a
  if x= -z then 0 else u (actualPalmSiteIndex (squeezeSite (x+z)))-u (actualPalmSiteIndex a)

theorem actualDegreeOneGlobalBulkSingletonExplicit (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (z:Site) (hz:z≠0) (u:JointOrbitSeq) (a:Site):
    actualPalmGlobalBulkRow ρ z (actualDegreeOneCloudCoeff u) {a}=
      (1-(ρ:ℂ))*actualDegreeOnePhysicalMoveDifference u z a+(ρ:ℂ)*actualDegreeOnePhysicalMoveDifference u (-z) a:=by
  rw [actualDegreeOneGlobalBulkSingletonRow ρ z hz u a]
  let x:=unSqueezeSite a
  have h0:x≠0:=unSqueezeSite_nonzero a
  have hne:x-z≠x:=by intro h;apply hz;exact sub_eq_self.mp h
  have hset:actualPalmBulkAffectedSites {a} z={x,x-z}:=by
    unfold actualPalmBulkAffectedSites
    simp [x,Equiv.subRight_apply]
    ext t;simp [or_comm]
  rw [hset,Finset.sum_insert (by simpa using Ne.symm hne),Finset.sum_singleton]
  have hF:actualPalmBulkSiteOperator ρ z x (actualDegreeOneCloudCoeff u) {a}=
      (1-(ρ:ℂ))*actualDegreeOnePhysicalMoveDifference u z a:=by
    unfold actualPalmBulkSiteOperator actualDegreeOnePhysicalMoveDifference
    change (if x=0∨x= -z then (0:Finset Site→ℂ) else _) {a}=(1-(ρ:ℂ))*(if x= -z then 0 else _)
    by_cases hx:x= -z
    · simp [hx]
    · rw [if_neg (by tauto),if_neg hx,show squeezeSite x=a from squeeze_unSqueeze a]
      have hnext:x+z≠0:=fun h=>hx (eq_neg_of_add_eq_zero_left h)
      have hab:a≠squeezeSite (x+z):=by
        intro he
        have hh:=congrArg unSqueezeSite he
        rw [unSqueeze_squeeze _ hnext] at hh
        exact hz (add_left_cancel (show x+z=x+0 by simpa [x] using hh.symm))
      exact (actualDegreeOneBulkDirectedEndpoints ρ hρ hρ1 a (squeezeSite (x+z)) hab u).2.1
  have hB:actualPalmBulkSiteOperator ρ z (x-z) (actualDegreeOneCloudCoeff u) {a}=
      (ρ:ℂ)*actualDegreeOnePhysicalMoveDifference u (-z) a:=by
    unfold actualPalmBulkSiteOperator actualDegreeOnePhysicalMoveDifference
    change (if x-z=0∨x-z= -z then (0:Finset Site→ℂ) else _) {a}=(ρ:ℂ)*(if x= - -z then 0 else _)
    by_cases hx:x=z
    · simp [hx]
    · have hxz:x-z≠0:=sub_ne_zero.mpr hx
      have hxm:x-z≠ -z:=by intro h;apply h0;have h':=congrArg (fun t:Site=>t+z) h;simpa using h'
      rw [if_neg (by tauto),neg_neg,if_neg hx,sub_add_cancel,show squeezeSite x=a from squeeze_unSqueeze a]
      have hab:squeezeSite (x-z)≠a:=by
        intro he
        have hh:=congrArg unSqueezeSite he
        rw [unSqueeze_squeeze _ hxz] at hh
        exact hne hh
      rw [(actualDegreeOneBulkDirectedEndpoints ρ hρ hρ1 _ a hab u).2.2.1]
      rw [←sub_eq_add_neg]
      ring
  rw [hF,hB]

#print axioms actualDegreeOneGlobalBulkSingletonExplicit
end
end ASEPTwoPin

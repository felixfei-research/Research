import ASEPActualDegreeOneSkewPlaquetteEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualDegreeOneCompletedNorthEdge (E:Site→Site→ℂ) (a:Site):
    E a (actualPalmSiteEquiv .verticalForward a)=
      actualDegreeOneSqueezedEdge E (0,1) a+(if a=(0,-1) then E (0,-1) (0,1) else 0):=by
  rw [actualPalmSiteEquiv_exact]
  unfold actualPalmSqueezedSiteShift physicalPalmSiteShift actualDegreeOneSqueezedEdge
  have hiff:unSqueezeSite a=(0,-1)↔a=(0,-1):=by
    constructor
    · intro h
      rw [←squeeze_unSqueeze a,h];rfl
    · intro h;subst a;rfl
  by_cases h:a=(0,-1)
  · subst a;norm_num [actualPalmDirection,unSqueezeSite,squeezeSite]
  · have hx:unSqueezeSite a≠(0,-1):=fun hh=>h (hiff.mp hh)
    have hn:unSqueezeSite a≠ -(0,1):=hx
    change E a (squeezeSite (if unSqueezeSite a=(0,-1) then (0,1) else _))=(if unSqueezeSite a= -(0,1) then 0 else _)+_
    rw [if_neg hx,if_neg hn,if_neg h,add_zero]
    rfl

theorem actualDegreeOneCompletedNorthStripFinite (E:Site→Site→ℂ) (hE:∀a b,E b a= -E a b) (R:Finset Site)
    (hR:∀a∉R,∀b,E a b=0):
    ∃N:ℕ,
      (∑'a:Site,E a (actualPalmSiteEquiv .verticalForward a))-(∑'a:Site,E a (a+(0,1)))=
      (∑j∈Finset.range N,(actualDegreeOneStripLowerCycle E j+actualDegreeOneStripUpperCycle E j-actualDegreeOneStripPlaquette E j))-
       actualDegreeOneStripEndpoint E:=by
  let N:ℕ:=(∑x∈R,x.1.natAbs)+1
  have hz (a b:Site) (ha:N≤a.1.natAbs):E a b=0:=by
    apply hR
    intro hh
    have h:=Finset.single_le_sum (f:=fun x:Site=>x.1.natAbs) (fun _ _=>Nat.zero_le _) hh
    change a.1.natAbs≤∑x∈R,x.1.natAbs at h
    dsimp [N] at ha
    omega
  have hP:Summable (fun a:Site=>actualDegreeOneSqueezedEdge E (0,1) a):=
    summable_of_ne_finset_zero (s:=R) (fun a ha=>by unfold actualDegreeOneSqueezedEdge;split_ifs <;> simp [hR a ha])
  have hD:Summable (fun a:Site=>if a=(0,-1) then E (0,-1) (0,1) else 0):=
    summable_of_ne_finset_zero (s:=({(0,-1)}:Finset Site)) (fun a ha=>by
      have h:a≠(0,-1):=by simpa using ha
      exact if_neg h)
  refine ⟨N,?_⟩
  simp_rw [actualDegreeOneCompletedNorthEdge]
  rw [hP.tsum_add hD,tsum_ite_eq]
  rw [show (∑'a:Site,actualDegreeOneSqueezedEdge E (0,1) a)+E (0,-1) (0,1)-(∑'a:Site,E a (a+(0,1)))=
    ((∑'a:Site,actualDegreeOneSqueezedEdge E (0,1) a)-(∑'a:Site,E a (a+(0,1))))+E (0,-1) (0,1) by ring]
  rw [actualBulkNorthPairSumDifference E R hR]
  rw [tsum_eq_sum (s:=Finset.range N) (fun j hj=>by
    have h:N≤j:=by simpa [Finset.mem_range] using hj
    have hl:N≤(actualDegreeOneStripL (j+1)).1.natAbs:=by simp [actualDegreeOneStripL];omega
    have hm:N≤(actualDegreeOneStripM j).1.natAbs:=by simpa [actualDegreeOneStripM] using h
    simp [actualDegreeOneStripRaw,hz _ _ hl,hz _ _ hm])]
  rw [actualDegreeOneStripFiniteTelescoping E hE N]
  have htail:E (actualDegreeOneStripM N) (actualDegreeOneStripH N)=0:=hz _ _ (by simp [actualDegreeOneStripM])
  rw [htail]
  change _-E (0,-1) (0,1)+0+E (0,-1) (0,1)=_
  ring

#print axioms actualDegreeOneCompletedNorthEdge
#print axioms actualDegreeOneCompletedNorthStripFinite
end
end ASEPTwoPin

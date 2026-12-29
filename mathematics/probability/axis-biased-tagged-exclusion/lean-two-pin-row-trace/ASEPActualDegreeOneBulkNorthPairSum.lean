import ASEPActualDegreeOneBulkStripGlobalFiniteSupport
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualBulkNorthLowerDiff (E:Site→Site→ℂ) (a:Site):ℂ:=
  if a.2= -1 ∧ 0<a.1 then E a (a.1-1,0)-E a (a+(0,1)) else 0

def actualBulkNorthUpperDiff (E:Site→Site→ℂ) (a:Site):ℂ:=
  if a.2=0 ∧ 0≤a.1 then E a (a.1+1,1)-E a (a+(0,1)) else 0

theorem actualBulkNorthDifferenceSplit (E:Site→Site→ℂ) (a:Site):
    actualDegreeOneSqueezedEdge E (0,1) a-E a (a+(0,1))=
    actualBulkNorthLowerDiff E a+actualBulkNorthUpperDiff E a-
      (if a=(0,-1) then E a (a+(0,1)) else 0):=by
  rcases a with ⟨x,y⟩
  rw [actualDegreeOneSqueezedNorth]
  unfold actualBulkNorthLowerDiff actualBulkNorthUpperDiff
  by_cases hm:y= -1
  · subst y
    by_cases hx:x=0
    · subst x;norm_num
    · by_cases hp:0<x <;> simp [hx,hp]
  · by_cases hy:y=0
    · subst y;by_cases hx:0≤x <;> simp [hx]
    · simp [hm,hy]

theorem actualBulkNorthLowerSum (E:Site→Site→ℂ):
    (∑' a:Site,actualBulkNorthLowerDiff E a)=
      ∑'j:ℕ,(E (actualDegreeOneStripL (j+1)) (actualDegreeOneStripM j)-
        E (actualDegreeOneStripL (j+1)) (actualDegreeOneStripM (j+1))):=by
  let k:ℕ→Site:=fun j=>actualDegreeOneStripL (j+1)
  have hk:Function.Injective k:=by intro i j h;have h':=(congrArg Prod.fst h);simp [k,actualDegreeOneStripL] at h';omega
  have hs:Function.support (actualBulkNorthLowerDiff E)⊆Set.range k:=by
    rintro ⟨x,y⟩ h
    have hh:y= -1∧0<x:=by
      by_contra hn
      apply h
      simp [actualBulkNorthLowerDiff,hn]
    refine ⟨(x-1).toNat,?_⟩
    simp [k,actualDegreeOneStripL,hh.1]
    omega
  rw [←hk.tsum_eq hs]
  apply tsum_congr
  intro j
  have hj:0<(j:ℤ)+1:=by omega
  simp [actualBulkNorthLowerDiff,k,actualDegreeOneStripL,actualDegreeOneStripM,hj]

theorem actualBulkNorthUpperSum (E:Site→Site→ℂ):
    (∑' a:Site,actualBulkNorthUpperDiff E a)=
      ∑'j:ℕ,(E (actualDegreeOneStripM j) (actualDegreeOneStripH (j+1))-
        E (actualDegreeOneStripM j) (actualDegreeOneStripH j)):=by
  let k:ℕ→Site:=actualDegreeOneStripM
  have hk:Function.Injective k:=by intro i j h;have h':=(congrArg Prod.fst h);simp [k,actualDegreeOneStripM] at h';omega
  have hs:Function.support (actualBulkNorthUpperDiff E)⊆Set.range k:=by
    rintro ⟨x,y⟩ h
    have hh:y=0∧0≤x:=by
      by_contra hn
      apply h
      simp [actualBulkNorthUpperDiff,hn]
    refine ⟨x.toNat,?_⟩
    simp [k,actualDegreeOneStripM,hh.1,hh.2]
  rw [←hk.tsum_eq hs]
  apply tsum_congr
  intro j
  simp [actualBulkNorthUpperDiff,k,actualDegreeOneStripM,actualDegreeOneStripH]

theorem actualBulkNorthPairSumDifference (E:Site→Site→ℂ) (R:Finset Site)
    (hR:∀a∉R,∀b,E a b=0):
    ((∑'a:Site,actualDegreeOneSqueezedEdge E (0,1) a)-
      (∑'a:Site,E a (a+(0,1))))=
    (∑'j:ℕ,actualDegreeOneStripRaw E j)-E (actualDegreeOneStripL 0) (actualDegreeOneStripM 0):=by
  have hP:Summable (fun a:Site=>actualDegreeOneSqueezedEdge E (0,1) a):=
    summable_of_ne_finset_zero (s:=R) (fun a ha=>by unfold actualDegreeOneSqueezedEdge;split_ifs <;> simp [hR a ha])
  have hQ:Summable (fun a:Site=>E a (a+(0,1))):=summable_of_ne_finset_zero (s:=R) (fun a ha=>hR a ha _)
  have hL:Summable (actualBulkNorthLowerDiff E):=summable_of_ne_finset_zero (s:=R) (fun a ha=>by unfold actualBulkNorthLowerDiff;split_ifs <;> simp [hR a ha])
  have hU:Summable (actualBulkNorthUpperDiff E):=summable_of_ne_finset_zero (s:=R) (fun a ha=>by unfold actualBulkNorthUpperDiff;split_ifs <;> simp [hR a ha])
  have hD:Summable (fun a:Site=>if a=(0,-1) then E a (a+(0,1)) else 0):=
    summable_of_ne_finset_zero (s:={ (0,-1) }) (fun a ha=>by
      have h:a≠(0,-1):=by simpa using ha
      exact if_neg h)
  rw [←hP.tsum_sub hQ]
  simp_rw [actualBulkNorthDifferenceSplit]
  rw [(hL.add hU).tsum_sub hD,hL.tsum_add hU,actualBulkNorthLowerSum,actualBulkNorthUpperSum]
  have hls:Summable (fun j:ℕ=>E (actualDegreeOneStripL (j+1)) (actualDegreeOneStripM j)-E (actualDegreeOneStripL (j+1)) (actualDegreeOneStripM (j+1))):=by
    let k:ℕ→Site:=fun j=>actualDegreeOneStripL (j+1)
    have hk:Function.Injective k:=by intro i j h;have h':=congrArg Prod.fst h;simp [k,actualDegreeOneStripL] at h';omega
    have hh:=hL.comp_injective hk
    have he (j:ℕ):actualBulkNorthLowerDiff E (k j)=E (actualDegreeOneStripL (j+1)) (actualDegreeOneStripM j)-E (actualDegreeOneStripL (j+1)) (actualDegreeOneStripM (j+1)):=by
      have hj:0<(j:ℤ)+1:=by omega
      simp [actualBulkNorthLowerDiff,k,actualDegreeOneStripL,actualDegreeOneStripM,hj]
    change Summable (fun j=>actualBulkNorthLowerDiff E (k j)) at hh
    simpa only [he] using hh
  have hus:Summable (fun j:ℕ=>E (actualDegreeOneStripM j) (actualDegreeOneStripH (j+1))-E (actualDegreeOneStripM j) (actualDegreeOneStripH j)):=by
    let k:ℕ→Site:=actualDegreeOneStripM
    have hk:Function.Injective k:=by intro i j h;have h':=congrArg Prod.fst h;simp [k,actualDegreeOneStripM] at h';omega
    have hh:=hU.comp_injective hk
    have he (j:ℕ):actualBulkNorthUpperDiff E (k j)=E (actualDegreeOneStripM j) (actualDegreeOneStripH (j+1))-E (actualDegreeOneStripM j) (actualDegreeOneStripH j):=by
      simp [actualBulkNorthUpperDiff,k,actualDegreeOneStripM,actualDegreeOneStripH]
    simpa only [Function.comp_apply,he] using hh
  rw [←hls.tsum_add hus,tsum_eq_single ((0,-1):Site) (fun a ha=>if_neg ha)]
  simp only [if_pos rfl]
  congr 1
  · apply tsum_congr
    intro j
    unfold actualDegreeOneStripRaw
    ring

#print axioms actualBulkNorthDifferenceSplit
#print axioms actualBulkNorthLowerSum
#print axioms actualBulkNorthUpperSum
#print axioms actualBulkNorthPairSumDifference
end
end ASEPTwoPin

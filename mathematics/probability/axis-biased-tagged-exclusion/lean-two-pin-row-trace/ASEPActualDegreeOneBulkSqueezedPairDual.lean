import ASEPActualDegreeOneBulkNorthPairSum
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualBulkEastPairSumDifference (E:Site→Site→ℂ) (R:Finset Site)
    (hR:∀a∉R,∀b,E a b=0):
    ((∑'a:Site,actualDegreeOneSqueezedEdge E (1,0) a)-
      (∑'a:Site,E a (a+(1,0))))= -E (-1,0) (0,0):=by
  have hP:Summable (fun a:Site=>actualDegreeOneSqueezedEdge E (1,0) a):=
    summable_of_ne_finset_zero (s:=R) (fun a ha=>by unfold actualDegreeOneSqueezedEdge;split_ifs <;> simp [hR a ha])
  have hQ:Summable (fun a:Site=>E a (a+(1,0))):=summable_of_ne_finset_zero (s:=R) (fun a ha=>hR a ha _)
  rw [←hP.tsum_sub hQ]
  rw [tsum_eq_single ((-1,0):Site)]
  · rw [actualDegreeOneSqueezedEast]
    norm_num
  · rintro ⟨x,y⟩ h
    rw [actualDegreeOneSqueezedEast,if_neg (by intro hh;apply h;exact Prod.ext hh.2 hh.1)]
    simp [Prod.mk_add_mk]

theorem actualDegreeOneBulkSqueezedPairDual (u:JointOrbitSeq) (g:Finset Site→ℂ) (S:Finset (Finset Site))
    (hc:∀B∈S,B.card=2) (hs:∀B∉S,g B=0)
    (hU:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤) (hG:complexExchangeEnergy 2 g≠⊤):
    let E:=actualDegreeOneBulkEdgeRaising (fun x=>u (actualPalmSiteIndex x)) g
    ‖((∑'a:Site,actualDegreeOneSqueezedEdge E (1,0) a)-(∑'a:Site,E a (a+(1,0))))‖^2≤
      12*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal*(complexExchangeEnergy 2 g).toReal ∧
    ‖((∑'a:Site,actualDegreeOneSqueezedEdge E (0,1) a)-(∑'a:Site,E a (a+(0,1))))‖^2≤
      1944*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal*(complexExchangeEnergy 2 g).toReal:=by
  intro E
  let R:=S.biUnion id
  have hR:∀a∉R,∀b,E a b=0:=by
    intro a ha b
    have hh:({a,b}:Finset Site)∉S:=by
      intro h
      apply ha
      exact Finset.mem_biUnion.mpr ⟨{a,b},h,by simp⟩
    unfold E actualDegreeOneBulkEdgeRaising
    rw [hs _ hh,star_zero,zero_mul]
  constructor
  · rw [actualBulkEastPairSumDifference E R hR,norm_neg]
    have h:=actualStripPairEdgeSquared u g S hc hs (-1,0) (0,0) (by decide) hU hG 1 (by norm_num)
      (by simpa using actualStripSingleGradient u (0,0) (-1,0) (by norm_num [neighbor]) hU)
    simpa using h
  · rw [actualBulkNorthPairSumDifference E R hR]
    exact actualDegreeOneBulkStripGlobalFiniteSupport u g S hc hs hU hG

#print axioms actualBulkEastPairSumDifference
#print axioms actualDegreeOneBulkSqueezedPairDual
end
end ASEPTwoPin

import ASEPActualDegreeOneBulkPhysicalRowPair
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualDegreeOneBulkPhysicalTestPair (ρ:ℝ) (z:Site) (u:JointOrbitSeq) (g:Finset Site→ℂ) (S:Finset (Finset Site)):ℂ:=
  ∑B∈S,star (g B)*actualDegreeOneBulkPhysicalRow ρ z u B

theorem actualDegreeOneBulkPhysicalTestPairIdentity (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (z:Site) (hz:z≠0)
    (u:JointOrbitSeq) (g:Finset Site→ℂ) (S:Finset (Finset Site))
    (hc:∀B∈S,B.card=2) (hs:∀B∉S,g B=0):
    actualDegreeOneBulkPhysicalTestPair ρ z u g S=
      -(Real.sqrt (ρ*(1-ρ)):ℂ)*∑'a:Site,actualDegreeOneSqueezedEdge (actualDegreeOneBulkEdgeRaising (fun x=>u (actualPalmSiteIndex x)) g) z a:=by
  let R:=S.biUnion id
  let X:=actualPalmBulkAffectedSites R z
  let F:=fun x:Site=>∑B∈S,star (g B)*actualPalmBulkSiteOperator ρ z x (actualDegreeOneCloudCoeff u) B
  have hsub (B:Finset Site) (hB:B∈S):actualPalmBulkAffectedSites B z⊆X:=by
    have hb:B⊆R:=fun a ha=>Finset.mem_biUnion.mpr ⟨B,hB,ha⟩
    unfold X actualPalmBulkAffectedSites
    apply Finset.union_subset_union
    · exact Finset.image_subset_image hb
    · exact Finset.map_subset_map.mpr (Finset.image_subset_image hb)
  have hzout (B:Finset Site) (hB:B∈S) (x:Site) (hx:x∉X): actualPalmBulkSiteOperator ρ z x (actualDegreeOneCloudCoeff u) B=0:=by
    rw [←actualDegreeOneBulkRemainderDegreeTwo ρ z x u B (hc B hB)]
    exact actualPalmBulkRowRemainderOutside ρ z hz x _ B (fun hh=>hx (hsub B hB hh))
  have hsum (B:Finset Site) (hB:B∈S): actualDegreeOneBulkPhysicalRow ρ z u B=∑x∈X,actualPalmBulkSiteOperator ρ z x (actualDegreeOneCloudCoeff u) B:=by
    rw [actualDegreeOneBulkPhysicalRowTsum ρ z hz u B (hc B hB),tsum_eq_sum (s:=X) (hzout B hB)]
  unfold actualDegreeOneBulkPhysicalTestPair
  calc
    _=∑B∈S,∑x∈X,star (g B)*actualPalmBulkSiteOperator ρ z x (actualDegreeOneCloudCoeff u) B:=by
      apply Finset.sum_congr rfl;intro B hB;rw [hsum B hB,Finset.mul_sum]
    _=∑x∈X,F x:=by rw [Finset.sum_comm]
    _=∑'x:Site,F x:=by
      symm;apply tsum_eq_sum;intro x hx;apply Finset.sum_eq_zero;intro B hB;rw [hzout B hB x hx,mul_zero]
    _=∑'a:Site,F (unSqueezeSite a):=by
      symm;apply Function.Injective.tsum_eq
      · intro a b h;exact (squeeze_unSqueeze a).symm.trans ((congrArg squeezeSite h).trans (squeeze_unSqueeze b))
      · intro x hx
        have h0:x≠0:=by
          intro hh;subst x;apply hx
          unfold F actualPalmBulkSiteOperator
          simp
        exact ⟨squeezeSite x,unSqueeze_squeeze x h0⟩
    _=_:=by
      rw [←tsum_mul_left]
      apply tsum_congr
      intro a
      let x:=unSqueezeSite a
      let b:=squeezeSite (x+z)
      by_cases hx:x= -z
      · have h0:∀B∈S,actualPalmBulkSiteOperator ρ z x (actualDegreeOneCloudCoeff u) B=0:=by
          intro B hB;unfold actualPalmBulkSiteOperator;simp [hx]
        have hsum:F x=0:=Finset.sum_eq_zero (fun B hB=>by rw [h0 B hB,mul_zero])
        change F x=_
        rw [hsum]
        unfold actualDegreeOneSqueezedEdge
        simp [hx,x]
      · have h0:x≠0:=unSqueezeSite_nonzero a
        have ha:squeezeSite x=a:=squeeze_unSqueeze a
        have hcoeff (B:Finset Site) (hB:B∈S):actualPalmBulkSiteOperator ρ z x (actualDegreeOneCloudCoeff u) B=
            if B={a,b} then -(Real.sqrt (ρ*(1-ρ)):ℂ)*(u (actualPalmSiteIndex b)-u (actualPalmSiteIndex a)) else 0:=by
          rw [actualDegreeOneBulkSitePairCoeff ρ hρ hρ1 z hz u x B (hc B hB),if_neg (by tauto),ha]
        have hsum:F x=star (g {a,b})*(-(Real.sqrt (ρ*(1-ρ)):ℂ)*(u (actualPalmSiteIndex b)-u (actualPalmSiteIndex a))):=by
          unfold F
          rw [Finset.sum_eq_single {a,b}]
          · by_cases h:{a,b}∈S
            · rw [hcoeff _ h,if_pos rfl]
            · rw [hs _ h,star_zero,zero_mul,zero_mul]
          · intro B hB hne;rw [hcoeff B hB,if_neg hne,mul_zero]
          · intro h;rw [hs _ h,star_zero,zero_mul]
        change F x=_
        rw [hsum]
        unfold actualDegreeOneSqueezedEdge
        rw [if_neg hx]
        unfold actualDegreeOneBulkEdgeRaising
        ring

#print axioms actualDegreeOneBulkPhysicalTestPairIdentity
end
end ASEPTwoPin

import ASEP1DMarkedRestoreSplit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem markedArrow_rejected (η:ℤ→Bool) (u z:ℤ) (hz:z≠0)
    (h:η∉orderArrowGateSet u z):markedArrowUpdate u z η=η:=by
  by_cases hu:u=0
  · subst u
    have H:η (squeeze z)=true:=by
      by_contra! H
      apply h
      have Hf:η (squeeze z)=false:=by cases hq:η (squeeze z)<;>simp_all
      exact ⟨by simp [palmOccupation],by simpa [palmOccupation,hz] using Hf⟩
    ext x
    simp [markedArrowUpdate,tagUpdate,H]
  · have H:bulkGate z u η=false:=by
      by_contra! H
      have Ht:bulkGate z u η=true:=by cases hq:bulkGate z u η<;>simp_all
      apply h
      unfold bulkGate at Ht
      split_ifs at Ht with hU
      have hV:u+z≠0:=by omega
      simp only [Bool.and_eq_true,Bool.not_eq_true] at Ht
      exact ⟨by simpa [palmOccupation,hu] using Ht.1,by simpa [palmOccupation,hV] using Ht.2⟩
    ext x
    simp [markedArrowUpdate,hu,bulkUpdate,H]
theorem markedRestore_globalEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (L:ℤ) (hL:0≤L) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (u z:ℤ) (hz:z≠0) (hZ:|z|≤L):
    δ*(∫η,(F (markedArrowUpdate u z η)-F (orderArrowUpdate η u z))^2 ∂palmMeasure ρ hρ hρ1)≤
      ((orderShiftRange z).card:ℝ)^2*(L:ℝ)^2*(localAnchorRateConstant L (2*L.natAbs+1)*markedFiniteEnergy ρ hρ hρ1 S p (L+4*((2*L.natAbs+1:ℕ):ℤ)+2) F):=by
  let μ:=palmMeasure ρ hρ hρ1
  let G:=fun η=>(F (markedArrowUpdate u z η)-F (orderArrowUpdate η u z))^2
  let A:=localAnchorRateConstant L (2*L.natAbs+1)*markedFiniteEnergy ρ hρ hρ1 S p (L+4*((2*L.natAbs+1:ℕ):ℤ)+2) F
  have hA:0≤A:=mul_nonneg (localAnchorRateConstant_nonneg _ _) (Finset.sum_nonneg fun z hz=>mul_nonneg (hp z) (Finset.sum_nonneg fun u hu=>markedArrowCost_integral_nonneg ρ hρ hρ1 u z F))
  have hG:Integrable G μ:=boundedDifference_square_integrable ρ hρ hρ1 F hF C hC _ _ (markedArrowUpdate_measurable u z) (orderArrowUpdate_measurable u z)
  have he:(orderArrowGateSet u z).indicator G=G:=by
    ext η
    by_cases hg:η∈orderArrowGateSet u z
    · rw [Set.indicator_of_mem hg]
    · rw [Set.indicator_of_notMem hg]
      unfold G
      rw [markedArrow_rejected η u z hz hg]
      have H:orderArrowUpdate η u z=η:=by
        unfold orderArrowUpdate
        exact if_neg hg
      rw [H,sub_self,zero_pow (by norm_num)]
  have H(d r:ℤ)(hr:r∈orderShiftRange z):δ*(∫η in rankArrowBranch u z d r,G η ∂μ)≤(L:ℝ)^2*A:=by
    have hr':|r|≤|z|:=by rw [abs_le];exact Finset.mem_Icc.mp hr
    have hrL:(r.natAbs:ℤ)≤L:=by rw [Int.natCast_natAbs];exact hr'.trans hZ
    have hrR:(r.natAbs:ℝ)≤(L:ℝ):=by simpa only [Int.cast_natCast] using (Int.cast_le.mpr hrL : ((r.natAbs:ℤ):ℝ)≤(L:ℝ))
    apply (markedRestore_branchEnergy ρ hρ hρ1 S p hp δ hδ hS hP L hL F hF C hC u z d r hz hZ _ (rankArrowBranch_measurable u z d r) (fun η h=>h.1) (fun η h=>h.2)).trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hrR 2) hA
  change δ*(∫η,G η ∂μ)≤_
  rw [←he,integral_indicator (orderArrowGate_measurable u z),orderArrowGate_splitIntegral ρ hρ hρ1 u z G hG]
  simp_rw [orderArrowRank_splitIntegral ρ hρ hρ1 u z _ hz G hG,Finset.mul_sum]
  calc
    _≤∑d∈orderShiftRange z,∑r∈orderShiftRange z,(L:ℝ)^2*A:=Finset.sum_le_sum fun d hd=>Finset.sum_le_sum fun r hr=>H d r hr
    _=_:=by change _=((orderShiftRange z).card:ℝ)^2*(L:ℝ)^2*A; simp only [Finset.sum_const, nsmul_eq_mul];ring
#print axioms markedArrow_rejected
#print axioms markedRestore_globalEnergy
end
end ASEP1D

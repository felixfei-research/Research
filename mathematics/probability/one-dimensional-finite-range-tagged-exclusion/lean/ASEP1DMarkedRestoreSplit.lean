import ASEP1DMarkedRestoreBranchEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def rankArrowBranch (u z d r:ℤ):Set (ℤ→Bool):=
  orderArrowBranch u z d∩{η|ordinaryRankIncrement (palmOccupation η) 0 u z=r}
theorem physicalRankArrow_measurable (u z:ℤ):Measurable (fun η=>ordinaryRankIncrement (palmOccupation η) 0 u z):=by
  by_cases h:u=0
  · subst u
    have H:(fun η=>ordinaryRankIncrement (palmOccupation η) 0 0 z)=fun η=>relTagRankIncrement η z:=by
      ext η; simp [ordinaryRankIncrement,relTagRankIncrement]
    rw [H];exact relTagRank_measurable z
  · have H:(fun η=>ordinaryRankIncrement (palmOccupation η) 0 u z)=fun _ :ℤ→Bool=>-jumpCurrent 0 u (u+z):=by
      ext η;simp [ordinaryRankIncrement,Ne.symm h]
    rw [H];exact measurable_const
theorem rankArrowBranch_measurable (u z d r:ℤ):MeasurableSet (rankArrowBranch u z d r):=
  (orderArrowBranch_measurable _ _ _).inter ((measurableSet_singleton _).preimage (physicalRankArrow_measurable u z))
theorem orderArrowRank_splitIntegral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (u z d:ℤ) (hz:z≠0)
    (F:(ℤ→Bool)→ℝ) (hF:Integrable F (palmMeasure ρ hρ hρ1)):
    (∫η in orderArrowBranch u z d,F η ∂palmMeasure ρ hρ hρ1)=
    ∑r∈orderShiftRange z,∫η in rankArrowBranch u z d r,F η ∂palmMeasure ρ hρ hρ1:=by
  let μ:=palmMeasure ρ hρ hρ1
  let E:=orderArrowBranch u z d
  have he:(E.indicator F)=ᵐ[μ](fun η=>∑r∈orderShiftRange z,(rankArrowBranch u z d r).indicator F η):=by
    apply Eventually.of_forall
    intro η
    change E.indicator F η=∑r∈orderShiftRange z,(rankArrowBranch u z d r).indicator F η
    by_cases hg:η∈E
    · let r:=ordinaryRankIncrement (palmOccupation η) 0 u z
      obtain ⟨hη,hu,hv,hd⟩:=show η∈E from hg
      have hrBound:|r|≤|z|:=by
        by_cases hr:r=0
        · simp [hr]
        · exact (markedRank_postCrossedGeometry η hη u z hz hu hv hr).2.1
      have hr:r∈orderShiftRange z:=by unfold orderShiftRange;rw [Finset.mem_Icc,←abs_le];exact hrBound
      rw [Set.indicator_of_mem hg,Finset.sum_eq_single r]
      · rw [Set.indicator_of_mem];exact ⟨hg,rfl⟩
      · intro x hx hxr
        apply Set.indicator_of_notMem
        intro H
        exact hxr H.2.symm
      · exact fun hn=>False.elim (hn hr)
    · rw [Set.indicator_of_notMem hg]
      symm
      apply Finset.sum_eq_zero;intro r hr
      apply Set.indicator_of_notMem
      intro H;exact hg H.1
  rw [←integral_indicator (orderArrowBranch_measurable u z d),integral_congr_ae he,integral_finset_sum _ (fun r _=>hF.indicator (rankArrowBranch_measurable u z d r))]
  simp_rw [integral_indicator (rankArrowBranch_measurable u z d _)]
#print axioms physicalRankArrow_measurable
#print axioms rankArrowBranch_measurable
#print axioms orderArrowRank_splitIntegral
end
end ASEP1D

import ASEP1DActualRankStepJump
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def rankStepAllSupport (S:Finset ℤ):Finset Site:=
  rankStepSupport S ∪ (embeddedSupport S).biUnion fun z=>(tagBetween z.1).image (fun r=>lineSite (squeeze r))
theorem relTagRank_support (S:Finset ℤ) (z:Site) (hz:z∈embeddedSupport S) (η ξ:Site→Bool)
    (hh:∀x∈rankStepAllSupport S,η x=ξ x):
    relTagRankIncrement (lineConfig η) z.1=relTagRankIncrement (lineConfig ξ) z.1:=by
  unfold relTagRankIncrement
  have he:strictBetweenCount (palmOccupation (lineConfig η)) 0 z.1=
    strictBetweenCount (palmOccupation (lineConfig ξ)) 0 z.1:=by
    unfold strictBetweenCount
    apply Finset.sum_congr rfl
    intro r hr
    unfold occupationInt palmOccupation lineConfig
    have hm:lineSite (squeeze r)∈rankStepAllSupport S:=Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_image.mpr ⟨r,hr,rfl⟩⟩)
    rw [hh _ hm]
  rw [he]
theorem rankStepTest_both_support (S:Finset ℤ) (u u' v v':ASEPFiniteRangeMarkedState (embeddedSupport S))
    (hu:∀x∈rankStepAllSupport S,u.1 x=u'.1 x) (hv:∀x∈rankStepAllSupport S,v.1 x=v'.1 x)
    (hc:u.2=u'.2) (hd:v.2=v'.2):rankStepTest S u v=rankStepTest S u' v':=by
  unfold rankStepTest tagStepTest bulkStepTest
  rw [hc,hd]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro i _
    rw [relTagRank_support S i.val i.2 u.1 u'.1 hu]
  · split_ifs
    · apply Finset.sum_congr rfl
      intro z hz
      apply Finset.sum_congr rfl
      intro a ha
      have h1:lineSite (squeeze a)∈rankStepAllSupport S:=Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_biUnion.mpr ⟨a,ha,by simp⟩⟩)
      have h2:lineSite (squeeze (a+z))∈rankStepAllSupport S:=Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_biUnion.mpr ⟨a,ha,by simp⟩⟩)
      unfold bulkStepMatch bulkGate lineConfig
      rw [hu _ h1,hu _ h2,hv _ h1,hv _ h2]
    · rfl
#print axioms relTagRank_support
#print axioms rankStepTest_both_support
end
end ASEP1D

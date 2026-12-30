import ASEP1DRankStepBulkGenerator
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def rankStepSupport (S:Finset ℤ):Finset Site:=
  S.biUnion fun z=>(bulkCrossSet z).biUnion fun a=>{lineSite (squeeze a),lineSite (squeeze (a+z))}
theorem rankStep_support (S:Finset ℤ) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    asepFiniteRangeMarkedSupport (embeddedSupport S) (rankStepSupport S) (fun v=>(rankStepTest S u v:ℂ)):=by
  intro η ξ c h
  unfold rankStepTest tagStepTest bulkStepTest
  simp only [Prod.snd,Prod.fst]
  congr 2
  split_ifs
  · apply Finset.sum_congr rfl
    intro z hz
    apply Finset.sum_congr rfl
    intro a ha
    have h1:=h (lineSite (squeeze a)) (Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_biUnion.mpr ⟨a,ha,by simp⟩⟩)
    have h2:=h (lineSite (squeeze (a+z))) (Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_biUnion.mpr ⟨a,ha,by simp⟩⟩)
    unfold bulkStepMatch lineConfig
    simp [h1,h2]
  · rfl
theorem strictBetweenCount_bound (ζ:ℤ→Bool) (a b:ℤ):
    0≤strictBetweenCount ζ a b ∧ strictBetweenCount ζ a b≤(Finset.Ioo (min a b) (max a b)).card:=by
  unfold strictBetweenCount
  constructor
  · apply Finset.sum_nonneg;intro x _;unfold occupationInt;split_ifs <;> omega
  · calc
      _≤∑x∈Finset.Ioo (min a b) (max a b),(1:ℤ):=by
        apply Finset.sum_le_sum;intro r _;unfold occupationInt;split_ifs <;> omega
      _=_:=by simp
theorem relTagRank_bound (η:ℤ→Bool) (z:ℤ):|(relTagRankIncrement η z:ℝ)|≤(tagBetween z).card:=by
  have h:=strictBetweenCount_bound (palmOccupation η) 0 z
  unfold relTagRankIncrement tagBetween
  split_ifs
  · rw [abs_of_nonneg (by exact_mod_cast h.1)];exact_mod_cast h.2
  · push_cast;rw [abs_neg,abs_of_nonneg (by exact_mod_cast h.1)];exact_mod_cast h.2
theorem relBulkRank_bound (a z:ℤ):|(relBulkRankIncrement a z:ℝ)|≤1:=by
  unfold relBulkRankIncrement
  rw [jumpCurrent_crossing_sign]
  split_ifs <;> norm_num
def rankStepBound (S:Finset ℤ):ℝ:=
  (∑i:{z:Site//z∈embeddedSupport S},((tagBetween i.val.1).card:ℝ))+∑z∈S,((bulkCrossSet z).card:ℝ)
theorem rankStepTest_bound (S:Finset ℤ) (u v:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    |rankStepTest S u v|≤rankStepBound S:=by
  unfold rankStepTest rankStepBound
  apply (abs_add_le _ _).trans
  apply add_le_add
  · unfold tagStepTest
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    · exact relTagRank_bound _ _
    · simp
  · unfold bulkStepTest
    split_ifs
    · apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro z _
      calc
        _≤∑a∈bulkCrossSet z,|(if bulkStepMatch u.1 v.1 z a then (relBulkRankIncrement a z:ℝ) else 0)|:=Finset.abs_sum_le_sum_abs _ _
        _≤∑_a∈bulkCrossSet z,(1:ℝ):=by
          apply Finset.sum_le_sum
          intro a _
          split_ifs
          · exact relBulkRank_bound _ _
          · norm_num
        _=_:=by simp
    · simp
      exact Finset.sum_nonneg fun _ _=>by positivity
def rankStepObservable (S:Finset ℤ) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):asepFiniteRangeMarkedSupClosure (embeddedSupport S):=
  ⟨asepFiniteRangeMarkedBoundedOf (embeddedSupport S) (fun v=>(rankStepTest S u v:ℂ)) (rankStepBound S) (fun v=>by simpa [Complex.norm_real,Real.norm_eq_abs] using rankStepTest_bound S u v),
    (asepFiniteRangeMarkedSubmodule (embeddedSupport S)).le_topologicalClosure ⟨rankStepSupport S,rankStep_support S u⟩⟩
theorem rankStepObservable_apply (S:Finset ℤ) (u v:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    (rankStepObservable S u).1 v=(rankStepTest S u v:ℂ):=rfl
theorem rankStepObservable_norm (S:Finset ℤ) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    ‖rankStepObservable S u‖≤rankStepBound S:=by
  apply lp.norm_le_of_forall_le (by unfold rankStepBound;positivity)
  intro v
  change ‖(rankStepObservable S u).1 v‖≤_
  rw [rankStepObservable_apply]
  simpa [Complex.norm_real,Real.norm_eq_abs] using rankStepTest_bound S u v
#print axioms rankStep_support
#print axioms strictBetweenCount_bound
#print axioms relTagRank_bound
#print axioms relBulkRank_bound
#print axioms rankStepTest_bound
#print axioms rankStepObservable_apply
#print axioms rankStepObservable_norm
end
end ASEP1D

import ASEPFiniteRangeBulkSwapMass
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeBulkTranslatedSwapGood (A:Set Site) (z:Site)
    (h:asepFiniteRangeCayleyReach A 0 z):
    ∃B:Finset Site,∃C:ℝ,0≤C∧∀f,
      (∑'x:Site,if x∉B then asepFiniteRangeBulkSwapMassTerm f z x else 0)≤
        ENNReal.ofReal C*asepFiniteRangeBulkSwapSupportMass A f:=by
  obtain ⟨P,hP,C,hC,H⟩:=asepFiniteRangeImageSwapPathEnergy A h
  let B:=P.image (fun e=>-e.1)∪P.image (fun e=>-e.2)
  have hC0:0≤C:=by linarith only [hC]
  refine ⟨B,C*(P.card:ℝ),mul_nonneg hC0 (Nat.cast_nonneg _),fun f=>?_⟩
  have hpt(x:Site):(if x∉B then asepFiniteRangeBulkSwapMassTerm f z x else 0)≤
      ENNReal.ofReal C*∑e∈P,asepFiniteRangeBulkSwapMassTerm f (e.2-e.1) (x+e.1):=by
    by_cases hB:x∈B
    · rw [if_neg (not_not_intro hB)]
      exact zero_le _
    · rw [if_pos hB]
      unfold asepFiniteRangeBulkSwapMassTerm at ⊢
      split_ifs with hz
      · have H0:=ENNReal.ofReal_le_ofReal (H (fun y=>squeezeSite (x+y)) f)
        rw [ENNReal.ofReal_mul hC0,ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)] at H0
        have H1:asepFiniteRangeImageSwapNorm (fun y=>squeezeSite (x+y)) f 0 z=asepFiniteRangePhysicalSwapNorm f x (x+z):=by unfold asepFiniteRangeImageSwapNorm asepFiniteRangePhysicalSwapNorm;simp
        rw [H1] at H0
        apply H0.trans
        apply mul_le_mul_left'
        apply Finset.sum_le_sum
        intro e he
        have ha:x+e.1≠0:=by
          intro H';apply hB
          have H'':x=-e.1:=eq_neg_of_add_eq_zero_left H'
          rw [H'']
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
        have hb:x+e.2≠0:=by
          intro H';apply hB
          have H'':x=-e.2:=eq_neg_of_add_eq_zero_left H'
          rw [H'']
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
        rw [show x+e.1+(e.2-e.1)=x+e.2 by abel,if_pos ⟨ha,hb⟩]
        rfl
      · exact zero_le _
  apply (ENNReal.tsum_le_tsum hpt).trans
  rw [ENNReal.tsum_mul_left,tsum_finsetSum (fun _ _=>ENNReal.summable),ENNReal.ofReal_mul hC0,ENNReal.ofReal_natCast,mul_assoc]
  apply mul_le_mul_left'
  have hEach(e:Site×Site)(he:e∈P):
      (∑'x:Site,asepFiniteRangeBulkSwapMassTerm f (e.2-e.1) (x+e.1))≤asepFiniteRangeBulkSwapSupportMass A f:=by
    change (∑'x:Site,asepFiniteRangeBulkSwapMassTerm f (e.2-e.1) ((Equiv.addRight e.1) x))≤_
    rw [(Equiv.addRight e.1).tsum_eq (asepFiniteRangeBulkSwapMassTerm f (e.2-e.1))]
    exact asepFiniteRangeBulkSwapDirectionLeSupport A f _ (hP e he)
  simpa [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (fun e he=>hEach e he)

#print axioms asepFiniteRangeBulkTranslatedSwapGood
end
end ASEPTwoPin

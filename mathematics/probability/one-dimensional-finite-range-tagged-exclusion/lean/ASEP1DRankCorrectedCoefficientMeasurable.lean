import ASEP1DRankCorrectedHistoryFirstOrder
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem markedStateArrowUpdate_measurable (D:Finset Site) (a:ASEPFiniteRangeArrowMark):
    Measurable (asepFiniteRangeMarkedArrowUpdate D a):=by
  have hg:MeasurableSet {u:ASEPFiniteRangeMarkedState D|asepFiniteRangeArrowGate a u.1=true}:=by
    apply asepFiniteRangeMarkedCylinderSetMeasurable D
    refine ⟨asepFiniteRangeArrowGateSupport a,fun η ξ c h=>?_⟩
    change asepFiniteRangeArrowGate a η=true↔asepFiniteRangeArrowGate a ξ=true
    rw [asepFiniteRangeArrowGateSupportCongr a η ξ h]
  have hMove:Measurable (asepFiniteRangeMarkedMoved D a):=by
    apply Measurable.prodMk
    · apply measurable_pi_lambda;intro x
      exact (measurable_pi_apply (asepFiniteRangeArrowPermutation a x)).comp measurable_fst
    · cases h:a.2 with
      | none=>
        change Measurable (fun u:ASEPFiniteRangeMarkedState D=>asepFiniteRangeCountIncrement D a.1 u.2)
        exact (measurable_of_countable (asepFiniteRangeCountIncrement D a.1)).comp measurable_snd
      | some x=>
        change Measurable (fun u:ASEPFiniteRangeMarkedState D=>u.2)
        exact measurable_snd
  unfold asepFiniteRangeMarkedArrowUpdate
  exact Measurable.ite hg hMove measurable_id
theorem rankCorrectedCoefficient_measurable (S:Finset ℤ) (p:ℤ→ℝ) (F:(Site→Bool)→ℝ) (V:Finset Site) (hM:Measurable F):
    Measurable (rankCorrectedCoefficient S p F V):=by
  unfold rankCorrectedCoefficient
  apply Finset.measurable_sum;intro z hz
  apply measurable_const.mul
  apply Measurable.add
  · apply Finset.measurable_sum;intro x hx
    exact ((rankCorrectedStep_jointMeasurable S F hM).comp (measurable_id.prodMk (markedStateArrowUpdate_measurable _ _))).pow_const 2
  · exact ((rankCorrectedStep_jointMeasurable S F hM).comp (measurable_id.prodMk (markedStateArrowUpdate_measurable _ _))).pow_const 2
theorem rankCorrectedCoefficient_nonneg (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (F:(Site→Bool)→ℝ) (V:Finset Site)
    (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):0≤rankCorrectedCoefficient S p F V u:=by
  unfold rankCorrectedCoefficient
  apply Finset.sum_nonneg
  intro z hz
  exact mul_nonneg (embeddedRate_nonneg p hp z) (add_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (sq_nonneg _))
#print axioms markedStateArrowUpdate_measurable
#print axioms rankCorrectedCoefficient_measurable
#print axioms rankCorrectedCoefficient_nonneg
end
end ASEP1D

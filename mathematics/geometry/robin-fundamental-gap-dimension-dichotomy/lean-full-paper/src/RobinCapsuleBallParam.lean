import RobinCapsuleMeanVariance
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 1400000
theorem cap_ball_integral_continuous (d:ℕ) {G:ℝ×CrossSection d→ℝ} (hG:Continuous G):
    Continuous (fun r:ℝ=>∫ y in ball (0:CrossSection d) 1,G (r,y)) := by
  apply continuous_iff_continuousAt.2
  intro x
  let K:Region (d+1):=(capUnitBall d).region
  let μ:=BulkMeasure K.carrier
  haveI:IsFiniteMeasure μ:=by unfold μ;infer_instance
  have hK:IsCompact (Icc (x-1) (x+1) ×ˢ closedBall (0:CrossSection d) 1):=isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M,hM⟩:=(hK.image hG.norm).bddAbove
  change ContinuousAt (fun r=>∫ y,G (r,y) ∂μ) x
  apply continuousAt_of_dominated (bound:=fun _=>M)
  · exact Eventually.of_forall fun t=>(hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with t ht
    filter_upwards [ae_restrict_mem K.open_carrier.measurableSet] with y hy
    rw [mem_ball,Real.dist_eq,abs_lt] at ht
    exact hM ⟨(t,y),⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,ball_subset_closedBall hy⟩,rfl⟩
  · exact integrable_const _
  · exact ae_of_all _ fun y=>(hG.comp (continuous_id.prodMk continuous_const)).continuousAt
#print axioms cap_ball_integral_continuous
end RobinFull

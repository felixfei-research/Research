import RobinCapsuleMeanDeriv
import RobinRealL2Projection
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 1800000
theorem cap_cross_mean_variance (d:ℕ) {g:CrossSection d→ℝ} (hg:Continuous g):
    let m:=(∫ y in ball (0:CrossSection d) 1,g y)/omegaCross d
    (∫ y in ball (0:CrossSection d) 1,(g y-m)^2)+omegaCross d*m^2=∫ y in ball (0:CrossSection d) 1,g y^2 := by
  dsimp
  let K:Region (d+1):=(capUnitBall d).region
  let μ:=BulkMeasure K.carrier
  haveI:IsFiniteMeasure μ:=by unfold μ;infer_instance
  have hG:MemLp g 2 μ:=cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet hg
  have h1:MemLp (fun _ : CrossSection d=>(1:ℝ)) 2 μ:=memLp_const _
  have E:(∫ _ : CrossSection d,(1:ℝ)^2 ∂μ)=omegaCross d:=by simp [μ,BulkMeasure,K,capUnitBall,ballRegion,omegaCross,Measure.real]
  have H:=real_l2_projection_mass hG h1 (E.symm ▸ cap_cross_volume_pos d)
  dsimp at H
  rw [E] at H
  simp only [mul_one,integral_const,smul_eq_mul] at H
  have E':μ.real univ=omegaCross d:=by simp [μ,BulkMeasure,K,capUnitBall,ballRegion,omegaCross,Measure.real]
  rw [E'] at H
  exact H
theorem cap_cross_mean_jensen (d:ℕ) {g:CrossSection d→ℝ} (hg:Continuous g):
    omegaCross d*((∫ y in ball (0:CrossSection d) 1,g y)/omegaCross d)^2≤∫ y in ball (0:CrossSection d) 1,g y^2 := by
  have H:=cap_cross_mean_variance d hg
  dsimp at H
  linarith [integral_nonneg (μ:=volume.restrict (ball (0:CrossSection d) 1)) (f:=fun y=>(g y-(∫ z in ball (0:CrossSection d) 1,g z)/omegaCross d)^2) (fun _=>sq_nonneg _)]
theorem cap_cross_mean_contDiff (d:ℕ) (ε:ℝ) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    ContDiff ℝ 1 (capCrossMean d ε f) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x=>(cap_cross_mean_hasDeriv d ε x hf).differentiableAt,?_⟩
  rw [show deriv (capCrossMean d ε f)=(fun x=>(∫ y in ball (0:CrossSection d) 1,bulkPartial 0 f (capCrossPull d ε (x,y)))/omegaCross d) from funext (fun x=>cap_cross_mean_deriv d ε x hf)]
  apply Continuous.div_const
  apply continuous_iff_continuousAt.2
  intro x
  let K:Region (d+1):=(capUnitBall d).region
  let μ:=BulkMeasure K.carrier
  haveI:IsFiniteMeasure μ:=by unfold μ;infer_instance
  let G:=fun r y=>bulkPartial 0 f (capCrossPull d ε (r,y))
  have hG:Continuous (fun p:ℝ×CrossSection d=>G p.1 p.2):=(partial_continuous hf 0).comp (cap_cross_pull_continuous d ε)
  have hK:IsCompact (Icc (x-1) (x+1) ×ˢ closedBall (0:CrossSection d) 1):=isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M,hM⟩:=(hK.image hG.norm).bddAbove
  change ContinuousAt (fun r=>∫ y,G r y ∂μ) x
  apply continuousAt_of_dominated (bound:=fun _=>M)
  · exact Eventually.of_forall fun t=>(hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with t ht
    filter_upwards [ae_restrict_mem K.open_carrier.measurableSet] with y hy
    rw [mem_ball,Real.dist_eq,abs_lt] at ht
    exact hM ⟨(t,y),⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,ball_subset_closedBall hy⟩,rfl⟩
  · exact integrable_const _
  · exact ae_of_all _ fun y=>(hG.comp (continuous_id.prodMk continuous_const)).continuousAt
#print axioms cap_cross_mean_variance
#print axioms cap_cross_mean_jensen
#print axioms cap_cross_mean_contDiff
end RobinFull

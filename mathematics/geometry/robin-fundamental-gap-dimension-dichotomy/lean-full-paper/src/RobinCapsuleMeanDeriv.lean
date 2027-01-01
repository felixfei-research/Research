import RobinCapsuleCrossPoincare
import Mathlib.Analysis.Calculus.ParametricIntegral
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2300000
theorem cap_cross_pull_continuous (d:ℕ) (ε:ℝ):Continuous (capCrossPull d ε) := by
  have E:capCrossPull d ε=(fun p:ℝ×CrossSection d=>p.1•EuclideanSpace.single 0 (1:ℝ)+tailEmbed d (ε•p.2)):=by
    funext p
    rw [cap_cross_chart_apply]
    unfold axialJoin
    congr 1
    ext i
    by_cases hi:i=0 <;> simp [EuclideanSpace.single_apply,PiLp.smul_apply,hi]
  rw [E]
  exact (continuous_fst.smul continuous_const).add ((tailEmbed d).continuous.comp (continuous_const.smul continuous_snd))
theorem cap_cross_mean_hasDeriv (d:ℕ) (ε x:ℝ) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    HasDerivAt (capCrossMean d ε f) ((∫ y in ball (0:CrossSection d) 1,bulkPartial 0 f (capCrossPull d ε (x,y)))/omegaCross d) x := by
  let B:=ball (0:CrossSection d) 1
  let μ:Measure (CrossSection d):=volume.restrict B
  let F:=fun r y=>f (capCrossPull d ε (r,y))
  let G:=fun r y=>bulkPartial 0 f (capCrossPull d ε (r,y))
  have hF (r:ℝ):Continuous (F r):=hf.continuous.comp ((cap_cross_pull_continuous d ε).comp (continuous_const.prodMk continuous_id))
  have hG:Continuous (fun p:ℝ×CrossSection d=>G p.1 p.2):=(partial_continuous hf 0).comp (cap_cross_pull_continuous d ε)
  have hK:IsCompact (Icc (x-1) (x+1) ×ˢ closedBall (0:CrossSection d) 1):=isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M,hM⟩:=(hK.image hG.norm).bddAbove
  have hB (y:CrossSection d) (hy:y∈B) (t:ℝ) (ht:t∈ball x 1):‖G t y‖≤M:=by
    rw [mem_ball,Real.dist_eq,abs_lt] at ht
    exact hM ⟨(t,y),⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,ball_subset_closedBall hy⟩,rfl⟩
  let K:Region (d+1):=(capUnitBall d).region
  haveI : IsFiniteMeasure μ := by change IsFiniteMeasure (BulkMeasure K.carrier); infer_instance
  have hI:Integrable (F x) μ:=(cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet (hF x)).integrable (by norm_num)
  have hD (y:CrossSection d) (t:ℝ):HasDerivAt (fun r=>F r y) (G t y) t:=by
    have H := (hf.comp ((cap_axial_chart_smooth (ε•y)).of_le (by simp))).differentiable (by simp) t
    change DifferentiableAt ℝ (fun r=>F r y) t at H
    have E:deriv (fun r=>F r y) t=G t y:=cap_axial_chart_deriv (ε•y) hf t
    rw [←E]
    exact H.hasDerivAt
  have H:= (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=G) (bound:=fun _=>M) (x₀:=x)
    zero_lt_one (Eventually.of_forall fun t=>(hF t).aestronglyMeasurable) hI
    (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_ball] with y hy;exact hB y hy)
    (integrable_const _) (ae_of_all _ fun y t _=>hD y t)).2
  exact H.div_const _
theorem cap_cross_mean_deriv (d:ℕ) (ε x:ℝ) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    deriv (capCrossMean d ε f) x=(∫ y in ball (0:CrossSection d) 1,bulkPartial 0 f (capCrossPull d ε (x,y)))/omegaCross d:=(cap_cross_mean_hasDeriv d ε x hf).deriv
#print axioms cap_cross_pull_continuous
#print axioms cap_cross_mean_hasDeriv
#print axioms cap_cross_mean_deriv
end RobinFull

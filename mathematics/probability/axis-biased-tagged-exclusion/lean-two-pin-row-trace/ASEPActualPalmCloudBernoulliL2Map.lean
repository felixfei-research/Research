import ASEPActualPalmBernoulliSupL2Realization
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmCloudSupApproxExist (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:GlobalCloudL2):
    ∃F:ℕ→actualPalmCylinderSupClosure,Tendsto (fun n=>actualPalmSupClosureL2Map ρ hρ hρ1 (F n)) atTop (𝓝 f):=by
  have h:=Metric.denseRange_iff.mp (actualPalmSupL2MapDenseRange ρ hρ hρ1)
  have he:∀n:ℕ,∃F:actualPalmCylinderSupClosure,dist f (actualPalmSupClosureL2Map ρ hρ hρ1 F)<1/((n:ℝ)+1):=fun n=>h f _ (by positivity)
  choose F hF using he
  refine ⟨F,?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,HN⟩:=eventually_atTop.mp (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hε))
  refine ⟨N,fun n hn=>?_⟩
  rw [dist_comm]
  exact (hF n).trans (HN n hn)

def actualPalmCloudSupApprox (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:GlobalCloudL2):ℕ→actualPalmCylinderSupClosure:=
  (actualPalmCloudSupApproxExist ρ hρ hρ1 f).choose

theorem actualPalmCloudSupApproxTendsto (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:GlobalCloudL2):
    Tendsto (fun n=>actualPalmSupClosureL2Map ρ hρ hρ1 (actualPalmCloudSupApprox ρ hρ hρ1 f n)) atTop (𝓝 f):=
  (actualPalmCloudSupApproxExist ρ hρ hρ1 f).choose_spec

def actualPalmCloudBernoulliRealLp (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:GlobalCloudL2):Lp ℝ 2 (actualPalmBernoulliMeasure ρ hρ hρ1):=
  (actualPalmBernoulliSupRealLpLimit ρ hρ hρ1 f (actualPalmCloudSupApprox ρ hρ hρ1 f)
    (actualPalmCloudSupApproxTendsto ρ hρ hρ1 f)).choose

theorem actualPalmCloudBernoulliRealLpTendsto (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:GlobalCloudL2):
    Tendsto (fun n=>actualPalmBernoulliSupRealLp ρ hρ hρ1 (actualPalmCloudSupApprox ρ hρ hρ1 f n)) atTop
      (𝓝 (actualPalmCloudBernoulliRealLp ρ hρ hρ1 f)):=
  (actualPalmBernoulliSupRealLpLimit ρ hρ hρ1 f _ (actualPalmCloudSupApproxTendsto ρ hρ hρ1 f)).choose_spec

theorem actualPalmCloudBernoulliRealLpDistance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f g:GlobalCloudL2):
    ‖actualPalmCloudBernoulliRealLp ρ hρ hρ1 f-actualPalmCloudBernoulliRealLp ρ hρ hρ1 g‖≤‖f-g‖:=by
  apply le_of_tendsto_of_tendsto
    ((actualPalmCloudBernoulliRealLpTendsto ρ hρ hρ1 f).sub (actualPalmCloudBernoulliRealLpTendsto ρ hρ hρ1 g)).norm
    ((actualPalmCloudSupApproxTendsto ρ hρ hρ1 f).sub (actualPalmCloudSupApproxTendsto ρ hρ hρ1 g)).norm
  exact Eventually.of_forall fun n=>actualPalmBernoulliSupRealLpDistance ρ hρ hρ1 _ _

theorem actualPalmCloudBernoulliRealLpSup (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:actualPalmCylinderSupClosure):
    actualPalmCloudBernoulliRealLp ρ hρ hρ1 (actualPalmSupClosureL2Map ρ hρ hρ1 F)=actualPalmBernoulliSupRealLp ρ hρ hρ1 F:=by
  let f:=actualPalmSupClosureL2Map ρ hρ hρ1 F
  have ht:=((actualPalmCloudBernoulliRealLpTendsto ρ hρ hρ1 f).sub (tendsto_const_nhds (x:=actualPalmBernoulliSupRealLp ρ hρ hρ1 F))).norm
  have h0:=((actualPalmCloudSupApproxTendsto ρ hρ hρ1 f).sub (tendsto_const_nhds (x:=f))).norm
  rw [sub_self,norm_zero] at h0
  have hN:‖actualPalmCloudBernoulliRealLp ρ hρ hρ1 f-actualPalmBernoulliSupRealLp ρ hρ hρ1 F‖≤0:=by
    apply le_of_tendsto_of_tendsto ht h0
    exact Eventually.of_forall fun n=>actualPalmBernoulliSupRealLpDistance ρ hρ hρ1 _ F
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hN (norm_nonneg _)))

theorem actualPalmCloudBernoulliRealLpSub (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f g:GlobalCloudL2):
    actualPalmCloudBernoulliRealLp ρ hρ hρ1 (f-g)=actualPalmCloudBernoulliRealLp ρ hρ hρ1 f-actualPalmCloudBernoulliRealLp ρ hρ hρ1 g:=by
  let J:=actualPalmSupClosureL2Map ρ hρ hρ1
  let R:=actualPalmCloudBernoulliRealLp ρ hρ hρ1
  have hR:LipschitzWith 1 R:=by
    intro a b
    rw [edist_dist,edist_dist,dist_eq_norm,dist_eq_norm,ENNReal.coe_one,one_mul]
    exact ENNReal.ofReal_le_ofReal (actualPalmCloudBernoulliRealLpDistance ρ hρ hρ1 a b)
  let F:=actualPalmCloudSupApprox ρ hρ hρ1 f
  let G:=actualPalmCloudSupApprox ρ hρ hρ1 g
  have hF:Tendsto (fun n=>R (J (F n))) atTop (𝓝 (R f)):=hR.continuous.continuousAt.tendsto.comp (actualPalmCloudSupApproxTendsto ρ hρ hρ1 f)
  have hG:Tendsto (fun n=>R (J (G n))) atTop (𝓝 (R g)):=hR.continuous.continuousAt.tendsto.comp (actualPalmCloudSupApproxTendsto ρ hρ hρ1 g)
  have hFG:Tendsto (fun n=>R (J (F n)-J (G n))) atTop (𝓝 (R (f-g))):=
    hR.continuous.continuousAt.tendsto.comp ((actualPalmCloudSupApproxTendsto ρ hρ hρ1 f).sub (actualPalmCloudSupApproxTendsto ρ hρ hρ1 g))
  apply tendsto_nhds_unique hFG
  apply (hF.sub hG).congr'
  filter_upwards [] with n
  change R (J (F n))-R (J (G n))=R (J (F n)-J (G n))
  rw [←map_sub]
  unfold R J
  rw [actualPalmCloudBernoulliRealLpSup,actualPalmCloudBernoulliRealLpSup,actualPalmCloudBernoulliRealLpSup,actualPalmBernoulliSupRealLpSub]

#print axioms actualPalmCloudSupApproxExist
#print axioms actualPalmCloudSupApproxTendsto
#print axioms actualPalmCloudBernoulliRealLpTendsto
#print axioms actualPalmCloudBernoulliRealLpDistance
#print axioms actualPalmCloudBernoulliRealLpSup
#print axioms actualPalmCloudBernoulliRealLpSub
end
end ASEPTwoPin

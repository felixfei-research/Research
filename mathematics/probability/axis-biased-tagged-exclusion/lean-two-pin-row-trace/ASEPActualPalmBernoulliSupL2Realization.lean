import ASEPActualPalmSupEnergyDualAdditiveMaximal
import ASEPActualPalmMarkedGraphMartingaleL2
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmSupL2MapDenseRange (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    DenseRange (actualPalmSupClosureL2Map ρ hρ hρ1):=by
  let J:=actualPalmSupClosureL2Map ρ hρ hρ1
  have htop:(LinearMap.range J.toLinearMap).topologicalClosure=⊤:=by
    rw [Submodule.topologicalClosure_eq_top_iff]
    apply le_antisymm _ bot_le
    intro f hf
    rw [Submodule.mem_bot]
    apply lp.ext
    funext B
    let g:Finset Site→ℂ:=fun A=>if A=B then 1 else 0
    have hG:∀A,¬A⊆B→g A=0:=by intro A hA;unfold g;rw [if_neg (by intro e;subst A;exact hA (Finset.Subset.refl B))]
    have hm:actualPalmCylinderLp B g hG∈LinearMap.range J.toLinearMap:=by
      apply LinearMap.mem_range.mpr
      refine ⟨actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) B g,?_⟩
      exact actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 B g hG
    have H:inner ℂ f (actualPalmCylinderLp B g hG)=0:=by rw [←inner_conj_symm,hf _ hm];simp
    rw [lp.inner_eq_tsum] at H
    have he:∀A,inner ℂ (f A) ((actualPalmCylinderLp B g hG) A)=if A=B then star (f B) else 0:=by
      intro A
      change inner ℂ (f A) (g A)=_
      unfold g
      split_ifs with hAB
      · subst A;simp [RCLike.inner_apply]
      · simp
    simp_rw [he,tsum_ite_eq] at H
    exact star_eq_zero.mp H
  intro f
  have h:=congrArg (fun U:Submodule ℂ GlobalCloudL2=>(U:Set GlobalCloudL2)) htop
  dsimp only at h
  rw [Submodule.topologicalClosure_coe,Submodule.top_coe] at h
  change f∈closure (Set.range J)
  rw [show Set.range J=(LinearMap.range J.toLinearMap:Set GlobalCloudL2) from rfl,h]
  exact Set.mem_univ _

theorem actualPalmBernoulliSupRealMemLp (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:actualPalmCylinderSupClosure):
    MemLp (fun η=>(F.1 η).re) 2 (actualPalmBernoulliMeasure ρ hρ hρ1):=by
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  haveI:IsProbabilityMeasure μ:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  have hF:Measurable (fun η=>(F.1 η).re):=Complex.continuous_re.measurable.comp (actualPalmSupObservableMeasurable F)
  apply (memLp_two_iff_integrable_sq hF.stronglyMeasurable.aestronglyMeasurable).mpr
  exact Integrable.of_bound (hF.pow_const 2).stronglyMeasurable.aestronglyMeasurable (‖F‖^2)
    (Eventually.of_forall fun η=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)) 2)

def actualPalmBernoulliSupRealLp (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:actualPalmCylinderSupClosure):Lp ℝ 2 (actualPalmBernoulliMeasure ρ hρ hρ1):=
  (actualPalmBernoulliSupRealMemLp ρ hρ hρ1 F).toLp _

theorem actualPalmBernoulliSupRealLpSub (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F G:actualPalmCylinderSupClosure):
    actualPalmBernoulliSupRealLp ρ hρ hρ1 (F-G)=actualPalmBernoulliSupRealLp ρ hρ hρ1 F-actualPalmBernoulliSupRealLp ρ hρ hρ1 G:=by
  unfold actualPalmBernoulliSupRealLp
  rw [←MemLp.toLp_sub]
  apply MemLp.toLp_congr
  exact Eventually.of_forall fun η=>Complex.sub_re _ _

theorem actualPalmBernoulliSupRealLpNormLE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:actualPalmCylinderSupClosure):
    ‖actualPalmBernoulliSupRealLp ρ hρ hρ1 F‖≤‖actualPalmSupClosureL2Map ρ hρ hρ1 F‖:=by
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  haveI:IsProbabilityMeasure μ:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  have hI:Integrable (fun η=>(F.1 η).re^2) μ:=(memLp_two_iff_integrable_sq (actualPalmBernoulliSupRealMemLp ρ hρ hρ1 F).aestronglyMeasurable).mp (actualPalmBernoulliSupRealMemLp ρ hρ hρ1 F)
  have hJ:Integrable (fun η=>‖F.1 η‖^2) μ:=Integrable.of_bound ((actualPalmSupObservableMeasurable F).norm.pow_const 2).stronglyMeasurable.aestronglyMeasurable (‖F‖^2)
    (Eventually.of_forall fun η=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm (by simp) F.1 _) 2)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  unfold actualPalmBernoulliSupRealLp
  rw [actualPalmRealLpSquareIntegral,←actualPalmSupBernoulliNormSquareIntegral]
  apply integral_mono hI hJ
  intro η
  change (F.1 η).re^2≤‖F.1 η‖^2
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

theorem actualPalmBernoulliSupRealLpDistance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F G:actualPalmCylinderSupClosure):
    ‖actualPalmBernoulliSupRealLp ρ hρ hρ1 F-actualPalmBernoulliSupRealLp ρ hρ hρ1 G‖≤
      ‖actualPalmSupClosureL2Map ρ hρ hρ1 F-actualPalmSupClosureL2Map ρ hρ hρ1 G‖:=by
  rw [←actualPalmBernoulliSupRealLpSub,←map_sub]
  exact actualPalmBernoulliSupRealLpNormLE _ _ _ _

theorem actualPalmBernoulliSupRealLpLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:GlobalCloudL2)
    (F:ℕ→actualPalmCylinderSupClosure)
    (hF:Tendsto (fun n=>actualPalmSupClosureL2Map ρ hρ hρ1 (F n)) atTop (𝓝 f)):
    ∃u:Lp ℝ 2 (actualPalmBernoulliMeasure ρ hρ hρ1),Tendsto (fun n=>actualPalmBernoulliSupRealLp ρ hρ hρ1 (F n)) atTop (𝓝 u):=by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,HN⟩:=Metric.cauchySeq_iff.mp hF.cauchySeq ε hε
  refine ⟨N,fun m hm n hn=>?_⟩
  rw [dist_eq_norm]
  exact (actualPalmBernoulliSupRealLpDistance ρ hρ hρ1 (F m) (F n)).trans_lt (by simpa only [dist_eq_norm] using HN m hm n hn)

#print axioms actualPalmSupL2MapDenseRange
#print axioms actualPalmBernoulliSupRealMemLp
#print axioms actualPalmBernoulliSupRealLpSub
#print axioms actualPalmBernoulliSupRealLpNormLE
#print axioms actualPalmBernoulliSupRealLpDistance
#print axioms actualPalmBernoulliSupRealLpLimit
end
end ASEPTwoPin

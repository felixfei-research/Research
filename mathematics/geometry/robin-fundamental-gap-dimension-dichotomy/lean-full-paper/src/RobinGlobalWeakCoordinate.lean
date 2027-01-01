import RobinGlobalAxialWeakLimit
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1200000
theorem global_coordinate_weak_limit (D:ℕ→Region 2) (u:∀ n,H1 (D n)) (i:Fin 2) (V P:Lp ℝ 2 (volume:Measure (Point 2)))
    (hV:Tendsto (fun n=>globalH1Mass (D n) (u n)) atTop (𝓝 V))
    (hP:∀ L:Lp ℝ 2 (volume:Measure (Point 2))→L[ℝ]ℝ,
      Tendsto (fun n=>L (globalPartial (D n) (u n) i)) atTop (𝓝 (L P)))
    {f:Point 2→ℝ} (hf:ContDiff ℝ 1 f) (hc:HasCompactSupport f)
    (hs:∀ᶠ n in atTop,tsupport f⊆(D n).carrier) :
    (∫ z,f z*P z)= -(∫ z,bulkPartial i f z*V z) := by
  let μ:Measure (Point 2):=volume
  have hfL:MemLp f 2 μ:=hf.continuous.memLp_of_hasCompactSupport hc
  have hdC:HasCompactSupport (bulkPartial i f):=HasCompactSupport.of_support_subset_isCompact hc ((bulk_partial_support i).trans subset_rfl)
  have hdL:MemLp (bulkPartial i f) 2 μ:=(partial_continuous hf i).memLp_of_hasCompactSupport hdC
  let A:Lp ℝ 2 μ→L[ℝ]ℝ:=innerSL ℝ (hfL.toLp f)
  let B:Lp ℝ 2 μ→L[ℝ]ℝ:=innerSL ℝ (hdL.toLp (bulkPartial i f))
  have hA:=hP A
  have hB:=B.continuous.continuousAt.tendsto.comp hV
  have hEq:∀ᶠ n in atTop,A (globalPartial (D n) (u n) i)= -B (globalH1Mass (D n) (u n)) := by
    filter_upwards [hs] with n hn
    change ⟪hfL.toLp f,globalPartial (D n) (u n) i⟫_ℝ= -⟪hdL.toLp (bulkPartial i f),globalH1Mass (D n) (u n)⟫_ℝ
    rw [fixed_memLp_inner,fixed_memLp_inner,global_test_partial_readout,global_test_mass_readout (D n) (u n) ((bulk_partial_support i).trans hn)]
    have H:=graph_weak (D n) (u n) i f hf hc hn
    rw [bulk_pair_integral,bulk_pair_integral] at H
    exact H
  have H:=tendsto_nhds_unique_of_eventuallyEq hA hB.neg hEq
  change ⟪hfL.toLp f,P⟫_ℝ= -⟪hdL.toLp (bulkPartial i f),V⟫_ℝ at H
  rwa [fixed_memLp_inner,fixed_memLp_inner] at H
#print axioms global_coordinate_weak_limit
end RobinFull
